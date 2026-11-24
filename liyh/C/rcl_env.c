/**
 * @file rcl_env.c
 * @author vanaur (https://github.com/vanaur)
 * @brief Implementation of VM environment, symbol interning and bytecode emission.
 */

#include "rcl_env.h"
#include "rcl_ffi.h"

vm_env_t *create_env(void)
{
    vm_env_t *env = (vm_env_t *)calloc(1, sizeof(vm_env_t));

    env->program_capacity = INITIAL_CAPACITY;
    env->program = malloc(env->program_capacity * sizeof(instr_t));
    env->program_size = 0;

    env->labels_capacity = INITIAL_CAPACITY;
    env->labels = malloc(env->labels_capacity * sizeof(int));
    memset(env->labels, -1, env->labels_capacity * sizeof(int));

    env->string_pool_capacity = 256;
    env->string_pool = calloc(env->string_pool_capacity, sizeof(char *));
    env->string_pool_count = 0;

    env->symbol_pool_count = INITIAL_CAPACITY;
    env->symbol_pool = calloc(env->symbol_pool_count, sizeof(atom_t *));
    env->symbol_counter = 0;

    env->dispatch_table_capacity = INITIAL_CAPACITY;
    env->dispatch_table = calloc(env->dispatch_table_capacity, sizeof(dispatch_table_t *));

    env->loaded_libs_capacity = 8;
    env->loaded_libs = calloc(env->loaded_libs_capacity, sizeof(rcl_lib_handle));
    env->loaded_libs_count = 0;

    env->ffi_capacity = INITIAL_CAPACITY;
    env->ffi_table = calloc(env->ffi_capacity, sizeof(struct ffi_info *));
    env->ffi_count = 0;

    return env;
}

void destroy_env(vm_env_t *env_ptr)
{
    if (env_ptr == NULL)
        return;

    free(env_ptr->program);
    free(env_ptr->labels);

    for (size_t i = 0; i < env_ptr->string_pool_count; i++)
        free(env_ptr->string_pool[i]);

    free(env_ptr->string_pool);

    for (size_t i = 0; i < env_ptr->symbol_pool_count; i++)
    {
        atom_t *curr = env_ptr->symbol_pool[i];
        while (curr)
        {
            atom_t *next = curr->next;
            free(curr->name);
            free(curr);
            curr = next;
        }
    }

    free(env_ptr->symbol_pool);

    for (size_t i = 0; i < env_ptr->dispatch_table_capacity; i++)
    {
        dispatch_table_t *curr = env_ptr->dispatch_table[i];
        while (curr)
        {
            dispatch_table_t *next = curr->next;
            free(curr);
            curr = next;
        }
    }

    free(env_ptr->dispatch_table);

    for (size_t i = 0; i < env_ptr->loaded_libs_count; i++)
    {
        if (env_ptr->loaded_libs[i])
            RCL_CLOSE_LIB(env_ptr->loaded_libs[i]);
    }

    free(env_ptr->loaded_libs);

    for (size_t i = 0; i < env_ptr->ffi_count; i++)
    {
        if (env_ptr->ffi_table[i])
            free_ffi_info(env_ptr->ffi_table[i]);
    }

    free(env_ptr->ffi_table);
    free(env_ptr);
}

uint32_t hash_string(const char *str)
{
    uint32_t hash = 2166136261u;
    while (*str)
    {
        hash ^= (unsigned char)(*str++);
        hash *= 16777619u;
    }
    return hash;
}

sym_id_t intern_symbol(vm_env_t *env_ptr, const char *name)
{
    const uint32_t h = hash_string(name);
    const uint32_t index = h & (env_ptr->symbol_pool_count - 1);

    for (atom_t *a = env_ptr->symbol_pool[index]; a != NULL; a = a->next)
    {
        if (strcmp(a->name, name) == 0)
            return a->id;
    }

    atom_t *new_atom = malloc(sizeof(atom_t));
    new_atom->name = malloc(strlen(name) + 1);
    strcpy(new_atom->name, name);

    new_atom->id = env_ptr->symbol_counter++;
    new_atom->next = env_ptr->symbol_pool[index];

    env_ptr->symbol_pool[index] = new_atom;
    return new_atom->id;
}

const char *symbol_name(vm_env_t *env_ptr, const sym_id_t symbol_id)
{
    for (size_t i = 0; i < env_ptr->symbol_pool_count; i++)
    {
        for (atom_t *a = env_ptr->symbol_pool[i]; a != NULL; a = a->next)
        {
            if (a->id == symbol_id)
                return a->name;
        }
    }

    return "<?>"; // if this shows, this is a bad news: something went wrong.
}

int intern_string(vm_env_t *env_ptr, const char *s)
{
    if (env_ptr->string_pool_count >= env_ptr->string_pool_capacity)
    {
        const size_t new_capacity = env_ptr->string_pool_capacity * 2;
        char **new_pool = malloc(new_capacity * sizeof(char *));
        memcpy(new_pool, env_ptr->string_pool, env_ptr->string_pool_count * sizeof(char *));
        free(env_ptr->string_pool);
        env_ptr->string_pool = new_pool;
        env_ptr->string_pool_capacity = new_capacity;
    }

    char *copy = malloc(strlen(s) + 1);
    strcpy(copy, s);

    env_ptr->string_pool[env_ptr->string_pool_count] = copy;
    return (int)env_ptr->string_pool_count++;
}

void intern_function(vm_env_t *env_ptr, const sym_id_t symbol_id, const int arity, const int label)
{
    if (symbol_id >= env_ptr->dispatch_table_capacity)
    {
        size_t new_capacity = env_ptr->dispatch_table_capacity * 2;
        while (symbol_id >= new_capacity)
            new_capacity *= 2;

        dispatch_table_t **new_table = calloc(new_capacity, sizeof(dispatch_table_t *));
        memcpy(new_table, env_ptr->dispatch_table, env_ptr->dispatch_table_capacity * sizeof(dispatch_table_t *));
        free(env_ptr->dispatch_table);

        env_ptr->dispatch_table = new_table;
        env_ptr->dispatch_table_capacity = new_capacity;
    }

    dispatch_table_t *new_entry = malloc(sizeof(dispatch_table_t));
    new_entry->arity = arity;
    new_entry->label = label;
    new_entry->next = env_ptr->dispatch_table[symbol_id];
    env_ptr->dispatch_table[symbol_id] = new_entry;
}

bool rcl_env_load_library(vm_env_t *env_ptr, const char *path)
{
    rcl_lib_handle handle = RCL_LOAD_LIB(path);
    if (!handle) return false;

    if (env_ptr->loaded_libs_count >= env_ptr->loaded_libs_capacity)
    {
        size_t new_cap = env_ptr->loaded_libs_capacity * 2;
        rcl_lib_handle *new_libs = realloc(env_ptr->loaded_libs, new_cap * sizeof(rcl_lib_handle));
        env_ptr->loaded_libs = new_libs;
        env_ptr->loaded_libs_capacity = new_cap;
    }

    env_ptr->loaded_libs[env_ptr->loaded_libs_count++] = handle;
    return true;
}

void emit(vm_env_t *env_ptr, opcode_t op, const int a, const int b, const int c, const int d)
{
    if (env_ptr->program_size >= env_ptr->program_capacity)
    {
        const size_t new_capacity = env_ptr->program_capacity * 2;
        instr_t *new_program = realloc(env_ptr->program, new_capacity * sizeof(instr_t));
        env_ptr->program = new_program;
        env_ptr->program_capacity = new_capacity;
    }

    env_ptr->program[env_ptr->program_size++] = (instr_t){ op, a, b, c, d };
}

void set_label(vm_env_t *env_ptr, const int label)
{
    if ((size_t)label >= env_ptr->labels_capacity)
    {
        size_t new_cap = env_ptr->labels_capacity * 2;
        while ((size_t)label >= new_cap)
            new_cap *= 2;

        int *new_labels = malloc(new_cap * sizeof(int));
        memcpy(new_labels, env_ptr->labels, env_ptr->labels_capacity * sizeof(int));

        for (size_t i = env_ptr->labels_capacity; i < new_cap; i++)
            new_labels[i] = -1;

        free(env_ptr->labels);
        env_ptr->labels = new_labels;
        env_ptr->labels_capacity = new_cap;
    }

    env_ptr->labels[label] = (int)env_ptr->program_size;
}

void emit_load_float(vm_env_t *env_ptr, const int dst_reg, const double value)
{
    // We trick at float encoding: we emit high and low bits parts of the float in the operands.

    uint64_t bits;
    memcpy(&bits, &value, sizeof(double));
    const int hi_bits = (int)(bits >> 32);
    const int lo_bits = (int)(bits & 0xFFFFFFFF);
    emit(env_ptr, INSTR_LOAD_FLOAT, dst_reg, hi_bits, lo_bits, 0);
}

void emit_load_string(vm_env_t *env_ptr, const int dst_reg, const char *s)
{
    const int str_index = intern_string(env_ptr, s);
    emit(env_ptr, INSTR_LOAD_STRING, dst_reg, str_index, 0, 0);
}

