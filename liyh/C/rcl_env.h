/**
 * @file rcl_env.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Bytecode environment, symbol & string pools, and dispatch tables.
 */

#ifndef RCL_ENV_H
#define RCL_ENV_H

#include "rcl_types.h"

struct ffi_info;

/// The symbol table.
typedef struct atom
{
    char *name;
    sym_id_t id;
    struct atom *next;
} atom_t;

/// The dispatch table of functions by arity and symbol's label.
typedef struct dispatch_table_s
{
    int arity;
    int label;
    struct dispatch_table_s *next;
} dispatch_table_t;

typedef struct vm_env_s
{
    instr_t *program;
    size_t program_size;
    size_t program_capacity;

    int *labels;
    size_t labels_capacity;

    char **string_pool;
    size_t string_pool_count;
    size_t string_pool_capacity;

    atom_t **symbol_pool;
    size_t symbol_pool_count;
    size_t symbol_counter;

    dispatch_table_t **dispatch_table;
    size_t dispatch_table_capacity;

    rcl_lib_handle *loaded_libs;
    size_t loaded_libs_count;
    size_t loaded_libs_capacity;

    struct ffi_info **ffi_table;
    size_t ffi_count;
    size_t ffi_capacity;
} vm_env_t;

vm_env_t *create_env(void);
void destroy_env(vm_env_t *env_ptr);

uint32_t hash_string(const char *str);
sym_id_t intern_symbol(vm_env_t *env_ptr, const char *name);
const char *symbol_name(vm_env_t *env_ptr, const sym_id_t symbol_id);
int intern_string(vm_env_t *env_ptr, const char *s);

void intern_function(vm_env_t *env_ptr, const sym_id_t symbol_id, const int arity, const int label);
bool rcl_env_load_library(vm_env_t *env_ptr, const char *path);

void emit(vm_env_t *env_ptr, opcode_t op, const int a, const int b, const int c, const int d);
void set_label(vm_env_t *env_ptr, const int label);
void emit_load_float(vm_env_t *env_ptr, const int dst_reg, const double value);
void emit_load_string(vm_env_t *env_ptr, const int dst_reg, const char *s);

#endif
