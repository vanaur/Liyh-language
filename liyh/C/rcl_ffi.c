/**
 * @file rcl_ffi.c
 * @author vanaur (https://github.com/vanaur)
 * @brief Implementation of FFI marshalling and invocation.
 */

#include "rcl_ffi.h"
#include "rcl_term.h"
#include "rcl_env.h"
#include "rcl_vm.h"

ffi_type *rcl_type_to_ffi_type(const enum rcl_type rcl_ty)
{
    switch (rcl_ty)
    {
        case RCL_TYPE_UINT8:      return &ffi_type_uint8;
        case RCL_TYPE_INT8:       return &ffi_type_sint8;
        case RCL_TYPE_UINT16:     return &ffi_type_uint16;
        case RCL_TYPE_INT16:      return &ffi_type_sint16;
        case RCL_TYPE_UINT32:     return &ffi_type_uint32;
        case RCL_TYPE_INT32:      return &ffi_type_sint32;
        case RCL_TYPE_UINT64:     return &ffi_type_uint64;
        case RCL_TYPE_INT64:      return &ffi_type_sint64;
        case RCL_TYPE_FLOAT32:    return &ffi_type_float;
        case RCL_TYPE_FLOAT64:    return &ffi_type_double;
        case RCL_TYPE_LONGDOUBLE: return &ffi_type_longdouble;
        case RCL_TYPE_CHAR:       return &ffi_type_uint32;
        case RCL_TYPE_STRING:     return &ffi_type_pointer;
        case RCL_TYPE_PTR:        return &ffi_type_pointer;
        case RCL_TYPE_VOID:       return &ffi_type_void;
        default:                  return &ffi_type_void;
    }
}

const char *rcl_type_name(enum rcl_type type)
{
    switch (type)
    {
        case RCL_TYPE_UINT8:      return "uint8";
        case RCL_TYPE_INT8:       return "int8";
        case RCL_TYPE_UINT16:     return "uint16";
        case RCL_TYPE_INT16:      return "int16";
        case RCL_TYPE_UINT32:     return "uint32";
        case RCL_TYPE_INT32:      return "int32";
        case RCL_TYPE_UINT64:     return "uint64";
        case RCL_TYPE_INT64:      return "int64";
        case RCL_TYPE_FLOAT32:    return "float32";
        case RCL_TYPE_FLOAT64:    return "float64";
        case RCL_TYPE_LONGDOUBLE: return "longdouble";
        case RCL_TYPE_CHAR:       return "char";
        case RCL_TYPE_STRING:     return "string";
        case RCL_TYPE_PTR:        return "ptr";
        case RCL_TYPE_VOID:       return "void";
        default:                  return "unknown";
    }
}

void free_ffi_info(struct ffi_info *ffi_info)
{
    if (ffi_info == NULL)
        return;

    free(ffi_info->cif);
    free(ffi_info->ffi_arguments_types);
    free(ffi_info);
}

struct ffi_info *new_ffi_info(
    void (*function_pointer)(void),
    size_t arity,
    enum rcl_type *arguments_types,
    enum rcl_type return_type)
{
    if (function_pointer == NULL)
    {
        fprintf(stderr, "Fatal error: NULL function pointer.\n");
        exit(1);
    }

    struct ffi_info *result = malloc(sizeof(struct ffi_info));
    ffi_type **ffi_arguments_types = malloc(arity * sizeof(ffi_type *));
    ffi_type *ffi_return_type = rcl_type_to_ffi_type(return_type);

    for (size_t i = 0; i < arity; i++)
        ffi_arguments_types[i] = rcl_type_to_ffi_type(arguments_types[i]);

    ffi_cif *cif_ptr = malloc(sizeof(ffi_cif));

    if (ffi_prep_cif(cif_ptr, FFI_DEFAULT_ABI, arity, ffi_return_type, ffi_arguments_types) == FFI_OK)
    {
        *result = (struct ffi_info){
            .cif = cif_ptr,
            .function_pointer = function_pointer,
            .arity = arity,
            .arguments_types = arguments_types,
            .return_type = return_type,
            .ffi_arguments_types = ffi_arguments_types,
            .sym_id = 0
        };
        return result;
    }

    fprintf(stderr, "Fatal error: FFI call CIF is not ok.\n");
    exit(1);
}

void *rcl_ffi_call(const struct ffi_info *ffi_info, void **arguments)
{
    size_t ret_size = sizeof(ffi_arg);

    if (ffi_info->cif->rtype->size > ret_size)
        ret_size = ffi_info->cif->rtype->size;

    void *return_value = malloc(ret_size);
    ffi_call(ffi_info->cif, ffi_info->function_pointer, return_value, arguments);

    return return_value;
}

int rcl_env_register_ffi(
    vm_env_t *env_ptr,
    const char *qual_name,
    const char *func_name,
    size_t arity,
    enum rcl_type *arg_types,
    enum rcl_type ret_type)
{
    void (*func_ptr)(void) = NULL;

    for (size_t i = 0; i < env_ptr->loaded_libs_count; i++)
    {
        func_ptr = (void(*)(void))RCL_FIND_SYM(env_ptr->loaded_libs[i], func_name);
        if (func_ptr != NULL)
            break;
    }

    #if !defined(_WIN32) && !defined(_WIN64)
    if (func_ptr == NULL && func_name != NULL)
        func_ptr = (void(*)(void))dlsym(RTLD_DEFAULT, func_name);
    #endif

    if (func_ptr == NULL)
    {
        fprintf(stderr, "Fatal error: cannot find the function '%s' in any dynamic library.\n", func_name ? func_name : "<null>");
        exit(1);
    }

    struct ffi_info *info = new_ffi_info(func_ptr, arity, arg_types, ret_type);
    if (info == NULL)
        return -1;

    info->sym_id = intern_symbol(env_ptr, qual_name ? qual_name : func_name);

    if (env_ptr->ffi_count >= env_ptr->ffi_capacity)
    {
        const size_t new_cap = (env_ptr->ffi_capacity == 0) ? INITIAL_CAPACITY : env_ptr->ffi_capacity * 2;
        struct ffi_info **new_table = malloc(new_cap * sizeof(struct ffi_info *));

        if (env_ptr->ffi_table)
        {
            memcpy(new_table, env_ptr->ffi_table, env_ptr->ffi_count * sizeof(struct ffi_info *));
            free(env_ptr->ffi_table);
        }

        env_ptr->ffi_table = new_table;
        env_ptr->ffi_capacity = new_cap;
    }

    const int ffi_index = (int)env_ptr->ffi_count;
    env_ptr->ffi_table[env_ptr->ffi_count++] = info;

    return ffi_index;
}

bool rcl_ffi_unmarshal_arg(term_t arg_term, enum rcl_type ty, union ffi_data *out)
{
    arg_term = resolve_indirection(arg_term);

    switch (ty)
    {
        case RCL_TYPE_UINT8:
            if (!is_int(arg_term)) return false;
            out->u8 = (uint8_t)get_int(arg_term);
            return true;

        case RCL_TYPE_INT8:
            if (!is_int(arg_term)) return false;
            out->i8 = (int8_t)get_int(arg_term);
            return true;

        case RCL_TYPE_UINT16:
            if (!is_int(arg_term)) return false;
            out->u16 = (uint16_t)get_int(arg_term);
            return true;

        case RCL_TYPE_INT16:
            if (!is_int(arg_term)) return false;
            out->i16 = (int16_t)get_int(arg_term);
            return true;

        case RCL_TYPE_UINT32:
            if (!is_int(arg_term)) return false;
            out->u32 = (uint32_t)get_int(arg_term);
            return true;

        case RCL_TYPE_INT32:
            if (!is_int(arg_term)) return false;
            out->i32 = (int32_t)get_int(arg_term);
            return true;

        case RCL_TYPE_UINT64:
            if (!is_int(arg_term)) return false;
            out->u64 = (uint64_t)get_int(arg_term);
            return true;

        case RCL_TYPE_INT64:
            if (!is_int(arg_term)) return false;
            out->i64 = (int64_t)get_int(arg_term);
            return true;

        case RCL_TYPE_LONGDOUBLE:
            if (!is_ptr(arg_term) || AS_HEADER(arg_term)->id != SYM_FLOAT_NATIVE) return false;
            out->ld = (long double)get_float(arg_term);
            return true;

        case RCL_TYPE_FLOAT64:
            if (!is_ptr(arg_term) || AS_HEADER(arg_term)->id != SYM_FLOAT_NATIVE) return false;
            out->f64 = (double)get_float(arg_term);
            return true;

        case RCL_TYPE_FLOAT32:
            if (!is_ptr(arg_term) || AS_HEADER(arg_term)->id != SYM_FLOAT_NATIVE) return false;
            out->f32 = (float)get_float(arg_term);
            return true;

        case RCL_TYPE_CHAR:
            if (!is_char(arg_term)) return false;
            out->c = (uint32_t)get_char(arg_term);
            return true;

        case RCL_TYPE_STRING:
            if (!is_ptr(arg_term) || AS_HEADER(arg_term)->id != SYM_STRING_NATIVE) return false;
            out->s = get_string_ptr(arg_term);
            return true;

        case RCL_TYPE_PTR:
            if (is_ptr(arg_term))
            {
                const sym_id_t id = AS_HEADER(arg_term)->id;
                if (id == SYM_BUFFER_NATIVE)
                {
                    out->p = (void *)AS_HEADER(arg_term)->children[0];
                    return true;
                }
                else if (id == SYM_PTR_NATIVE)
                {
                    out->p = get_opaque_ptr(arg_term);
                    return true;
                }
                else if (id == SYM_STRING_NATIVE)
                {
                    out->p = (void *)get_string_ptr(arg_term);
                    return true;
                }
            }
            return false;

        case RCL_TYPE_VOID:
            return true;

        default:
            return false;
    }
}

term_t rcl_ffi_marshal_return(vm_t *vm_ptr, void *raw_result, enum rcl_type ty)
{
    switch (ty)
    {
        case RCL_TYPE_UINT8:      return make_int(*(uint8_t *)raw_result);
        case RCL_TYPE_INT8:       return make_int(*(int8_t *)raw_result);
        case RCL_TYPE_UINT16:     return make_int(*(uint16_t *)raw_result);
        case RCL_TYPE_INT16:      return make_int(*(int16_t *)raw_result);
        case RCL_TYPE_UINT32:     return make_int(*(uint32_t *)raw_result);
        case RCL_TYPE_INT32:      return make_int(*(int32_t *)raw_result);
        case RCL_TYPE_UINT64:     return make_int(*(uint64_t *)raw_result);
        case RCL_TYPE_INT64:      return make_int(*(int64_t *)raw_result);
        case RCL_TYPE_LONGDOUBLE: return make_float(vm_ptr, (double)*(long double *)raw_result);
        case RCL_TYPE_FLOAT64:    return make_float(vm_ptr, *(double *)raw_result);
        case RCL_TYPE_FLOAT32:    return make_float(vm_ptr, (double)*(float *)raw_result);
        case RCL_TYPE_CHAR:       return make_char(*(uint32_t *)raw_result);
        case RCL_TYPE_STRING:
        {
            const char *c_str = *(const char **)raw_result;
            return c_str ? make_string(vm_ptr, c_str) : make_int(0);
        }
        case RCL_TYPE_PTR:        return make_opaque_ptr(vm_ptr, *(void **)raw_result);
        case RCL_TYPE_VOID:       return make_int(0);
        default:                  return make_int(0);
    }
}

int instruction_call_ffi(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int ffi_index,
    term_t *args_array)
{
    if (ffi_index < 0 || ffi_index >= (int)vm_ptr->env_ptr->ffi_count)
    {
        fprintf(stderr, "Fatal error: Invalid FFI index: %d.\n", ffi_index);
        return EXIT_FAILURE;
    }

    struct ffi_info *info = vm_ptr->env_ptr->ffi_table[ffi_index];
    const size_t arity = info->arity;

    union ffi_data arg_values[arity > 0 ? arity : 1];
    void *ffi_args[arity > 0 ? arity : 1];

    for (size_t arg_index = 0; arg_index < arity; arg_index++)
    {
        term_t arg_term = args_array[arg_index];
        if (arg_term == (term_t)NULL)
        {
            fprintf(stderr, "Fatal error: FFI function arity mismatch (function '?'): expected %zu arguments, got %zu arguments.\n",
                    arity, arg_index);
            return EXIT_FAILURE;
        }

        ffi_args[arg_index] = &arg_values[arg_index];
        if (!rcl_ffi_unmarshal_arg(arg_term, info->arguments_types[arg_index], &arg_values[arg_index]))
        {
            const term_t bad_term = resolve_indirection(arg_term);
            size_t data_str_len = 0;
            char *data_str = term_to_string(vm_ptr->env_ptr, bad_term, 3, &data_str_len, false);

            fprintf(stderr,
                "Fatal error: FFI argument type mismatch (function '?', argument %zu): expected %s, got value `%s`.\n",
                arg_index,
                rcl_type_name(info->arguments_types[arg_index]),
                data_str ? data_str : "<error>"
            );

            if (data_str) free(data_str);
            return EXIT_FAILURE;
        }
    }

    void *raw_result = rcl_ffi_call(info, ffi_args);

    if (info->return_type != RCL_TYPE_VOID)
    {
        const term_t res = rcl_ffi_marshal_return(vm_ptr, raw_result, info->return_type);
        arc_assign_reg(vm_ptr, regs, dst_reg, res);
    }

    free(raw_result);
    return EXIT_SUCCESS;
}
