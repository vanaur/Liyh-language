/**
 * @file rcl_ffi.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Foreign Function Interface (FFI) using libffi.
 */

#ifndef RCL_FFI_H
#define RCL_FFI_H

#include "rcl_types.h"

typedef struct vm_env_s vm_env_t;
typedef struct vm_s vm_t;

struct ffi_info
{
    // Informations for Lib FFI.

    ffi_cif *cif;
    void (*function_pointer)(void);
    size_t arity;

    // RCL compatible C types signature.

    enum rcl_type *arguments_types;
    enum rcl_type return_type;

    // Lib FFI actual signature.

    ffi_type **ffi_arguments_types;

    // Associated symbol identifier.

    sym_id_t sym_id;
};

union ffi_data
{
    uint64_t u64;
    int64_t i64;
    uint32_t u32;
    int32_t i32;
    uint16_t u16;
    int16_t i16;
    uint8_t u8;
    int8_t i8;
    long double ld;
    double f64;
    float f32;
    uint32_t c;
    const char *s;
    void *p;
};

ffi_type *rcl_type_to_ffi_type(const enum rcl_type rcl_ty);
const char *rcl_type_name(enum rcl_type type);

void free_ffi_info(struct ffi_info *ffi_info);
struct ffi_info *new_ffi_info(
    void (*function_pointer)(void),
    size_t arity,
    enum rcl_type *arguments_types,
    enum rcl_type return_type);

void *rcl_ffi_call(const struct ffi_info *ffi_info, void **arguments);

int rcl_env_register_ffi(
    vm_env_t *env_ptr,
    const char *qual_name,
    const char *func_name,
    size_t arity,
    enum rcl_type *arg_types,
    enum rcl_type ret_type);

bool rcl_ffi_unmarshal_arg(term_t arg_term, enum rcl_type ty, union ffi_data *out);
term_t rcl_ffi_marshal_return(vm_t *vm_ptr, void *raw_result, enum rcl_type ty);

int instruction_call_ffi(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int ffi_index,
    term_t *args_array);

#endif

