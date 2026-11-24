/**
 * @file rcl_vm.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Virtual Machine structures, execution engine and opcode dispatch.
 */

#ifndef RCL_VM_H
#define RCL_VM_H

#include "rcl_types.h"
#include "rcl_gc.h"
#include "rcl_env.h"
#include "rcl_term.h"
#include "rcl_ffi.h"

/// A function calling frame.
typedef struct
{
    int ret_pc;             // return program counter
    int prev_bp;            // previous base pointer
    int dst_reg;            // destination register for the result

    term_t closure_env;     // closure environment (can be null)
    term_t thunk;           // thunk for lazy eval (can be null)
} frame_t;

/// The virtual machine execution state.
typedef struct vm_s
{
    term_t *stack;              // evaluation stack
    size_t stack_capacity;

    frame_t *frames;            // call stack frames
    size_t frames_capacity;

    int sp, bp, fp, pc;         // execution pointers (stack pointer, base pointer, frame pointer, stack pointer)
    vm_env_t *env_ptr;

    arena_t arena;              // arena allocator
    dec_queue_t dec_queue;      // queue of ARC decrements
} vm_t;

vm_t *create_vm(vm_env_t *env_ptr);
void destroy_vm(vm_t *vm_ptr);

void grow_stack(vm_t *vm_ptr, const int needed);
void grow_frames(vm_t *vm_ptr);

void vm_do_call(
    vm_t *vm,
    int target_pc,
    int arg_count,
    const term_t *args,
    int dst_reg,
    term_t closure_env,
    term_t thunk);

int instruction_test_tag(
    vm_t *vm_ptr,
    term_t *regs,
    int *pc,
    int *labels,
    const int src_reg,
    const int tag_id,
    const int fail_label);

int instruction_apply(
    vm_t *vm_ptr,
    term_t *regs,
    const int fn_reg,
    const int arg_offset,
    const int arg_count,
    const int dst_reg);

int instruction_force(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int src_reg);

int instruction_cast(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int src_reg,
    const int target_type_id,
    const int source_type_id);

term_t rcl_make_string_list(vm_t *vm_ptr, int argc, const char *argv[]);
void print_stack_trace(vm_t *vm_ptr);
int run_vm(vm_t *vm_ptr, const int entry, term_t program_args);

#endif
