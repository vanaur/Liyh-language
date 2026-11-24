/**
 * @file rcl_term.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Term representation, boxing/unboxing, records, equality and substitution.
 */

#ifndef RCL_TERM_H
#define RCL_TERM_H

#include "rcl_types.h"
#include "rcl_gc.h"

typedef struct vm_env_s vm_env_t;
typedef struct vm_s vm_t;

/// A record field is a pair between a symbol (id) and a value.
typedef struct
{
    sym_id_t key;
    term_t value;
} record_field_t;

/// Returns the actual term underlying any indirection (e.g. thunks).
static inline term_t resolve_indirection(term_t term)
{
    while (term && is_ptr(term) && AS_HEADER(term)->id == SYM_INDIRECT)
        term = AS_HEADER(term)->children[0];
    
    return term;
}

void overwrite_with_indirection(vm_t *vm_ptr, const term_t thunk_ptr, const term_t res_ptr);
void lock_and_check_thunk(term_t term);


//                         //
// --- Term Allocation --- //
//                         //


term_t arc_alloc_term(vm_t *vm_ptr, sym_id_t id, uint32_t arity);
term_t arc_alloc_leaf(vm_t *vm_ptr, sym_id_t id, size_t payload_bytes);
void arc_clean_stack_window(vm_t *vm_ptr, int old_sp, int new_sp);

void arc_assign_reg(vm_t *vm_ptr, term_t *regs, const int reg_index, const term_t new_val);
void vm_arc_assign(vm_t *vm_ptr, int reg_index, term_t new_val);


//                                  //
// --- Boxed literals & Records --- //
//                                  //


term_t make_float(vm_t *vm_ptr, const double value);
double get_float(term_t term);

term_t make_string_with_len(vm_t *vm_ptr, const char *s, const size_t len);
term_t make_string(vm_t *vm_ptr, const char *s);
size_t get_string_len(term_t term);
const char *get_string_ptr(term_t term);

term_t make_record_from_pairs(vm_t *vm_ptr, record_field_t *pairs, const int count);

term_t make_opaque_ptr(vm_t *vm_ptr, void *ptr);
void *get_opaque_ptr(term_t term);

term_t make_cast_result(vm_t *vm_ptr, const bool success, const term_t value);
term_t rcl_perform_cast(vm_t *vm_ptr, term_t src, sym_id_t source_type, sym_id_t target_type, bool *success);


//                                      //
// --- Term Comparison & Operations --- //
//                                      //


bool term_equals(term_t root_a, term_t root_b);
term_t perform_substitution(vm_t *vm_ptr, term_t root, sym_id_t toRepId, term_t repl);

#define MAX_PRETTY_PRINT_DEPTH 50
char *term_to_string(vm_env_t *env_ptr, term_t term, const int depth, size_t *out_len, const bool show_liyh_specific);
void io_print_term(vm_env_t *env_ptr, const term_t term, const bool show_liyh_specific);

#endif
