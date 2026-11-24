/**
 * @file rcl_term.c
 * @author vanaur (https://github.com/vanaur)
 * @brief Implementation of term manipulation, records, equality and substitution.
 */

#include "rcl_term.h"
#include "rcl_env.h"
#include "rcl_vm.h"

/// This function allows to cache a result from lazy evaluation directly at the memory address where the
/// computation is delayed, so that we do not need to compute it again in the future or cache in another place.
void overwrite_with_indirection(vm_t *vm_ptr, const term_t thunk_ptr, const term_t res_ptr)
{
    term_header_t *h = AS_HEADER(thunk_ptr);
    const uint32_t old_arity = h->arity;

    // The thunk contained the arguments/captures needed to perform the calculation.
    // Now that the result has been obtained, these dependencies are no longer required.
    for (uint32_t i = 0; i < old_arity; i++)
    {
        term_t child = h->children[i];
        if (child && is_ptr(child))
            rc_decrement(&vm_ptr->dec_queue, child);
    }

    if (res_ptr && is_ptr(res_ptr))
        rc_increment(res_ptr);

    h->id = SYM_INDIRECT;
    h->arity = 1;
    h->children[0] = res_ptr;
}

/// Checks for infinite loop in lazy evaluation if the term is already being analyzed, else locks it as being analyzed.
void lock_and_check_thunk(term_t term)
{
    term_header_t *h = AS_HEADER(term);
    if (h->id == SYM_BLACK_HOLE)
    {
        fprintf(stderr, "Fatal error: cyclic thunk evaluation (Black Hole detected).\n");
        exit(1);
    }
    h->id = SYM_BLACK_HOLE;
}

/// Allocates a new term (symbol id with arity).
term_t arc_alloc_term(vm_t *vm_ptr, sym_id_t id, uint32_t arity)
{
    term_header_t *h = arena_alloc_term(&vm_ptr->arena, arity);

    h->rc = 0;
    h->id = id;
    h->arity = arity;

    return (term_t)h;
}

/// Allocates a specific amount of bytes referenced as the given symbol id.
term_t arc_alloc_leaf(vm_t *vm_ptr, sym_id_t id, size_t payload_bytes)
{
    const size_t arity = (payload_bytes + sizeof(term_t) - 1) / sizeof(term_t);
    term_header_t *h = arena_alloc_term(&vm_ptr->arena, arity);

    h->rc = 0;
    h->id = id;
    h->arity = (uint32_t)arity;

    return (term_t)h;
}

/// Cleans the stack window from old stack pointer to new stack pointer. This simply decrements
/// each references within the range `new_sp - old_sp` and put overwrite the stack with 0's.
void arc_clean_stack_window(vm_t *vm_ptr, const int old_sp, const int new_sp)
{
    for (int i = old_sp; i < new_sp; i++)
    {
        term_t obj = vm_ptr->stack[i];

        if (obj && is_ptr(obj))
            rc_decrement(&vm_ptr->dec_queue, obj);

        vm_ptr->stack[i] = 0;
    }
}

void arc_assign_reg(vm_t *vm_ptr, term_t *regs, const int reg_index, const term_t new_val)
{
    rc_assign(&vm_ptr->dec_queue, &regs[reg_index], new_val);
}

void vm_arc_assign(vm_t *vm_ptr, int reg_index, term_t new_val)
{
    rc_assign(&vm_ptr->dec_queue, &vm_ptr->stack[vm_ptr->bp + reg_index], new_val);
}

/// Creates a boxed value for a float.
term_t make_float(vm_t *vm_ptr, const double value)
{
    term_t term = arc_alloc_leaf(vm_ptr, SYM_FLOAT_NATIVE, sizeof(double));
    term_header_t *header = AS_HEADER(term);
    memcpy(header->children, &value, sizeof(double));
    return (term_t)header;
}

/// Assuming the given term is a boxed float representation, retrieves it.
double get_float(term_t term)
{
    if (is_int(term))
        return (double)get_int(term);

    double value;
    term_header_t *header = AS_HEADER(term);
    memcpy(&value, header->children, sizeof(double)); // double value is boxed inside the children of the term.
    return value;
}

/// Creates a boxed value for a string of the given length.
term_t make_string_with_len(vm_t *vm_ptr, const char *s, const size_t len)
{
    char *buff = malloc(len + 1);
    memcpy(buff, s, len);
    buff[len] = '\0';

    term_t term = arc_alloc_leaf(vm_ptr, SYM_STRING_NATIVE, 2 * sizeof(term_t));
    term_header_t *header = AS_HEADER(term);

    header->children[0] = (term_t)buff;
    header->children[1] = make_int(len);

    return (term_t)header;
}

/// Creates a bowed value for a string.
term_t make_string(vm_t *vm_ptr, const char *s)
{
    return make_string_with_len(vm_ptr, s, strlen(s));
}

/// Assuming the given term is a string, return its encoded length.
size_t get_string_len(term_t term)
{
    return (size_t)get_int(AS_HEADER(term)->children[1]);
}

/// Assuming the given term is a string, return its raw memory.
const char *get_string_ptr(term_t term)
{
    return (const char *)AS_HEADER(term)->children[0];
}

/// Record field comparator for sorting.
static int compare_fields(const void *a, const void *b)
{
    const record_field_t *fa = (const record_field_t *)a;
    const record_field_t *fb = (const record_field_t *)b;
    return (int)fa->key - (int)fb->key;
}

/// Given a list of pair `(symbol id, value)` creates a record of the given number of entries.
term_t make_record_from_pairs(vm_t *vm_ptr, record_field_t *pairs, const int count)
{
    qsort(pairs, count, sizeof(record_field_t), compare_fields);
    int unique_count = 0;

    if (count > 0)
    {
        int write_idx = 0;
        for (int read_idx = 0; read_idx < count; read_idx++)
        {
            if (read_idx < count - 1 && pairs[read_idx].key == pairs[read_idx + 1].key)
                continue;

            pairs[write_idx++] = pairs[read_idx];
        }
        unique_count = write_idx;
    }

    const uint32_t arity = 2 * unique_count;
    term_t term = arc_alloc_term(vm_ptr, SYM_RECORD_NATIVE, arity);
    term_header_t *header = AS_HEADER(term);

    for (int i = 0; i < unique_count; i++)
    {
        header->children[i * 2] = make_int(pairs[i].key);
        term_t val = pairs[i].value;

        if (val && is_ptr(val))
            rc_increment(val);

        header->children[i * 2 + 1] = val;
    }

    return (term_t)header;
}

/// Creates an actual pointer as a term.
term_t make_opaque_ptr(vm_t *vm_ptr, void *ptr)
{
    term_t term = arc_alloc_leaf(vm_ptr, SYM_PTR_NATIVE, sizeof(void *));
    term_header_t *header = AS_HEADER(term);
    header->children[0] = (term_t)ptr;
    return (term_t)header;
}

/// Assuming the term is an actual pointer, retrieves it.
void *get_opaque_ptr(term_t term)
{
    return (void *)AS_HEADER(term)->children[0];
}

/// Boxes a cast conversion into a record `{ success: Bool, value = term_t }`.
term_t make_cast_result(vm_t *vm_ptr, const bool success, const term_t value)
{
    record_field_t pairs[2];

    pairs[0].key = intern_symbol(vm_ptr->env_ptr, "success");
    pairs[0].value = make_int(success ? 1 : 0);

    pairs[1].key = intern_symbol(vm_ptr->env_ptr, "value");
    pairs[1].value = value;

    return make_record_from_pairs(vm_ptr, pairs, 2);
}

/// Try to cast a term of the given source type into a given targe type.
term_t rcl_perform_cast(vm_t *vm_ptr, term_t src, sym_id_t source_type, sym_id_t target_type, bool *success)
{
    *success = true;
    term_t result_val = make_int(0);

    if (source_type == SYM_INT_NATIVE)
    {
        int64_t val = get_int(src);
        if (target_type == SYM_FLOAT_NATIVE)
        {
            result_val = make_float(vm_ptr, (double)val);
        }
        else if (target_type == SYM_CHAR_NATIVE)
        {
            if (val < 0 || val > 0x10FFFF) *success = false;
            else result_val = make_char((uint32_t)val);
        }
        else if (target_type == SYM_STRING_NATIVE)
        {
            char buffer[64];
            snprintf(buffer, 64, "%lld", (long long)val);
            result_val = make_string(vm_ptr, buffer);
        }
        else if (target_type == SYM_INT_NATIVE)
        {
            result_val = src;
        }
        else
        {
            *success = false;
        }
    }
    else if (source_type == SYM_FLOAT_NATIVE)
    {
        double val = get_float(src);
        if (target_type == SYM_INT_NATIVE)
        {
            if (isnan(val) || isinf(val) || val > (double)INT64_MAX || val < (double)INT64_MIN)
                *success = false;
            else
                result_val = make_int((int64_t)val);
        }
        else if (target_type == SYM_STRING_NATIVE)
        {
            char buffer[64];
            snprintf(buffer, 64, "%.*g", DBL_DIG, val);
            result_val = make_string(vm_ptr, buffer);
        }
        else if (target_type == SYM_FLOAT_NATIVE)
        {
            result_val = src;
        }
        else
        {
            *success = false;
        }
    }
    else if (source_type == SYM_CHAR_NATIVE)
    {
        uint32_t val = get_char(src);
        if (target_type == SYM_INT_NATIVE)
        {
            result_val = make_int((int64_t)val);
        }
        else if (target_type == SYM_STRING_NATIVE)
        {
            char buffer[2] = { (char)val, '\0' };
            result_val = make_string(vm_ptr, buffer);
        }
        else if (target_type == SYM_CHAR_NATIVE)
        {
            result_val = src;
        }
        else
        {
            *success = false;
        }
    }
    else if (source_type == SYM_STRING_NATIVE)
    {
        const char *str = get_string_ptr(src);
        if (target_type == SYM_INT_NATIVE)
        {
            char *endptr;
            long long res = strtoll(str, &endptr, 10);
            if (*str != '\0' && *endptr == '\0') result_val = make_int(res);
            else *success = false;
        }
        else if (target_type == SYM_FLOAT_NATIVE)
        {
            char *endptr;
            double res = strtod(str, &endptr);
            if (*str != '\0' && *endptr == '\0') result_val = make_float(vm_ptr, res);
            else *success = false;
        }
        else if (target_type == SYM_CHAR_NATIVE)
        {
            if (str[0] != '\0' && str[1] == '\0') result_val = make_char((uint32_t)str[0]);
            else *success = false;
        }
        else if (target_type == SYM_STRING_NATIVE)
        {
            result_val = src;
        }
        else
        {
            *success = false;
        }
    }
    else
    {
        *success = false;
    }

    return result_val;
}

typedef struct
{
    term_t a;
    term_t b;
} eq_pair_t;

/// Check if the two given terms are structurally equals, performing no recursion.
bool term_equals(term_t root_a, term_t root_b)
{
    root_a = resolve_indirection(root_a);
    root_b = resolve_indirection(root_b);

    if (root_a == root_b)
        return true; // same reference

    if ((root_a & TAG_MASK) != (root_b & TAG_MASK))
        return false; // not the same type

    if (is_int(root_a) || is_char(root_a))
        return false; // because `root_a == root_b` would already be true otherwise

    size_t capacity = INITIAL_CAPACITY;
    size_t sp = 0;
    eq_pair_t *stack = malloc(capacity * sizeof(eq_pair_t));
    stack[sp++] = (eq_pair_t){ root_a, root_b };

    while (sp > 0)
    {
        eq_pair_t p = stack[--sp];
        p.a = resolve_indirection(p.a);
        p.b = resolve_indirection(p.b);

        if (p.a == p.b)
            continue;

        if ((p.a & TAG_MASK) != (p.b & TAG_MASK) || !is_ptr(p.a))
        {
            free(stack);
            return false; // not the same type or not a pointer (otherwise previous check would have returned true)
        }

        const term_header_t *ha = AS_HEADER(p.a);
        const term_header_t *hb = AS_HEADER(p.b);

        if (ha->id != hb->id)
        {
            free(stack);
            return false; // not the same symbol identifier
        }

        if (ha->id == SYM_FLOAT_NATIVE)
        {
            if (get_float(p.a) != get_float(p.b))
            {
                free(stack);
                return false; // not the same float value
            }

            continue;
        }

        if (ha->id == SYM_STRING_NATIVE)
        {
            if (get_int(ha->children[1]) != get_int(hb->children[1]))
            {
                free(stack);
                return false; // not the same string size
            }

            if (strcmp((const char *)ha->children[0], (const char *)hb->children[0]) != 0)
            {
                free(stack);
                return false; // not the same string
            }

            continue;
        }

        if (ha->arity != hb->arity)
        {
            free(stack);
            return false; // symbols have not the same arity
        }

        if (sp + ha->arity > capacity)
        {
            capacity = (sp + ha->arity) * 2;
            stack = realloc(stack, capacity * sizeof(eq_pair_t));
        }

        // loop with inner children
        for (uint32_t i = 0; i < ha->arity; i++)
            stack[sp++] = (eq_pair_t){ ha->children[i], hb->children[i] };
    }

    free(stack);
    return true; // when all the inner structures has been checked, it remains nothing,
                 // so the terms share the same structure and are structurally equal.
}

typedef struct
{
    term_t term;
    term_header_t *header;
    uint32_t next_child;
} subst_frame_t;

/// Struturally replaces the given symbol (id) of the given root by the given replacement, performing no recursion.
/// The result is a new allocated term and the original remains unchanged. 
term_t perform_substitution(vm_t *vm_ptr, term_t root, sym_id_t toRepId, term_t repl)
{
    root = resolve_indirection(root);
    if (!is_ptr(root)) return root;

    size_t work_capacity = INITIAL_CAPACITY;
    size_t work_sp = 0;

    size_t result_capacity = INITIAL_CAPACITY;
    size_t result_sp = 0;

    subst_frame_t *work_stack = malloc(work_capacity * sizeof(subst_frame_t));
    term_t *result_stack = malloc(result_capacity * sizeof(term_t));

    work_stack[work_sp++] = (subst_frame_t){ root, AS_HEADER(root), 0 };

    while (work_sp > 0)
    {
        subst_frame_t *frame = &work_stack[work_sp - 1];

        if (frame->next_child < frame->header->arity)
        {
            term_t child = frame->header->children[frame->next_child++];
            child = resolve_indirection(child);

            if (!is_ptr(child))
            {
                if (result_sp == result_capacity)
                {
                    result_capacity *= 2;
                    result_stack = realloc(result_stack, result_capacity * sizeof(term_t));
                }
                result_stack[result_sp++] = child;
            }
            else
            {
                if (work_sp == work_capacity)
                {
                    work_capacity *= 2;
                    work_stack = realloc(work_stack, work_capacity * sizeof(subst_frame_t));
                    frame = &work_stack[work_sp - 1];
                }
                work_stack[work_sp++] = (subst_frame_t){ child, AS_HEADER(child), 0 };
            }
            continue;
        }

        work_sp--;
        const uint32_t arity = frame->header->arity;
        term_t *child_results = &result_stack[result_sp - arity];

        bool children_changed = false;
        for (uint32_t i = 0; i < arity; i++)
        {
            if (child_results[i] != frame->header->children[i])
            {
                children_changed = true;
                break;
            }
        }

        bool self_changed = (frame->header->id == toRepId);
        term_t final_res = (term_t)NULL;

        if (!children_changed && !self_changed)
            final_res = frame->term;

        else if (self_changed && arity == 0)
            final_res = repl;

        else if (self_changed && is_ptr(repl) && AS_HEADER(repl)->id == SYM_CLOSURE)
        {
            uint32_t new_arity = arity + 1;
            term_t susp = arc_alloc_term(vm_ptr, SYM_SUSPENDED_CALL, new_arity);
            term_header_t *h = AS_HEADER(susp);

            if (repl && is_ptr(repl)) rc_increment(repl);
            h->children[0] = repl;

            for (uint32_t i = 0; i < arity; i++)
            {
                term_t child = child_results[i];
                if (child && is_ptr(child)) rc_increment(child);
                h->children[i + 1] = child;
            }
            final_res = susp;
        }
        else
        {
            sym_id_t new_id = (self_changed && is_ptr(repl)) ? AS_HEADER(repl)->id : frame->header->id;
            term_t new_term = arc_alloc_term(vm_ptr, new_id, arity);
            term_header_t *h = AS_HEADER(new_term);

            for (uint32_t i = 0; i < arity; i++)
            {
                term_t child = child_results[i];
                if (child && is_ptr(child)) rc_increment(child);
                h->children[i] = child;
            }
            final_res = new_term;
        }

        result_sp -= arity;
        if (result_sp == result_capacity)
        {
            result_capacity *= 2;
            result_stack = realloc(result_stack, result_capacity * sizeof(term_t));
        }
        result_stack[result_sp++] = final_res;
    }

    const term_t final = result_stack[0];
    free(work_stack);
    free(result_stack);

    return final;
}

/// Return a pointer to a string associated to a pretty print of the term.
char *term_to_string(vm_env_t *env_ptr, term_t term, const int depth, size_t *out_len, const bool show_liyh_specific)
{
    term = resolve_indirection(term);

    size_t capacity = 256;
    size_t length = 0;
    char *buffer = malloc(capacity);
    if (!buffer) return NULL;

    #define APPEND(fmt, ...) do { \
        int needed = snprintf(buffer + length, capacity - length, fmt, ##__VA_ARGS__); \
        if (needed >= (int)(capacity - length)) { \
            capacity = length + needed + 256; \
            char *new_buf = realloc(buffer, capacity); \
            if (!new_buf) { free(buffer); return NULL; } \
            buffer = new_buf; \
            snprintf(buffer + length, capacity - length, fmt, ##__VA_ARGS__); \
        } \
        length += needed; \
    } while(0)

    if (is_int(term))
        APPEND("%lld", (long long)get_int(term));

    else if (is_char(term))
        APPEND("'%c'", (char)get_char(term));

    else if (is_bool(term))
        APPEND("%s", get_bool(term) ? "true" : "false");

    else if (is_ptr(term))
    {
        const term_header_t *header = AS_HEADER(term);

        if (header->id == SYM_STRING_NATIVE)
            //APPEND("\"%s\"", (char *)header->children[0]);
            APPEND("%s", (char *)header->children[0]);

        else if (header->id == SYM_FLOAT_NATIVE)
        {
            const double value = get_float(term);

            if (value == floor(value) && fabs(value) < 1e15)
                APPEND("%.1f", value);
            else
                APPEND("%.*g", DBL_DIG, value);
        }

        else if (header->id == SYM_RECORD_NATIVE)
        {
            APPEND("{ ");
            const int field_count = header->arity / 2;

            for (int i = 0; i < field_count; i++)
            {
                if (i > 0) APPEND(", ");

                const sym_id_t field_id = (sym_id_t)get_int(header->children[i * 2]);
                APPEND("%s = ", symbol_name(env_ptr, field_id));

                char *child_str = term_to_string(env_ptr, header->children[i * 2 + 1], depth + 1, NULL, show_liyh_specific);
                if (child_str)
                {
                    APPEND("%s", child_str);
                    free(child_str);
                }
            }
            APPEND(" }");
        }

        else if (header->id == SYM_CLOSURE)
            APPEND("<closure@%lld>", (long long)get_int(header->children[0]));

        else if (header->id == SYM_PTR_NATIVE)
            APPEND("<ptr%p>", get_opaque_ptr(term));

        else if (header->id == SYM_BUFFER_NATIVE)
            APPEND("<buff%p>", (void *) AS_HEADER(term)->children[0]);

        else if (header->id == SYM_THUNK)
            APPEND("<thunk@%lld>", (long long)get_int(header->children[0]));

        else if (header->id == SYM_BLACK_HOLE)
            APPEND("<cycle>");

        else
        {
            APPEND("%s", symbol_name(env_ptr, header->id));

            if (header->arity > 0) {
                if (depth >= MAX_PRETTY_PRINT_DEPTH)
                    APPEND("[...]");

                else
                {
                    APPEND("[");
                    for (uint32_t i = 0; i < header->arity; i++)
                    {
                        if (i > 0) APPEND(", ");

                        char *child_str = term_to_string(env_ptr, header->children[i], depth + 1, NULL, show_liyh_specific);
                        if (child_str)
                        {
                            APPEND("%s", child_str);
                            free(child_str);
                        }
                    }
                    APPEND("]");
                }
            }
        }
    }

    else
        APPEND("<?>");

    #undef APPEND

    if (out_len) *out_len = length;
    return buffer;
}

/// Pretty print the given term to the terminal.
void io_print_term(vm_env_t *env_ptr, const term_t term, const bool show_liyh_specific)
{
    char *s = term_to_string(env_ptr, term, 0, NULL, show_liyh_specific);
    printf("%s", s);
    free(s);
}
