/**
 * @file rcl_vm.c
 * @author vanaur (https://github.com/vanaur)
 * @brief Implementation of the Virtual Machine execution engine.
 */

#include "rcl_vm.h"

vm_t *create_vm(vm_env_t *env_ptr)
{
    vm_t *vm = calloc(1, sizeof(vm_t));

    vm->stack_capacity = INITIAL_STACK_CAPACITY;
    vm->stack = calloc(vm->stack_capacity, sizeof(term_t));

    vm->frames_capacity = INITIAL_FRAMES_CAPACITY;
    vm->frames = calloc(vm->frames_capacity, sizeof(frame_t));

    vm->sp = 0;
    vm->bp = 0;
    vm->fp = 0;
    vm->pc = 0;
    vm->env_ptr = env_ptr;

    init_arena(&vm->arena);
    init_queue(&vm->dec_queue);

    return vm;
}

void destroy_vm(vm_t *vm_ptr)
{
    if (vm_ptr == NULL)
        return;

    for (size_t i = 0; i < vm_ptr->stack_capacity; i++)
    {
        if (vm_ptr->stack[i] && is_ptr(vm_ptr->stack[i]))
            rc_decrement(&vm_ptr->dec_queue, vm_ptr->stack[i]);
    }

    drain_queue(&vm_ptr->dec_queue, &vm_ptr->arena);

    free_queue(&vm_ptr->dec_queue);
    arena_free(&vm_ptr->arena);

    free(vm_ptr->stack);
    free(vm_ptr->frames);
    free(vm_ptr);
}

void grow_stack(vm_t *vm_ptr, const int needed)
{
    size_t new_capacity = vm_ptr->stack_capacity * 2;
    if (new_capacity < vm_ptr->stack_capacity + needed)
        new_capacity = vm_ptr->stack_capacity + needed + 1024;

    const size_t new_size_bytes = new_capacity * sizeof(term_t);
    if (new_size_bytes > MAX_STACK_BYTES)
    {
        fprintf(stderr, "Fatal Error: Stack Overflow.\n");
        fprintf(stderr, "Memory limit reached (%d MB).\n", LIMIT);
        exit(1);
    }

    term_t *new_stack = realloc(vm_ptr->stack, new_capacity * sizeof(term_t));
    const size_t old_size = vm_ptr->stack_capacity * sizeof(term_t);
    const size_t new_size = new_capacity * sizeof(term_t);
    memset((char *)new_stack + old_size, 0, new_size - old_size);

    vm_ptr->stack = new_stack;
    vm_ptr->stack_capacity = new_capacity;
}

void grow_frames(vm_t *vm_ptr)
{
    const size_t new_capacity = vm_ptr->frames_capacity * 2;
    const size_t new_size_bytes = new_capacity * sizeof(frame_t);

    if (new_size_bytes > MAX_FRAMES_BYTES)
    {
        fprintf(stderr, "Fatal Error: Stack Overflow.\n");
        fprintf(stderr, "Memory limit reached (%d MB).\n", LIMIT);
        exit(1);
    }

    frame_t *new_frames = realloc(vm_ptr->frames, new_capacity * sizeof(frame_t));
    const size_t old_size_bytes = vm_ptr->frames_capacity * sizeof(frame_t);
    memset((char *)new_frames + old_size_bytes, 0, new_size_bytes - old_size_bytes);

    vm_ptr->frames = new_frames;
    vm_ptr->frames_capacity = new_capacity;
}

void vm_do_call(
    vm_t *vm,
    int target_pc,
    int arg_count,
    const term_t *args,
    int dst_reg,
    term_t closure_env,
    term_t thunk)
{
    if (unlikely((size_t)vm->fp + 1 >= vm->frames_capacity))
        grow_frames(vm);

    int needed = arg_count + STACK_FRAME_PADDING;
    if (unlikely((size_t)vm->sp + needed >= vm->stack_capacity))
    {
        ptrdiff_t args_offset = -1;
        if (args != NULL && args >= vm->stack && args < vm->stack + vm->stack_capacity)
            args_offset = args - vm->stack;
        
        grow_stack(vm, needed);

        if (args_offset >= 0)
            args = vm->stack + args_offset;
    }

    vm->frames[vm->fp++] = (frame_t){
        .ret_pc = vm->pc,
        .prev_bp = vm->bp,
        .dst_reg = dst_reg,
        .closure_env = closure_env,
        .thunk = thunk
    };

    term_t *dst_args = vm->stack + vm->sp;
    if (arg_count > 0 && args != NULL)
    {
        for (int i = 0; i < arg_count; i++)
        {
            term_t arg = args[i];
            dst_args[i] = arg;
            if (arg && is_ptr(arg))
                rc_increment(arg);
        }
    }
    memset(dst_args + arg_count, 0, STACK_FRAME_PADDING * sizeof(term_t));

    vm->bp = vm->sp;
    vm->sp += needed;
    vm->pc = target_pc;
}

int instruction_test_tag(
    vm_t *vm_ptr,
    term_t *regs,
    int *pc,
    int *labels,
    const int src_reg,
    const int tag_id,
    const int fail_label)
{
    (void)vm_ptr;
    const term_t val = resolve_indirection(regs[src_reg]);
    const sym_id_t toTest = (sym_id_t)tag_id;
    bool matches = false;

    if (toTest == SYM_NUM_NATIVE)
    {
        if (is_int(val))
            matches = true;

        else if (is_ptr(val))
            matches = (AS_HEADER(val)->id == SYM_FLOAT_NATIVE);
    }
    else if (is_int(val))
        matches = (toTest == SYM_INT_NATIVE);

    else if (is_char(val))
        matches = (toTest == SYM_CHAR_NATIVE);

    else if (is_bool(val))
        matches = (toTest == SYM_BOOL_NATIVE);

    else if (is_ptr(val))
        matches = (AS_HEADER(val)->id == toTest);

    if (!matches)
        *pc = labels[fail_label];

    return EXIT_SUCCESS;
}

int instruction_apply(
    vm_t *vm_ptr,
    term_t *regs,
    const int fn_reg,
    const int arg_offset,
    const int arg_count,
    const int dst_reg)
{
    const term_t fn = resolve_indirection(regs[fn_reg]);
    int target = -1;
    term_t env_closure = 0;

    if (is_ptr(fn) && AS_HEADER(fn)->id == SYM_CLOSURE)
    {
        target = vm_ptr->env_ptr->labels[(int)get_int(AS_HEADER(fn)->children[0])];
        env_closure = fn;
    }
    else if (is_ptr(fn) && AS_HEADER(fn)->arity == 0)
    {
        const sym_id_t sym_id = AS_HEADER(fn)->id;
        if (sym_id < vm_ptr->env_ptr->dispatch_table_capacity)
        {
            dispatch_table_t *entry = vm_ptr->env_ptr->dispatch_table[sym_id];
            while (entry != NULL)
            {
                if (entry->arity == arg_count)
                {
                    target = vm_ptr->env_ptr->labels[entry->label];
                    break;
                }
                entry = entry->next;
            }
        }
    }

    if (target != -1)
    {
        vm_do_call(
            vm_ptr,
            target,
            arg_count,
            &regs[arg_offset],
            dst_reg,
            env_closure,
            0
        );
    }
    else
    {
        const sym_id_t sym_id = is_ptr(fn) ? AS_HEADER(fn)->id : SYM_INT_NATIVE;
        const term_t value = arc_alloc_term(vm_ptr, sym_id, arg_count);
        term_header_t *h = AS_HEADER(value);

        for (int i = 0; i < arg_count; i++)
        {
            term_t arg = regs[arg_offset + i];
            if (arg && is_ptr(arg)) rc_increment(arg);
            h->children[i] = arg;
        }

        arc_assign_reg(vm_ptr, regs, dst_reg, value);
    }

    return EXIT_SUCCESS;
}

int instruction_force(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int src_reg)
{
    const term_t t = resolve_indirection(regs[src_reg]);

    if (!is_ptr(t))
    {
        arc_assign_reg(vm_ptr, regs, dst_reg, t);
        return EXIT_SUCCESS;
    }

    term_header_t *h = AS_HEADER(t);

    if (IS_USER_DATA(h->id))
    {
        const sym_id_t sym_id = h->id;
        const int arg_count = h->arity;

        int target = -1;
        if (sym_id < vm_ptr->env_ptr->dispatch_table_capacity)
        {
            dispatch_table_t *entry = vm_ptr->env_ptr->dispatch_table[sym_id];
            while (entry != NULL)
            {
                if (entry->arity == arg_count)
                {
                    target = vm_ptr->env_ptr->labels[entry->label];
                    break;
                }
                entry = entry->next;
            }
        }

        if (target != -1)
        {
            vm_do_call(
                vm_ptr,
                target,
                arg_count,
                h->children,
                dst_reg,
                0,
                0
            );
            return EXIT_SUCCESS;
        }

        int ffi_target = -1;
        for (size_t i = 0; i < vm_ptr->env_ptr->ffi_count; i++)
        {
            if (vm_ptr->env_ptr->ffi_table[i]->sym_id == sym_id &&
                (int)vm_ptr->env_ptr->ffi_table[i]->arity == arg_count)
            {
                ffi_target = (int)i;
                break;
            }
        }

        if (ffi_target != -1)
            return instruction_call_ffi(vm_ptr, regs, dst_reg, ffi_target, h->children);

        arc_assign_reg(vm_ptr, regs, dst_reg, t);
        return EXIT_SUCCESS;
    }

    if (h->id != SYM_THUNK && h->id != SYM_BLACK_HOLE && h->id != SYM_SUSPENDED_CALL)
    {
        arc_assign_reg(vm_ptr, regs, dst_reg, t);
        return EXIT_SUCCESS;
    }

    lock_and_check_thunk(t);

    if (h->id == SYM_SUSPENDED_CALL)
    {
        const term_t closure_term = h->children[0];
        const term_header_t *closure_h = AS_HEADER(closure_term);
        const int target_label = (int)get_int(closure_h->children[0]);
        const int arg_count = h->arity - 1;

        vm_do_call(
            vm_ptr,
            vm_ptr->env_ptr->labels[target_label],
            arg_count,
            &h->children[1],
            dst_reg,
            closure_term,
            t
        );
        return EXIT_SUCCESS;
    }

    const int target_label = (int)get_int(h->children[0]);
    vm_do_call(
        vm_ptr,
        vm_ptr->env_ptr->labels[target_label],
        0,
        NULL,
        dst_reg,
        (term_t)h,
        t
    );

    return EXIT_SUCCESS;
}

int instruction_cast(
    vm_t *vm_ptr,
    term_t *regs,
    const int dst_reg,
    const int src_reg,
    const int target_type_id,
    const int source_type_id)
{
    const term_t src = resolve_indirection(regs[src_reg]);
    const sym_id_t target_type = (sym_id_t)target_type_id;
    const sym_id_t source_type = (sym_id_t)source_type_id;

    bool type_match = false;

    if (source_type == SYM_INT_NATIVE)
        type_match = is_int(src);

    else if (source_type == SYM_CHAR_NATIVE)
        type_match = is_char(src);

    else if (is_ptr(src))
        type_match = (AS_HEADER(src)->id == source_type);

    if (!type_match)
    {
        const term_t value = make_cast_result(vm_ptr, false, make_int(0));
        arc_assign_reg(vm_ptr, regs, dst_reg, value);
        return EXIT_SUCCESS;
    }

    bool success = true;
    term_t converted = rcl_perform_cast(vm_ptr, src, source_type, target_type, &success);
    const term_t value = make_cast_result(vm_ptr, success, success ? converted : make_int(0));

    arc_assign_reg(vm_ptr, regs, dst_reg, value);
    return EXIT_SUCCESS;
}

/// Create a cons/cell linked list of strings for the arguments of the main function.
term_t rcl_make_string_list(vm_t *vm_ptr, int argc, const char *argv[])
{
    const sym_id_t nil_id = intern_symbol(vm_ptr->env_ptr, "Nil");
    const sym_id_t cons_id = intern_symbol(vm_ptr->env_ptr, "Cons");

    term_t current_list = arc_alloc_term(vm_ptr, nil_id, 0);

    for (int i = argc - 1; i >= 0; i--)
    {
        term_t str_val = make_string(vm_ptr, argv[i]);
        term_t cons_term = arc_alloc_term(vm_ptr, cons_id, 2);
        term_header_t *h = AS_HEADER(cons_term);

        if (str_val && is_ptr(str_val)) rc_increment(str_val);
        h->children[0] = str_val;

        if (current_list && is_ptr(current_list)) rc_increment(current_list);
        h->children[1] = current_list;

        current_list = cons_term;
    }

    return current_list;
}

void print_stack_trace(vm_t *vm_ptr)
{
    fprintf(stderr, "\n----------------------------------------------------------");
    fprintf(stderr, "\nStack trace:\n");
    fprintf(stderr, "  at pc: %d  <-- Crash occurred here\n", vm_ptr->pc - 1);

    for (int i = vm_ptr->fp - 1; i >= 0; i--)
    {
        frame_t *frame = &vm_ptr->frames[i];
        fprintf(stderr, "  at pc: %d\n", frame->ret_pc - 1);
    }
    fprintf(stderr, "----------------------------------------------------------\n");
}

#define BINARY_OP(op) do { \
    const term_t l = resolve_indirection(regs[instr.b]); \
    const term_t r = resolve_indirection(regs[instr.c]); \
    if (is_int(l) && is_int(r)) { \
        const term_t value = make_int(get_int(l) op get_int(r)); \
        arc_assign_reg(vm_ptr, regs, instr.a, value); \
    } \
    else if (is_numeric(l) && is_numeric(r)) { \
        const term_t value = make_float(vm_ptr, get_float(l) op get_float(r)); \
        arc_assign_reg(vm_ptr, regs, instr.a, value); \
    } \
    else { \
        char *sl = term_to_string(vm_ptr->env_ptr, l, 3, NULL, false); \
        char *sr = term_to_string(vm_ptr->env_ptr, r, 3, NULL, false); \
        fprintf(stderr, "Runtime Error: Invalid operands for arithmetic operation. Expected numbers, got '%s' and '%s'.\n", sl, sr); \
        if (sl) free(sl); \
        if (sr) free(sr); \
        return_value = EXIT_FAILURE; \
        run = false; \
    } \
} while(0)

#define COMPARE_OP(op) do { \
    const term_t l = resolve_indirection(regs[instr.b]); \
    const term_t r = resolve_indirection(regs[instr.c]); \
    if (is_int(l) && is_int(r)) { \
        const term_t value = make_bool(get_int(l) op get_int(r)); \
        arc_assign_reg(vm_ptr, regs, instr.a, value); \
    } \
    else if (is_numeric(l) && is_numeric(r)) { \
        const term_t value = make_bool(get_float(l) op get_float(r)); \
        arc_assign_reg(vm_ptr, regs, instr.a, value); \
    } \
    else { \
        char *sl = term_to_string(vm_ptr->env_ptr, l, 3, NULL, false); \
        char *sr = term_to_string(vm_ptr->env_ptr, r, 3, NULL, false); \
        fprintf(stderr, "Runtime Error: Type mismatch in comparison. Expected numbers, got '%s' and '%s'.\n", sl, sr); \
        if (sl) free(sl); \
        if (sr) free(sr); \
        return_value = EXIT_FAILURE; \
        run = false; \
    } \
} while(0)

int run_vm(vm_t *vm_ptr, const int entry, term_t program_args)
{
    if (entry >= (int)vm_ptr->env_ptr->labels_capacity || vm_ptr->env_ptr->labels[entry] < 0)
    {
        fprintf(stderr, "Invalid entry label: .L%d\n", entry);
        exit(1);
    }

    instr_t *program = vm_ptr->env_ptr->program;
    int *labels = vm_ptr->env_ptr->labels;

    vm_ptr->pc = labels[entry];
    vm_ptr->bp = 0;
    vm_ptr->sp = 256;
    vm_ptr->fp = 0;

    memset(vm_ptr->stack, 0, vm_ptr->stack_capacity * sizeof(term_t));
    arc_assign_reg(vm_ptr, vm_ptr->stack, 0, program_args);

    bool run = true;
    int return_value = EXIT_SUCCESS;

    while (run)
    {
        const instr_t instr = program[vm_ptr->pc++];
        term_t *regs = &vm_ptr->stack[vm_ptr->bp]; // register window onto the stack (but this is an implementation detail)

        switch (instr.op)
        {
        // HALT exit_code
        case INSTR_HALT:
        {
            return_value = instr.a;
            run = false;
            break;
        }

        // MOV dst_reg, src_reg
        case INSTR_MOV:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, regs[instr.b]);
            break;
        }

        // TEST_TAG src_reg, tag_id, fail_label
        case INSTR_TEST_TAG:
        {
            if (unlikely(instruction_test_tag(vm_ptr, regs, &vm_ptr->pc, labels, instr.a, instr.b, instr.c) != EXIT_SUCCESS))
            {
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // DECONSTRUCT dst_reg, src_reg, index
        case INSTR_DECONSTRUCT:
        {
            const term_t t = resolve_indirection(regs[instr.b]);
            arc_assign_reg(vm_ptr, regs, instr.a, AS_HEADER(t)->children[instr.c]);
            break;
        }

        // ARITY dst_reg, src_reg
        //
        // Reads the arity (number of children) of a structured term into
        // dst_reg, as a tagged int. Used to iterate over the children of
        // variable-arity nodes (e.g. flattened AC operators) at runtime.
        case INSTR_ARITY:
        {
            const term_t t = resolve_indirection(regs[instr.b]);
            if (!is_ptr(t))
            {
                fprintf(stderr, "Runtime Error: ARITY expects a structured term.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }
            arc_assign_reg(vm_ptr, regs, instr.a, make_int(AS_HEADER(t)->arity));
            break;
        }

        // DECONSTRUCT_DYN dst_reg, src_reg, index_reg
        //
        // Same as DECONSTRUCT, but the child index is read from a register
        // (computed at runtime) rather than taken as an immediate constant.
        // Needed to index into the children of a variable-arity node, where
        // the index isn't known until the node itself is inspected (ARITY).
        case INSTR_DECONSTRUCT_DYN:
        {
            const term_t t = resolve_indirection(regs[instr.b]);
            if (!is_ptr(t))
            {
                fprintf(stderr, "Runtime Error: DECONSTRUCT_DYN expects a structured term.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            const term_t index_val = resolve_indirection(regs[instr.c]);
            if (!is_int(index_val))
            {
                fprintf(stderr, "Runtime Error: DECONSTRUCT_DYN index must be an integer.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            const int64_t index = get_int(index_val);
            const term_header_t *h = AS_HEADER(t);

            if (index < 0 || (uint32_t)index >= h->arity)
            {
                fprintf(stderr, "Runtime Error: DECONSTRUCT_DYN index out of bounds (%lld for arity %u).\n",
                        (long long)index, h->arity);
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            arc_assign_reg(vm_ptr, regs, instr.a, h->children[index]);
            break;
        }

        // RESERVE count
        case INSTR_RESERVE:
        {
            const int count = instr.a;
            const int needed = vm_ptr->bp + count;

            if (unlikely((size_t)needed >= vm_ptr->stack_capacity))
                grow_stack(vm_ptr, count);

            if (needed > vm_ptr->sp)
            {
                memset(vm_ptr->stack + vm_ptr->sp, 0, (needed - vm_ptr->sp) * sizeof(term_t));
                vm_ptr->sp = needed;
            }
            break;
        }

        // JUMP label
        case INSTR_JUMP:
        {
            vm_ptr->pc = labels[instr.a];
            break;
        }

        // JUMP_FALSE src_reg, label
        case INSTR_JUMP_FALSE:
        {
            const term_t val = resolve_indirection(regs[instr.a]);
            if (!is_bool(val))
            {
                char *s = term_to_string(vm_ptr->env_ptr, val, 3, NULL, false);
                fprintf(stderr, "Runtime Error: Condition must be a boolean (got value '%s').\n", s ? s : "<null>");
                if (s) free(s);
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            if (get_bool(val) == 0)
                vm_ptr->pc = labels[instr.b];

            break;
        }

        // JUMP_TRUE src_reg, label
        case INSTR_JUMP_TRUE:
        {
            const term_t val = resolve_indirection(regs[instr.a]);
            if (!is_bool(val))
            {
                char *s = term_to_string(vm_ptr->env_ptr, val, 3, NULL, false);
                fprintf(stderr, "Runtime Error: Condition must be a boolean (got value '%s').\n", s ? s : "<null>");
                if (s) free(s);
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            if (get_bool(val) != 0)
                vm_ptr->pc = labels[instr.b];

            break;
        }

        // CALL label, arg_offset, arg_count, dst_reg
        case INSTR_CALL:
        {
            vm_do_call(vm_ptr, labels[instr.a], instr.c, &regs[instr.b], instr.d, 0, 0);
            break;
        }

        // CALL_FFI dst_reg, ffi_index, args_start_reg
        case INSTR_CALL_FFI:
        {
            if (instruction_call_ffi(vm_ptr, regs, instr.a, instr.b, &regs[instr.c]) != EXIT_SUCCESS)
            {
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // BUFFER_ALLOC dst_reg, size_reg
        case INSTR_BUFFER_ALLOC:
        {
            const int64_t size = get_int(resolve_indirection(regs[instr.b]));
            const term_t value = arc_alloc_leaf(vm_ptr, SYM_BUFFER_NATIVE, 2 * sizeof(term_t));
            term_header_t *h = AS_HEADER(value);

            void *raw_mem = calloc(1, size);
            h->children[0] = (term_t)raw_mem;
            h->children[1] = make_int(size);

            arc_assign_reg(vm_ptr, regs, instr.a, (term_t)h);
            break;
        }

        // BUFFER_GET dst_reg, buf_reg, index_reg
        case INSTR_BUFFER_GET:
        {
            term_t buf_term = resolve_indirection(regs[instr.b]);
            if (!is_ptr(buf_term) || AS_HEADER(buf_term)->id != SYM_BUFFER_NATIVE)
            {
                fprintf(stderr, "Fatal error: Expected Buffer.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }
            term_header_t *h = AS_HEADER(buf_term);
            const int64_t index = get_int(resolve_indirection(regs[instr.c]));
            uint8_t *buf_mem = (uint8_t *)h->children[0];
            const int64_t size = get_int(h->children[1]);

            if (index >= 0 && index < size)
            {
                arc_assign_reg(vm_ptr, regs, instr.a, make_int(buf_mem[index]));
            }
            else
            {
                fprintf(stderr, "Fatal error: Buffer Index Out of Bounds.\n");
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // BUFFER_SET buf_reg, index_reg, val_reg
        case INSTR_BUFFER_SET:
        {
            term_t buf_term = resolve_indirection(regs[instr.a]);
            if (!is_ptr(buf_term) || AS_HEADER(buf_term)->id != SYM_BUFFER_NATIVE)
            {
                fprintf(stderr, "Fatal error: Expected Buffer.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }
            term_header_t *h = AS_HEADER(buf_term);
            const int64_t index = get_int(resolve_indirection(regs[instr.b]));
            const int64_t val = get_int(resolve_indirection(regs[instr.c]));
            uint8_t *buf_mem = (uint8_t *)h->children[0];
            const int64_t size = get_int(h->children[1]);

            if (index >= 0 && index < size)
            {
                buf_mem[index] = (uint8_t)val;
            }
            else
            {
                fprintf(stderr, "Fatal error: Buffer Index Out of Bounds.\n");
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // BUFFER_REALLOC buf_reg, new_size_reg
        case INSTR_BUFFER_REALLOC:
        {
            term_t buf_term = resolve_indirection(regs[instr.a]);
            if (!is_ptr(buf_term) || AS_HEADER(buf_term)->id != SYM_BUFFER_NATIVE)
            {
                fprintf(stderr, "Fatal error: Expected Buffer.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }
            term_header_t *h = AS_HEADER(buf_term);
            const int64_t new_size = get_int(resolve_indirection(regs[instr.b]));
            void *old_mem = (void *)h->children[0];
            const int64_t old_size = get_int(h->children[1]);
            void *new_mem = realloc(old_mem, new_size);

            if (new_size > old_size)
                memset((uint8_t *)new_mem + old_size, 0, new_size - old_size);

            h->children[0] = (term_t)new_mem;
            h->children[1] = make_int(new_size);
            break;
        }

        // TAILCALL label, arg_offset, arg_count
        case INSTR_TAILCALL:
        {
            const int arg_offset = instr.b;
            const int arg_count = instr.c;

            term_t args_buffer[arg_count > 0 ? arg_count : 1];
            if (arg_count > 0)
                memcpy(args_buffer, &regs[arg_offset], arg_count * sizeof(term_t));

            for (int i = 0; i < arg_count; i++)
            {
                if (args_buffer[i] && is_ptr(args_buffer[i]))
                    rc_increment(args_buffer[i]);
            }

            if (vm_ptr->sp > vm_ptr->bp)
                arc_clean_stack_window(vm_ptr, vm_ptr->bp, vm_ptr->sp);

            if (arg_count > 0)
                memcpy(&vm_ptr->stack[vm_ptr->bp], args_buffer, arg_count * sizeof(term_t));

            vm_ptr->sp = vm_ptr->bp + arg_count + STACK_FRAME_PADDING;
            vm_ptr->pc = labels[instr.a]; // reuse the same label and the same memory
            break;
        }

        // RET src_reg
        case INSTR_RET:
        {
            const int src_reg = instr.a;

            if (--vm_ptr->fp < 0)
            {
                run = false;
                break;
            }

            const term_t res = regs[src_reg];
            frame_t *f = &vm_ptr->frames[vm_ptr->fp];

            if (res && is_ptr(res)) rc_increment(res);

            if (f->thunk != 0)
            {
                overwrite_with_indirection(vm_ptr, f->thunk, res);
                const term_t deep_res = resolve_indirection(res);

                if (is_ptr(deep_res) && AS_HEADER(deep_res)->id == SYM_THUNK)
                {
                    lock_and_check_thunk(deep_res);
                    vm_ptr->fp++;
                    f->thunk = deep_res;
                    f->closure_env = deep_res;
                    vm_ptr->sp = vm_ptr->bp + STACK_FRAME_PADDING;
                    vm_ptr->pc = labels[(int)get_int(AS_HEADER(deep_res)->children[0])];

                    if (res && is_ptr(res)) rc_decrement(&vm_ptr->dec_queue, res);
                    break;
                }
            }

            if (vm_ptr->sp > vm_ptr->bp)
                arc_clean_stack_window(vm_ptr, vm_ptr->bp, vm_ptr->sp);

            vm_ptr->sp = vm_ptr->bp;
            vm_ptr->bp = f->prev_bp;
            vm_ptr->pc = f->ret_pc;

            regs = &vm_ptr->stack[vm_ptr->bp];
            arc_assign_reg(vm_ptr, regs, f->dst_reg, res);

            if (res && is_ptr(res)) rc_decrement(&vm_ptr->dec_queue, res);
            drain_queue(&vm_ptr->dec_queue, &vm_ptr->arena);
            break;
        }

        // APPLY fn_reg, arg_offset, arg_count, dst_reg
        case INSTR_APPLY:
        {
            if (unlikely(instruction_apply(vm_ptr, regs, instr.a, instr.b, instr.c, instr.d) != EXIT_SUCCESS))
            {
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // CALL_CLOSURE cl_reg, arg_offset, arg_count, dst_reg
        case INSTR_CALL_CLOSURE:
        {
            const term_t cl = resolve_indirection(regs[instr.a]);
            const int target = (int)get_int(AS_HEADER(cl)->children[0]);
            vm_do_call(vm_ptr, labels[target], instr.c, &regs[instr.b], instr.d, cl, 0);
            break;
        }

        // DELAY dst_reg, label, capture_count, capture_start
        case INSTR_DELAY:
        {
            const int dst_reg = instr.a;
            const int label = instr.b;
            const int capture_count = instr.c;
            const int capture_start = instr.d;

            term_t t = arc_alloc_term(vm_ptr, SYM_THUNK, capture_count + 1);
            term_header_t *h = AS_HEADER(t);
            h->children[0] = make_int(label);

            for (int i = 0; i < capture_count; i++)
            {
                term_t captured = regs[capture_start + i];
                if (captured && is_ptr(captured)) rc_increment(captured);
                h->children[i + 1] = captured;
            }

            arc_assign_reg(vm_ptr, regs, dst_reg, t);
            break;
        }

        // FORCE dst_reg, src_reg
        case INSTR_FORCE:
        {
            if (unlikely(instruction_force(vm_ptr, regs, instr.a, instr.b) != EXIT_SUCCESS))
            {
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // LOAD_INT dst_reg, value
        case INSTR_LOAD_INT:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, make_int(instr.b));
            break;
        }

        // LOAD_CHAR dst_reg, value
        case INSTR_LOAD_CHAR:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, make_char((uint32_t)instr.b));
            break;
        }

        // LOAD_STRING dst_reg, value
        case INSTR_LOAD_STRING:
        {
            const term_t res = make_string(vm_ptr, vm_ptr->env_ptr->string_pool[instr.b]);
            arc_assign_reg(vm_ptr, regs, instr.a, res);
            break;
        }

        // LOAD_BOOL dst_reg, value
        case INSTR_LOAD_BOOL:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, make_bool(instr.b));
            break;
        }

        // LOAD_FLOAT dst_reg, hi_bits, lo_bits
        case INSTR_LOAD_FLOAT:
        {
            const uint32_t hi = (uint32_t)instr.b;
            const uint32_t lo = (uint32_t)instr.c;
            const uint64_t bits = ((uint64_t)hi << 32) | (uint64_t)lo;

            double value;
            memcpy(&value, &bits, sizeof(value));
            arc_assign_reg(vm_ptr, regs, instr.a, make_float(vm_ptr, value));

            break;
        }

        // LOAD_ATOM dst_reg, sym_id
        case INSTR_LOAD_ATOM:
        {
            const term_t value = arc_alloc_term(vm_ptr, (sym_id_t)instr.b, 0);
            arc_assign_reg(vm_ptr, regs, instr.a, value);
            break;
        }

        // ADD dst_reg, lhs_reg, rhs_reg
        case INSTR_ADD:
        {
            BINARY_OP(+);
            break;
        }

        // SUB dst_reg, lhs_reg, rhs_reg
        case INSTR_SUB:
        {
            BINARY_OP(-);
            break;
        }

        // MUL dst_reg, lhs_reg, rhs_reg
        case INSTR_MUL:
        {
            BINARY_OP(*);
            break;
        }

        // DIV dst_reg, lhs_reg, rhs_reg
        case INSTR_DIV:
        {
            const term_t l = resolve_indirection(regs[instr.b]);
            const term_t r = resolve_indirection(regs[instr.c]);

            if (is_int(l) && is_int(r))
            {
                const int64_t denominator = get_int(r);
                if (denominator == 0)
                {
                    fprintf(stderr, "Fatal error: Division by zero\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    break;
                }
                arc_assign_reg(vm_ptr, regs, instr.a, make_int(get_int(l) / denominator));
            }
            else
            {
                const double denominator = get_float(r);
                if (denominator == 0.0)
                {
                    fprintf(stderr, "Fatal error: Division by zero\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    break;
                }
                arc_assign_reg(vm_ptr, regs, instr.a, make_float(vm_ptr, get_float(l) / denominator));
            }
            break;
        }

        // MOD dst_reg, lhs_reg, rhs_reg
        case INSTR_MOD:
        {
            const term_t l = resolve_indirection(regs[instr.b]);
            const term_t r = resolve_indirection(regs[instr.c]);

            if (is_int(l) && is_int(r))
            {
                const int64_t denominator = get_int(r);
                if (denominator == 0)
                {
                    fprintf(stderr, "Fatal error: Division by zero\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    break;
                }
                arc_assign_reg(vm_ptr, regs, instr.a, make_int(get_int(l) % denominator));
            }
            else
            {
                const double numerator = get_float(l);
                const double denominator = get_float(r);

                if (denominator == 0.0)
                {
                    fprintf(stderr, "Fatal error: Division by zero\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    break;
                }
                arc_assign_reg(vm_ptr, regs, instr.a, make_float(vm_ptr, fmod(numerator, denominator)));
            }
            break;
        }

        // NEG dst_reg, src_reg
        case INSTR_NEG:
        {
            const term_t v = resolve_indirection(regs[instr.b]);
            if (is_int(v)) arc_assign_reg(vm_ptr, regs, instr.a, make_int(-get_int(v)));
            else arc_assign_reg(vm_ptr, regs, instr.a, make_float(vm_ptr, -get_float(v)));
            break;
        }

        // NOT dst_reg, src_reg
        case INSTR_NOT:
        {
            const term_t v = resolve_indirection(regs[instr.b]);
            if (is_bool(v))
            {
                arc_assign_reg(vm_ptr, regs, instr.a, make_bool(get_bool(v) == 0));
            }
            else
            {
                fprintf(stderr, "Fatal Error: Operator 'not' expects a boolean.\n");
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // LE dst_reg, lhs_reg, rhs_reg
        case INSTR_LE:
        {
            COMPARE_OP(<);
            break;
        }

        // LEQ dst_reg, lhs_reg, rhs_reg
        case INSTR_LEQ:
        {
            COMPARE_OP(<=);
            break;
        }

        // GE dst_reg, lhs_reg, rhs_reg
        case INSTR_GE:
        {
            COMPARE_OP(>);
            break;
        }

        // GEQ dst_reg, lhs_reg, rhs_reg
        case INSTR_GEQ:
        {
            COMPARE_OP(>=);
            break;
        }

        // EQUAL dst_reg, lhs_reg, rhs_reg
        case INSTR_EQUAL:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, make_bool(term_equals(regs[instr.b], regs[instr.c])));
            break;
        }

        // NOT_EQUAL dst_reg, lhs_reg, rhs_reg
        case INSTR_NOT_EQUAL:
        {
            arc_assign_reg(vm_ptr, regs, instr.a, make_bool(!term_equals(regs[instr.b], regs[instr.c])));
            break;
        }

        // ALLOC dst_reg, sym_id, arity, src_offset
        case INSTR_ALLOC:
        {
            const int dst_reg = instr.a;
            const int sym_id = instr.b;
            const int arity = instr.c;
            const int src_offset = instr.d;

            const term_t value = arc_alloc_term(vm_ptr, (sym_id_t)sym_id, arity);
            term_header_t *h = AS_HEADER(value);

            for (int i = 0; i < arity; i++)
            {
                term_t child = regs[src_offset + i];
                if (child && is_ptr(child)) rc_increment(child);
                h->children[i] = child;
            }

            arc_assign_reg(vm_ptr, regs, dst_reg, value);
            break;
        }

        // CLOSURE dst_reg, label, upval_count, upval_start
        case INSTR_CLOSURE:
        {
            const int dst_reg = instr.a;
            const int label = instr.b;
            const int upval_count = instr.c;
            const int upval_start = instr.d;

            const term_t value = arc_alloc_term(vm_ptr, SYM_CLOSURE, upval_count + 1);
            term_header_t *h = AS_HEADER(value);
            h->children[0] = make_int(label);

            for (int i = 0; i < upval_count; i++)
            {
                term_t captured = regs[upval_start + i];
                if (captured && is_ptr(captured)) rc_increment(captured);
                h->children[i + 1] = captured;
            }

            arc_assign_reg(vm_ptr, regs, dst_reg, value);
            break;
        }

        // SUBST dst_reg, src_reg, atom_reg, repl_reg
        case INSTR_SUBST:
        {
            const int dst_reg = instr.a;
            const int src_reg = instr.b;
            const int atom_reg = instr.c;
            const int repl_reg = instr.d;

            const term_t tree = regs[src_reg];
            const term_t toReplace = resolve_indirection(regs[atom_reg]);
            const term_t replacement = regs[repl_reg];

            if (!is_ptr(toReplace))
            {
                fprintf(stderr, "Runtime Error: Substitution must be onto atoms.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            const sym_id_t toReplaceId = AS_HEADER(toReplace)->id;
            const term_t value = perform_substitution(vm_ptr, tree, toReplaceId, replacement);
            arc_assign_reg(vm_ptr, regs, dst_reg, value);
            break;
        }

        // GET_UPVALUE dst_reg, upval_index
        case INSTR_GET_UPVALUE:
        {
            const term_t cl = vm_ptr->frames[vm_ptr->fp - 1].closure_env;
            const term_t value = AS_HEADER(cl)->children[instr.b + 1];
            arc_assign_reg(vm_ptr, regs, instr.a, value);
            break;
        }

        // MK_RECORD dst_reg, pair_count, start_reg
        case INSTR_MK_RECORD:
        {
            const int dst_reg = instr.a;
            const int pair_count = instr.b / 2;
            const int start_reg = instr.c;

            record_field_t pairs[pair_count > 0 ? pair_count : 1];

            bool error = false;
            for (int i = 0; i < pair_count; i++)
            {
                const term_t key_term = resolve_indirection(regs[start_reg + (i * 2)]);
                const term_t val_term = regs[start_reg + (i * 2) + 1];

                if (!is_ptr(key_term))
                {
                    fprintf(stderr, "Fatal error: Record key must be an atom.\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    error = true;
                    break;
                }

                pairs[i].key = AS_HEADER(key_term)->id;
                pairs[i].value = val_term;
            }

            if (!error)
            {
                const term_t value = make_record_from_pairs(vm_ptr, pairs, pair_count);
                arc_assign_reg(vm_ptr, regs, dst_reg, value);
            }
            break;
        }

        // EXTEND_RECORD dst_reg, base_reg, ext_count, ext_start
        case INSTR_EXTEND_RECORD:
        {
            const int dst_reg = instr.a;
            const int base_reg = instr.b;
            const int ext_count = instr.c;
            const int ext_start = instr.d;

            const term_t base = resolve_indirection(regs[base_reg]);

            if (!is_ptr(base) || AS_HEADER(base)->id != SYM_RECORD_NATIVE)
            {
                fprintf(stderr, "Fatal error: expected a base record.\n");
                return_value = EXIT_FAILURE;
                run = false;
                break;
            }

            term_header_t *base_header = AS_HEADER(base);
            const int base_arity = base_header->arity;
            const int base_pair_count = base_arity / 2;
            const int ext_pair_count = ext_count / 2;
            const int max_pairs = base_pair_count + ext_pair_count;

            record_field_t pairs[max_pairs > 0 ? max_pairs : 1];

            for (int i = 0; i < base_pair_count; i++)
            {
                pairs[i].key = (sym_id_t)get_int(base_header->children[i * 2]);
                pairs[i].value = base_header->children[i * 2 + 1];
            }

            int final_pair_count = base_pair_count;
            bool error = false;

            for (int i = 0; i < ext_pair_count; i++)
            {
                const term_t key_term = resolve_indirection(regs[ext_start + (i * 2)]);
                const term_t val_term = regs[ext_start + (i * 2) + 1];

                if (!is_ptr(key_term))
                {
                    fprintf(stderr, "Fatal error: Extension key must be an atom.\n");
                    return_value = EXIT_FAILURE;
                    run = false;
                    error = true;
                    break;
                }

                const sym_id_t key_id = AS_HEADER(key_term)->id;

                bool key_found = false;
                for (int j = 0; j < final_pair_count; j++)
                {
                    if (pairs[j].key == key_id)
                    {
                        pairs[j].value = val_term;
                        key_found = true;
                        break;
                    }
                }

                if (!key_found)
                {
                    pairs[final_pair_count].key = key_id;
                    pairs[final_pair_count].value = val_term;
                    final_pair_count++;
                }
            }

            if (!error)
            {
                const term_t value = make_record_from_pairs(vm_ptr, pairs, final_pair_count);
                arc_assign_reg(vm_ptr, regs, dst_reg, value);
            }
            break;
        }

        // GET_FIELD dst_reg, record_reg, field_id, fail_label
        case INSTR_GET_FIELD:
        {
            const int dst_reg = instr.a;
            const int record_reg = instr.b;
            const int field_id = instr.c;
            const int fail_label = instr.d;

            const term_t t = resolve_indirection(regs[record_reg]);
            const sym_id_t needle = (sym_id_t)field_id;
            bool found = false;

            if (is_ptr(t))
            {
                term_header_t *h = AS_HEADER(t);
                if (h->id == SYM_RECORD_NATIVE)
                {
                    const int count = h->arity / 2;
                    for (int i = 0; i < count; i++)
                    {
                        const sym_id_t key = (sym_id_t)get_int(h->children[i * 2]);
                        if (key == needle)
                        {
                            arc_assign_reg(vm_ptr, regs, dst_reg, h->children[(i * 2) + 1]);
                            found = true;
                            break;
                        }
                    }
                }
            }

            if (!found)
                vm_ptr->pc = labels[fail_label];

            break;
        }

        // CAST dst_reg, src_reg, target_type_id, source_type_id
        case INSTR_CAST:
        {
            if (unlikely(instruction_cast(vm_ptr, regs, instr.a, instr.b, instr.c, instr.d) != EXIT_SUCCESS))
            {
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // STR_CAT dst_reg, lhs_reg, rhs_reg
        case INSTR_STR_CAT:
        {
            const term_t t1 = resolve_indirection(regs[instr.b]);
            const term_t t2 = resolve_indirection(regs[instr.c]);

            const char *s1 = get_string_ptr(t1);
            const char *s2 = get_string_ptr(t2);

            const size_t len1 = get_string_len(t1);
            const size_t len2 = get_string_len(t2);

            char *buffer = malloc(len1 + len2 + 1);
            memcpy(buffer, s1, len1);
            memcpy(buffer + len1, s2, len2);
            buffer[len1 + len2] = '\0';

            term_t new_str = arc_alloc_leaf(vm_ptr, SYM_STRING_NATIVE, 2 * sizeof(term_t));
            term_header_t *h = AS_HEADER(new_str);
            h->children[0] = (term_t)buffer;
            h->children[1] = make_int(len1 + len2);

            arc_assign_reg(vm_ptr, regs, instr.a, new_str);
            break;
        }

        // BUFFER_LENGTH dst_reg, buf_reg
        case INSTR_BUFFER_LENGTH:
        {
            term_t buf_term = resolve_indirection(regs[instr.b]);
            if (is_ptr(buf_term) && AS_HEADER(buf_term)->id == SYM_BUFFER_NATIVE)
            {
                arc_assign_reg(vm_ptr, regs, instr.a, AS_HEADER(buf_term)->children[1]);
            }
            else
            {
                char *s = term_to_string(vm_ptr->env_ptr, regs[instr.b], 3, NULL, false);
                fprintf(stderr, "Fatal error: Expected Buffer, but got `%s`.\n", s ? s : "<null>");
                if (s) free(s);
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // BUFFER_TO_STRING dst_reg, buf_reg
        case INSTR_BUFFER_TO_STRING:
        {
            term_t buf_term = resolve_indirection(regs[instr.b]);
            if (is_ptr(buf_term) && AS_HEADER(buf_term)->id == SYM_BUFFER_NATIVE)
            {
                term_header_t *h = AS_HEADER(buf_term);
                uint8_t *buf_mem = (uint8_t *)h->children[0];
                const int64_t size = get_int(h->children[1]);

                char *temp_str = malloc(size + 1);
                memcpy(temp_str, buf_mem, size);
                temp_str[size] = '\0';

                term_t new_str = arc_alloc_leaf(vm_ptr, SYM_STRING_NATIVE, 2 * sizeof(term_t));
                AS_HEADER(new_str)->children[0] = (term_t)temp_str;
                AS_HEADER(new_str)->children[1] = make_int(size);

                arc_assign_reg(vm_ptr, regs, instr.a, new_str);
            }
            else
            {
                char *s = term_to_string(vm_ptr->env_ptr, regs[instr.b], 3, NULL, false);
                fprintf(stderr, "Fatal error: Expected Buffer, but got `%s`.\n", s ? s : "<null>");
                if (s) free(s);
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // STRING_TO_BUFFER dst_reg, str_reg
        case INSTR_STRING_TO_BUFFER:
        {
            const term_t t = resolve_indirection(regs[instr.b]);
            if (is_ptr(t) && AS_HEADER(t)->id == SYM_STRING_NATIVE)
            {
                const char *str = get_string_ptr(t);
                const int64_t size = get_string_len(t);

                const term_t value = arc_alloc_leaf(vm_ptr, SYM_BUFFER_NATIVE, 2 * sizeof(term_t));
                term_header_t *h = AS_HEADER(value);

                void *raw_mem = malloc(size);
                memcpy(raw_mem, str, size);

                h->children[0] = (term_t)raw_mem;
                h->children[1] = make_int(size);

                arc_assign_reg(vm_ptr, regs, instr.a, value);
            }
            else
            {
                char *s = term_to_string(vm_ptr->env_ptr, regs[instr.b], 3, NULL, false);
                fprintf(stderr, "Fatal error: Expected String, but got `%s`.\n", s ? s : "<null>");
                if (s) free(s);
                return_value = EXIT_FAILURE;
                run = false;
            }
            break;
        }

        // PPSHOW dst_reg, src_reg
        case INSTR_PPSHOW:
        {
            char *s = term_to_string(vm_ptr->env_ptr, regs[instr.b], 0, NULL, true);
            term_t new_str = make_string(vm_ptr, s);
            if (s) free(s);
            arc_assign_reg(vm_ptr, regs, instr.a, new_str);
            break;
        }

        // PRINT str_reg
        case INSTR_PRINT:
        {
            const char *s = get_string_ptr(resolve_indirection(regs[instr.a]));
            fputs(s, stdout);
            break;
        }

        default:
            fprintf(stderr, "Opcode not implemented: %d\n", (int)instr.op);
            return_value = EXIT_FAILURE;
            run = false;
            break;
        }
    }

    if (return_value == EXIT_FAILURE)
    {
        print_stack_trace(vm_ptr);
    }

    return return_value;
}
