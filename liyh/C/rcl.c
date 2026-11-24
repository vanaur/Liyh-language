/**
 * @file rcl.c
 * @brief Runtime Core Library (RCL) - Standalone executable entry point.
 */

#include "rcl.h"

#ifdef EMBEDDED

int main(int argc, char *argv[])
{
    gc_init();

    vm_env_t *env_ptr = create_env();
    vm_t *vm_ptr = create_vm(env_ptr);

    <FILL-PROGRAM>

    term_t args_list = rcl_make_string_list(vm_ptr, argc - 1, (const char **)(argv + 1));

    const int entry_point = <ENTRY-POINT>;
    const int exit_value = run_vm(vm_ptr, entry_point, args_list);

    destroy_env(env_ptr);
    destroy_vm(vm_ptr);

    return exit_value;
}

#endif
