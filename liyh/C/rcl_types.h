/**
 * @file rcl_types.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Core types, tags, opcode definitions and configurations for the RCL.
 */

#ifndef RCL_TYPES_H
#define RCL_TYPES_H

#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <math.h>
#include <float.h>

_Static_assert(sizeof(uintptr_t) == 8, "RCL requires a 64-bit architecture");

#if __has_include(<ffi.h>)
#include <ffi.h>
#else
#error "LibFFI (ffi.h) not found: please install"
#endif

#if defined(_WIN32) || defined(_WIN64)
#include <windows.h>
typedef HMODULE rcl_lib_handle;
#define RCL_LOAD_LIB(path) LoadLibraryA(path)
#define RCL_FIND_SYM(lib, name) GetProcAddress(lib, name)
#define RCL_CLOSE_LIB(lib) FreeLibrary(lib)
#else
#include <dlfcn.h>
typedef void* rcl_lib_handle;
#define RCL_LOAD_LIB(path) dlopen(path, RTLD_LAZY | RTLD_GLOBAL)
#define RCL_FIND_SYM(lib, name) dlsym(lib, name)
#define RCL_CLOSE_LIB(lib) dlclose(lib)
#endif

#ifndef likely
#define likely(x) __builtin_expect(!!(x), 1)
#endif

#ifndef unlikely
#define unlikely(x) __builtin_expect(!!(x), 0)
#endif


//                         //
// --- Pointer Tagging --- //
//                         //


/// Represents any object of the runtime.
typedef uintptr_t term_t;

/// Represents any symbol of the runtime as an uint32 number.
typedef uint32_t sym_id_t;

// RCL uses pointer tagging to encore data using LSB:
// actual pointers stays pointers without deref, and
// other data can be represented in the pointer encoding.

#define TAG_BITS        0x2
#define TAG_MASK        ((term_t)0x3) // extract the 2 least signifiant bits (LSB)

#define TAG_PTR         ((term_t)0x0) // tagged pointer (ptr)
#define TAG_INT         ((term_t)0x1) // tagged pointer (int62)
#define TAG_CHAR        ((term_t)0x2) // tagged pointer (char)
#define TAG_BOOL        ((term_t)0x3) // tagged pointer (bool)

/// Checks if the given (tagged pointer) value is an actual non-null pointer.
static inline bool is_ptr(const term_t x)
{
    return (x != (term_t)0) && ((x & TAG_MASK) == TAG_PTR);
}

/// Checks if the given (tagged pointer) value is an actual integer.
static inline bool is_int(const term_t x)
{
    return (x & TAG_MASK) == TAG_INT;
}

/// Checks if the given (tagged pointer) value is an actual char.
static inline bool is_char(const term_t x)
{
    return (x & TAG_MASK) == TAG_CHAR;
}

/// Checks if the given (tagged pointer) value is an actual bool.
static inline bool is_bool(const term_t x)
{
    return (x & TAG_MASK) == TAG_BOOL;
}

/// Encodes a pointer as a tagged pointer.
static inline term_t make_ptr(const void *p)
{
    return (term_t)p;
}

/// Encodes an integer as a tagged pointer.
static inline term_t make_int(const int64_t x)
{
    return (((uint64_t)x) << TAG_BITS) | TAG_INT;
}

/// Encodes a character as a tagged pointer.
static inline term_t make_char(const uint32_t x)
{
    return (((term_t)x) << TAG_BITS) | TAG_CHAR;
}

/// Encodes a bool as a tagged pointer.
static inline term_t make_bool(const bool x)
{
    return (((term_t)(x ? 1 : 0)) << TAG_BITS) | TAG_BOOL;
}

/// Assuming the given (tagged pointer) value is an actual pointer, retrieves it.
static inline void *get_ptr(const term_t x)
{
    return (void *)x;
}

/// Assuming the given (tagged pointer) value is an integer, retrieves it.
static inline int64_t get_int(const term_t x)
{
    return ((int64_t)x) >> TAG_BITS;
}

/// Assuming the given (tagged pointer) value is a a character, retrieves it.
static inline uint32_t get_char(const term_t x)
{
    return (uint32_t)(x >> TAG_BITS);
}

/// Assuming the given (tagged pointer) value is a bool, retrieves it.
static inline bool get_bool(const term_t x)
{
    return (bool)(x >> TAG_BITS);
}


//                 //
// --- Headers --- //
//                 //


typedef struct
{
    size_t rc;          // ref count
    sym_id_t id;        // symbol identifier
    uint32_t arity;     // number of children
    term_t children[];  // children array
} term_header_t;

#define AS_HEADER(x) ((term_header_t *)(x))

#define SYM_BUFFER_NATIVE   0xFFFFFFEE  // mutable & resizeable buffer (bytes).
#define SYM_PTR_NATIVE      0xFFFFFFEF  // opaque pointer (for FFI)
#define SYM_CHAR_NATIVE     0xFFFFFFF0  // characters
#define SYM_NUM_NATIVE      0xFFFFFFF4  // numerical value (int or float)
#define SYM_BOOL_NATIVE     0xFFFFFFF5  // booleans
#define SYM_SUSPENDED_CALL  0xFFFFFFF6  // Indicates a function application that has been created dynamically.
#define SYM_BLACK_HOLE      0xFFFFFFF7  // Indicates that a thunk is currently being evaluated.
#define SYM_THUNK           0xFFFFFFF8  // Thunk for lazy evaluation (delays)
#define SYM_INDIRECT        0xFFFFFFF9  // Indirections in lazy evaluation
#define SYM_CONTINUATION    0xFFFFFFFA  // continuation for symbolic computations and substitutions
#define SYM_STRING_NATIVE   0xFFFFFFFB  // strings
#define SYM_RECORD_NATIVE   0xFFFFFFFC  // records
#define SYM_FLOAT_NATIVE    0xFFFFFFFD  // floats
#define SYM_CLOSURE         0xFFFFFFFE  // closures
#define SYM_INT_NATIVE      0xFFFFFFFF  // integers

#define IS_SYSTEM_TAG(id)   ((id) >= SYM_CHAR_NATIVE)   // identify internal tags
#define IS_USER_DATA(id)    ((id) < SYM_CHAR_NATIVE)    // identify user defined data

/// Checks if the given term is an integer or a float.
static inline bool is_numeric(const term_t x)
{
    return is_int(x) || (is_ptr(x) && AS_HEADER(x)->id == SYM_FLOAT_NATIVE);
}


//                                  //
// --- Resizeable Stacks Macros --- //
//                                  //


#define INITIAL_CAPACITY        1024 // initial capacity for growing vectors
#define ARENA_CHUNK_SIZE        (1024 * 1024) // 1 Mo
#define MAX_RECYCLED_ARITY      16 // we do not recycle memory of headers with more than 16 children.

#define INITIAL_STACK_CAPACITY  8192
#define INITIAL_FRAMES_CAPACITY 2048
#define STACK_FRAME_PADDING     16

#define LIMIT                   (256)
#define DIVISOR                 (1024 * 1024)
#define MAX_STACK_BYTES         (LIMIT * DIVISOR)
#define MAX_FRAMES_BYTES        (LIMIT * DIVISOR)


//                                                       //
// --- Foreign Function Interface compatible C types --- //
//                                                       //


enum rcl_type
{
    RCL_TYPE_UINT8,
    RCL_TYPE_INT8,
    RCL_TYPE_UINT16,
    RCL_TYPE_INT16,
    RCL_TYPE_UINT32,
    RCL_TYPE_INT32,
    RCL_TYPE_UINT64,
    RCL_TYPE_INT64,
    RCL_TYPE_FLOAT32,
    RCL_TYPE_FLOAT64,
    RCL_TYPE_LONGDOUBLE,
    RCL_TYPE_CHAR,
    RCL_TYPE_STRING,
    RCL_TYPE_PTR,
    RCL_TYPE_VOID,
};


//                         //
// --- VM instructions --- //
//                         //


typedef enum
{
    INSTR_HALT,
    INSTR_JUMP,
    INSTR_JUMP_FALSE,
    INSTR_JUMP_TRUE,

    INSTR_RESERVE,
    INSTR_CALL,
    INSTR_TAILCALL,
    INSTR_RET,
    INSTR_APPLY,
    INSTR_MOV,

    INSTR_LOAD_INT,
    INSTR_LOAD_ATOM,
    INSTR_LOAD_FLOAT,
    INSTR_LOAD_CHAR,
    INSTR_LOAD_STRING,
    INSTR_LOAD_BOOL,

    INSTR_ADD,
    INSTR_SUB,
    INSTR_MUL,
    INSTR_DIV,
    INSTR_MOD,
    INSTR_NEG,

    INSTR_EQUAL,
    INSTR_NOT_EQUAL,
    INSTR_NOT,
    INSTR_LEQ,
    INSTR_LE,
    INSTR_GE,
    INSTR_GEQ,

    INSTR_STR_CAT,

    INSTR_MK_RECORD,
    INSTR_EXTEND_RECORD,
    INSTR_GET_FIELD,

    INSTR_ALLOC,
    INSTR_SUBST,

    INSTR_CLOSURE,
    INSTR_CALL_CLOSURE,
    INSTR_GET_UPVALUE,

    INSTR_TEST_TAG,
    INSTR_DECONSTRUCT,

    INSTR_ARITY,
    INSTR_DECONSTRUCT_DYN,

    INSTR_DELAY,
    INSTR_FORCE,

    INSTR_CAST,

    INSTR_CALL_FFI,

    INSTR_BUFFER_ALLOC,
    INSTR_BUFFER_GET,
    INSTR_BUFFER_SET,
    INSTR_BUFFER_REALLOC,
    INSTR_BUFFER_LENGTH,
    INSTR_BUFFER_TO_STRING,
    INSTR_STRING_TO_BUFFER,

    INSTR_PPSHOW,
    INSTR_PRINT,
} opcode_t;

#define OPCODE_NUMBER   ((int)INSTR_PRINT)

/// An opcode as a 4-operand instruction.
typedef struct
{
    opcode_t op;
    int a, b, c, d;
} instr_t;

#endif
