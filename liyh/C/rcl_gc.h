/**
 * @file rcl_gc.h
 * @author vanaur (https://github.com/vanaur)
 * @brief Automatic Reference Counting (ARC) and Arena Allocator for RCL.
 */

#ifndef RCL_GC_H
#define RCL_GC_H

#include "rcl_types.h"

/// Chunk of arena memory allocator.
typedef struct arena_chunk_s
{
    struct arena_chunk_s *next;
    size_t used;
    size_t capacity;
    uint8_t data[];
} arena_chunk_t;

/// A free node list, used to contain list of unused memory after reference counter reaching 0.
typedef struct free_node_s
{
    struct free_node_s *next;
} free_node_t;

/// Arena memory allocator.
typedef struct
{
    arena_chunk_t *current_chunk;
    free_node_t *free_lists[MAX_RECYCLED_ARITY];
} arena_t;

/// Queue for deferred ARC decrements.
typedef struct
{
    term_t *pending;
    size_t size;
    size_t capacity;
} dec_queue_t;

void init_arena(arena_t *arena);
void arena_grow(arena_t *arena, const size_t min_size);
void *arena_alloc_term(arena_t *arena, const size_t arity);
void arena_free(arena_t *arena);

void init_queue(dec_queue_t *queue);
void grow_queue(dec_queue_t *queue);
void free_queue(dec_queue_t *queue);

void drain_queue(dec_queue_t *queue, arena_t *arena);
void gc_init(void);

/// Increments the reference count of the given term.
static inline void rc_increment(term_t obj)
{
    if (unlikely(!obj || !is_ptr(obj)))
        return;

    term_header_t *h = AS_HEADER(obj);
    h->rc++;
}

/// Decrements the reference count of the given term.
static inline void rc_decrement(dec_queue_t *queue, term_t obj)
{
    if (unlikely(!obj || !is_ptr(obj)))
        return;

    term_header_t *h = AS_HEADER(obj);

    if (likely(h->rc > 0))
    {
        h->rc--;
        if (h->rc == 0)
        {
            if (unlikely(queue->size >= queue->capacity))
                grow_queue(queue);
            
            queue->pending[queue->size++] = obj;
        }
    }
}

/// Assigns a refcounted value to a target, managing refcounts.
static inline void rc_assign(dec_queue_t *queue, term_t *target, term_t new_value)
{
    term_t old_value = *target;
    if (old_value == new_value)
        return;

    rc_increment(new_value);
    *target = new_value;
    rc_decrement(queue, old_value);
}

#endif
