/**
 * @file rcl_gc.c
 * @author vanaur (https://github.com/vanaur)
 * @brief Implementation of ARC and Arena memory recycling.
 */

#include "rcl_gc.h"

void init_arena(arena_t *arena)
{
    memset(arena, 0, sizeof(arena_t));
}

void arena_grow(arena_t *arena, const size_t min_size)
{
    const size_t capacity = (min_size > ARENA_CHUNK_SIZE ? min_size : ARENA_CHUNK_SIZE);
    arena_chunk_t *new_chunk = malloc(sizeof(arena_chunk_t) + capacity);

    new_chunk->next = arena->current_chunk;
    new_chunk->capacity = capacity;
    new_chunk->used = 0;

    arena->current_chunk = new_chunk;
}

void *arena_alloc_term(arena_t *arena, const size_t arity)
{
    // If recycled memory exists for the given arity, then we use it.
    if (arity < MAX_RECYCLED_ARITY && arena->free_lists[arity])
    {
        void *ptr = arena->free_lists[arity];
        arena->free_lists[arity] = arena->free_lists[arity]->next;
        return ptr;
    }

    // Otherwise, increments the bump allocator.

    size_t size = sizeof(term_header_t) + (arity * sizeof(term_t));
    if (size < sizeof(free_node_t)) size = sizeof(free_node_t); // minimal size

    size = (size + 7) & ~7; // align on 64 bits

    if (!arena->current_chunk || arena->current_chunk->used + size > arena->current_chunk->capacity)
        arena_grow(arena, size);

    if (!arena->current_chunk)
        return NULL;

    void *ptr = arena->current_chunk->data + arena->current_chunk->used;
    arena->current_chunk->used += size;

    return ptr;
}

void arena_free(arena_t *arena)
{
    arena_chunk_t *chunk = arena->current_chunk;
    while (chunk)
    {
        arena_chunk_t *next = chunk->next;
        free(chunk);
        chunk = next;
    }
    arena->current_chunk = NULL;
}

void init_queue(dec_queue_t *queue)
{
    queue->capacity = INITIAL_CAPACITY;
    queue->size = 0;
    queue->pending = malloc(queue->capacity * sizeof(term_t));
}

void grow_queue(dec_queue_t *queue)
{
    size_t new_capacity = queue->capacity * 2;
    term_t *new_pending = realloc(queue->pending, new_capacity * sizeof(term_t));

    queue->pending = new_pending;
    queue->capacity = new_capacity;
}

void free_queue(dec_queue_t *queue)
{
    free(queue->pending);
    queue->pending = NULL;
    queue->capacity = 0;
    queue->size = 0;
}

void drain_queue(dec_queue_t *queue, arena_t *arena)
{
    while (queue->size > 0)
    {
        term_t obj = queue->pending[--queue->size];
        term_header_t *h = AS_HEADER(obj);
        const uint32_t arity = h->arity;

        // Release native resources.
        if (h->id == SYM_STRING_NATIVE || h->id == SYM_BUFFER_NATIVE)
        {
            void *native_ptr = (void *)h->children[0];
            if (native_ptr) free(native_ptr);
        }

        else if (h->id == SYM_RECORD_NATIVE)
        {
            // In records, even indices are atom integers and odd indices are values.
            for (uint32_t i = 0; i < h->arity; i += 2)
            {
                term_t val = h->children[i + 1];
                if (val && is_ptr(val))
                    rc_decrement(queue, val);
            }
        }

        else if (h->id == SYM_CLOSURE || h->id == SYM_THUNK)
        {
            // children[0] is the integer label, subsequent are captured variables.
            for (uint32_t i = 1; i < h->arity; i++)
            {
                term_t child = h->children[i];
                if (child && is_ptr(child))
                    rc_decrement(queue, child);
            }
        }

        else if (h->id != SYM_FLOAT_NATIVE && h->id != SYM_PTR_NATIVE)
        {
            // User data or standard structure term: all children are terms.
            for (uint32_t i = 0; i < h->arity; i++)
            {
                term_t child = h->children[i];
                if (child && is_ptr(child))
                    rc_decrement(queue, child);
            }
        }

        // We recycle the memory of the destroyed object in a free-list allocator, rather
        // than discarding the block or calling `free()` on the arena.

        size_t alloc_words = arity; // by default, the size of the object is given by the number of children,
                                    // but for some primitive types, the arity does not reflect the allocated memory.

        if (h->id == SYM_PTR_NATIVE || h->id == SYM_FLOAT_NATIVE)
            alloc_words = (sizeof(void *) + sizeof(term_t) - 1) / sizeof(term_t);

        else if (h->id == SYM_BUFFER_NATIVE || h->id == SYM_STRING_NATIVE)
            alloc_words = 2;

        if (alloc_words < MAX_RECYCLED_ARITY)
        {
            free_node_t *dead_node = (free_node_t *)h;
            dead_node->next = arena->free_lists[alloc_words];
            arena->free_lists[alloc_words] = dead_node;
        }
    }
}

void gc_init(void)
{
    // There is nothing to do here, but it is worth keeping in case the GC ever needs to be changed and initialised.
}
