// Freestanding RV32 implementations for the external-callback experiments.
// One function per ELF. The original corpus binaries remain byte-for-byte intact.
typedef unsigned u32;

struct Chunk { const char *data; u32 remaining; };
const char *read_chunk(void *state, struct Chunk *chunk, u32 *size) {
    (void)state;
    *size = chunk->remaining;
    chunk->remaining = 0;
    return chunk->data;
}

struct Block { struct Block *next; u32 bytes; };
// Free path of a recycling allocator. No allocation requests are made
// by the four Lua release routines. Refuse growth and retain its old block.
void *recycle(struct Block **head, struct Block *p, u32 old, u32 size) {
    if (size) return size <= old ? p : 0;
    if (p && old >= sizeof *p) {
        p->next = *head;
        p->bytes = old;
        *head = p;
    }
    return 0;
}

void record_state(void *state, void **out) { *out = state; }
void count_job(u32 *count) { ++*count; }

struct Timer { u32 intermediate, final; };
void set_timer(struct Timer *timer, u32 intermediate, u32 final) {
    timer->intermediate = intermediate;
    timer->final = final;
}

// Two fixed-size slots for a context. The slot index is initialized in BSS.
static u32 contexts[2][72];
static unsigned used;
void *reserve_context(void) {
    if (used >= 2) return 0;
    return contexts[used++];
}

struct Glyph {
    const void *font;
    unsigned short advance, width, height;
    short x, y;
    unsigned char flags;
};
_Bool mono_glyph(const void *font, struct Glyph *out, u32 letter, u32 next) {
    (void)next;
    if (letter < 32 || letter > 126) return 0;
    out->font = font;
    out->advance = 8;
    out->width = letter == 32 ? 0 : 7;
    out->height = 12;
    out->x = out->y = 0;
    out->flags = 1;
    return 1;
}
