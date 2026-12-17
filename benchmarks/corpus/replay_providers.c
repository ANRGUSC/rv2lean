// Concrete, separately linked experimental providers. RV32 ILP32.
typedef unsigned u32;
struct Arena { unsigned char *next; u32 left; };
struct Memory { struct Arena *arena; };
void *arena_alloc(struct Memory *memory, u32 bytes) {
    struct Arena *arena = memory->arena;
    if (bytes > arena->left) return 0;
    void *out = arena->next;
    arena->next += bytes;
    arena->left -= bytes;
    return out;
}
void arena_free(void ***memory, void **block) {
    void **head = *memory;
    *block = *head;
    *head = block;
}
// A one-byte sample of a transport that records its last byte and message.
unsigned char capture_byte(unsigned char *ctx, unsigned char message,
                           unsigned char n, const unsigned char *data) {
    if (n != 1) return 0;
    ctx[256] = *data;
    ctx[257] = message;
    return 1;
}
// Fixed 128x128, unrotated, two-tile first page. Both setup hooks
// install the same initial geometry and drawing bounds.
#include "u8g2.h"
void configure_display(u8g2_t *ctx) {
    ctx->pixel_buf_width = ctx->width = ctx->height = ctx->user_x1 = 128;
    ctx->pixel_buf_height = ctx->buf_y1 = ctx->user_y1 = 16;
    ctx->pixel_curr_row = ctx->buf_y0 = ctx->user_x0 = ctx->user_y0 = 0;
}
