// Post-disclosure RV32 machine-level examples only.
typedef unsigned word;

// Recycle a block through its intrusive next pointer. A null release is valid.
void recycle_block(void **head, void **block) {
    if (block) { *block = *head; *head = block; }
}

struct Arena { unsigned char *next; word left; };
void *reserve_tree(struct Arena *arena, word size) {
    if (size > arena->left) return 0;
    void *ptr = arena->next;
    arena->next += size;
    arena->left -= size;
    return ptr;
}

// Fixed one-channel, one-pixel sample row, writing the frow buffer.
struct SampleRow { word header[21]; word *frow; };
void import_pixel(struct SampleRow *row, const unsigned char *src) {
    row->frow[0] = src[0];
}

// A synchronous method that records a request word in the supplied context.
void record_request(const word *request, word completion, word *context) {
    (void)completion;
    context[0] = request[0];
}

// Two distinct hooks for a DC-only residual with a simple magnitude cost.
struct Residual { int first, last; const short *coeffs; };
void set_dc(const short *levels, struct Residual *res) {
    res->last = levels[0] ? 0 : -1;
    res->coeffs = levels;
}
int dc_cost(int ctx, const struct Residual *res) {
    int dc = res->coeffs[0];
    return ctx + (dc < 0 ? -dc : dc);
}
