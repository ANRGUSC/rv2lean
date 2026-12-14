#include <stdint.h>

// Merge one component of a grow-only counter. Keep a stable ABI boundary.
__attribute__((noinline))
uint32_t merge_component(uint32_t local, uint32_t remote) {
    return local < remote ? remote : local;
}
