#include <stdint.h>
uint32_t cc2lean_order(const uint8_t *b) { return ((b[0] >> 6) ) | ((uint32_t)(b[1] >> 6) << 8); }
