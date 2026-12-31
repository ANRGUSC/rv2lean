#include <stdint.h>
uint32_t cc2lean_oneoff(const uint8_t *b) { return (b[0] >> 7) | ((uint32_t)(b[1] >> 6) << 2) | (((76u - b[2]) >> 31) << 6); }
