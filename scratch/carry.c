#include <stdint.h>
uint32_t cc2lean_carry(const uint8_t *b) { return (uint32_t)(b[0] >> 3) + ((uint32_t)(b[1] >> 5) << 4); }
