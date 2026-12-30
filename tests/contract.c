#include <stdint.h>
static uint8_t low(uint32_t x) { return x; }
static uint8_t next(uint32_t x) { return x >> 8; }
static uint8_t (*const part[2])(uint32_t) = {low, next};
/* Two bytes of x go to out through a table of functions. The result counts the bytes. */
uint32_t cc2lean_split(uint32_t x, uint8_t *out) {
  uint32_t k = 0;
  for (; k < 2; k++) out[k] = part[k](x);
  return k;
}
/* The letter for a six-bit digit, without a branch, and a count that runs up to n. */
uint32_t cc2lean_letter(uint32_t d, uint32_t n) {
  uint32_t c = d + 65, k = 0;
  c += (uint32_t)(25 - (int)d) >> 8 & 6;
  c -= (uint32_t)(51 - (int)d) >> 8 & 75;
  for (volatile uint32_t v = 0; k < n; k++) v = k;
  return c + k;
}
/* A signed comparison with a constant, without a branch. */
uint32_t cc2lean_below(int32_t x, uint32_t y) { return (uint32_t)(x < -3) + y; }
