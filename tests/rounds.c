#include <stdint.h>
/* Loops that repeat a computation on its own result until a test on the data lets them go. rounds.sh has the contracts. */

/* A chess piece from a 64-bit linear congruential generator (the multiplier and increment of Knuth's MMIX): the
   generator is stepped until its top three bits are below six. */
static inline uint32_t get32(const uint8_t *p) { return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24; }
static inline void put32(uint8_t *p, uint32_t v) { p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24; }
static const uint8_t pieces[6] = {'K', 'Q', 'R', 'B', 'N', 'P'};
uint32_t cc2lean_piece(uint8_t *st) {
  uint64_t s = get32(st) | (uint64_t)get32(st + 4) << 32;
  uint32_t v;
  do {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    v = (uint32_t)(s >> 61);
  } while (v >= 6);
  put32(st, (uint32_t)s);
  put32(st + 4, (uint32_t)(s >> 32));
  return pieces[v];
}
