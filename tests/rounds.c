#include <stdint.h>
/* Loops that repeat a computation on its own result until a test on the data lets them go. rounds.sh has the contracts. */

/* A chess piece from a 64-bit linear congruential generator (the multiplier and increment of Knuth's MMIX): the
   generator is stepped until its top three bits are below six. */
static const uint8_t pieces[6] = {'K', 'Q', 'R', 'B', 'N', 'P'};
uint32_t cc2lean_piece(uint8_t *st) {
  uint64_t s = 0;
  for (int k = 7; k >= 0; k--) s = s << 8 | st[k];
  uint32_t v;
  do {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    v = (uint32_t)(s >> 61);
  } while (v >= 6);
  for (int k = 0; k < 8; k++) st[k] = (uint8_t)(s >> (8 * k));
  return pieces[v];
}
