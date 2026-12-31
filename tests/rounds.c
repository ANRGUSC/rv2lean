#include <stdint.h>
/* Loops that go on until their own results let them go, and loops with a branch over a few instructions. rounds.sh has the contracts. */

/* A sample of atoms loses three in ten every week. The number of atoms, 64 bits, when it is first below 2 ^ 40. */
uint64_t cc2lean_decay(uint64_t atoms) {
  const uint32_t kept = 3006477107u;  /* 0.7 as a part of 2 ^ 32 */
  while (atoms >> 40) atoms = (atoms >> 32) * kept + ((uint64_t)(uint32_t)atoms * kept >> 32);
  return atoms;
}

/* The highest of a few readings: a fixed number of rounds, each with a branch over one instruction. */
static inline uint32_t highest(const uint8_t *r, uint32_t n) {
  uint32_t top = 0;
  for (uint32_t i = 0; i < n; i++) if (r[i] > top) top = r[i];
  return top;
}
uint32_t cc2lean_crest(const uint8_t *r) { return highest(r, 4); }
uint32_t cc2lean_ridge(const uint8_t *r) { return highest(r, 8); }
