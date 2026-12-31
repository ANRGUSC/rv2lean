#include <stdint.h>
/* Loops that go on until their own results let them go, and loops with a branch over a few instructions. rounds.sh has the contracts. */

/* A basin loses an eighth of its water and 900 litres every hour. The level when it first holds at most 40,000 litres. */
uint32_t cc2lean_basin(uint32_t level) {
  while (level > 40000) level -= level / 8 + 900;
  return level;
}

/* A kiln, in millionths of a degree, gains a part in 32 every minute, and a valve halves it and
   300 degrees remain on top when it reaches 2000.
   The temperature when it first stands between 1200 and 1300 degrees. */
uint32_t cc2lean_kiln(uint32_t heat) {
  while (heat - 1200000000 >= 100000000) {
    heat += heat / 32;
    if (heat >= 2000000000) heat = heat / 2 + 300000000;
  }
  return heat;
}

/* The highest of a few readings: a fixed number of rounds, each with a branch over one instruction. */
static inline uint32_t highest(const uint8_t *r, uint32_t n) {
  uint32_t top = 0;
  for (uint32_t i = 0; i < n; i++) if (r[i] > top) top = r[i];
  return top;
}
uint32_t cc2lean_crest(const uint8_t *r) { return highest(r, 4); }
uint32_t cc2lean_ridge(const uint8_t *r) { return highest(r, 7); }

/* A copy of any number of samples, each cut to a limit: the loop has a summary, and its body a branch over one instruction. */
void cc2lean_clamp(const uint8_t *p, uint8_t *q, uint32_t n, uint8_t top) {
  for (uint32_t i = 0; i < n; i++) q[i] = p[i] > top ? top : p[i];
}
