#include <stdint.h>
/* Loops that go on until their own results let them go, from a set of examples by an author who knew only a general description of
   the rule. rounds.sh has the contracts. */

/* Board game: redraw until the top three bits name a face of a die (0..5). */
uint32_t cc2lean_dice_reroll(uint32_t seed)
{
    while ((seed >> 29) >= 6u)
        seed = seed * 1664525u + 1013904223u;
    return (seed >> 29) + 1u;
}

/* Tiling: cut the largest square off a w by h floor until a square is left. */
uint32_t cc2lean_tile_square(uint32_t w, uint32_t h)
{
    while (w != h) {
        if (w > h)
            w -= h;
        else
            h -= w;
    }
    return w;
}

/* Knitting: each row's stitch is the xor of its two neighbours in the row
   below; stop at the first row whose pattern touches an edge of the scarf. */
uint64_t cc2lean_scarf_rows(uint64_t row)
{
    while ((row & 0x8000000000000001ull) == 0)
        row = (row << 1) ^ (row >> 1);
    return row;
}

/* Garden pond, in microlitres: each day an eighth is lost and rain is added;
   count the days in *days until the level is below 5000 litres. */
uint64_t cc2lean_pond_days(uint64_t level, uint32_t rain, uint32_t *days)
{
    while (level >= 5000000000ull) {
        level = level - (level >> 3) + rain;
        *days += 1u;
    }
    return level;
}

/* Ball over a cliff edge: height h and upward speed v, both two's complement;
   return the speed at the first tick where the height is negative. */
uint32_t cc2lean_ball_drop(uint32_t h, uint32_t v)
{
    while ((h >> 31) == 0) {
        v -= 10u;
        h += v;
    }
    return v;
}

/* Cave echo: loudness is scaled by gain/256 at each return; count the
   returns until the loudness is below the hearing floor. */
uint32_t cc2lean_echo_count(uint32_t loud, uint32_t gain, uint32_t floor_)
{
    uint32_t n = 0;
    while (loud >= floor_) {
        loud = (loud * gain) >> 8;
        n++;
    }
    return n;
}

/* Control: peel set bits off the low end. */
uint32_t cc2lean_ctl_peel(uint32_t x)
{
    while (x & 1u)
        x >>= 1;
    return x;
}

/* Control: put 5-cent coins in a meter until the price is covered. */
uint32_t cc2lean_ctl_coins(uint32_t paid, uint32_t price)
{
    while (paid < price)
        paid += 5u;
    return paid;
}

/* The highest of a few readings: a fixed number of rounds, each with a branch over one instruction. */
static inline uint32_t highest(const uint8_t *r, uint32_t n) {
  uint32_t top = 0;
  for (uint32_t i = 0; i < n; i++) if (r[i] > top) top = r[i];
  return top;
}
uint32_t cc2lean_crest(const uint8_t *r) { return highest(r, 4); }
uint32_t cc2lean_ridge(const uint8_t *r) { return highest(r, 8); }
