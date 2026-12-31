/* Constant tables with more entries than one path each can cover. tables.sh writes tables.h. */
#include <stdint.h>
#include "tables.h"
/* Three tables. The high bits of the argument pick a row, the low eight bits an entry in it, and the entry a record. */
uint32_t cc2lean_tint(uint32_t q) { return q < 500000 ? tint_step[tint_gain[tint_row[q >> 8] * 256 + (q & 255)]].step : 40; }
/* One table at a signed argument. */
uint32_t cc2lean_glow(int32_t v) { return v < 0 ? 0 : v < 6000 ? glow_ramp[v] : 99; }
/* The same table, where a negative argument counts as a large one. */
uint32_t cc2lean_gleam(uint32_t v) { return v < 6000 ? glow_ramp[v] : 99; }
