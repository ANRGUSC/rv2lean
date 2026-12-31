/* Constant tables with more entries than one path each can cover. tables.sh writes tables.h. */
#include <stdint.h>
#include "tables.h"
/* Two tables. A tune is a row of bars of 64 ticks: the first table names the bell of a bar, the second has the loudness of each bell
   at each tick. Silence after the end. */
uint32_t cc2lean_chime(uint32_t tick) { return tick < 120000 ? chime_loud[chime_bell[tick / 64]][tick % 64] : 0; }
/* One table: the price band of a parcel by its weight in grams. */
uint32_t cc2lean_parcel(uint32_t grams) { return grams < 7000 ? parcel_band[grams] : 8; }
/* One table of signed bytes: the correction of a sensor. A reading outside the table counts as the nearest one inside. */
int32_t cc2lean_trim(int32_t reading) { return trim_curve[reading < 0 ? 0 : reading > 5199 ? 5199 : reading]; }
