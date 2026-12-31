/* Zones along a line: a constant table gives the zone of every place, and the result is made from the zone. runs.sh writes own.h. */
#include <stdint.h>
#include "own.h"
/* The mesh of the sieve at a place of a drum. The outlet, everything beyond, has mesh 900. */
uint32_t sieve(uint32_t mm) {
  if (mm >= SIEVE_END) return 900;
  return sieve_mesh[sieve_part[mm]];
}
/* The charge at a metre of a toll road, as two bytes on the ticket. No charge beyond the end. */
void toll(uint32_t metre, uint8_t *ticket) {
  uint32_t charge = metre < TOLL_END ? 25u + 40u * toll_zone[metre] : 0;
  ticket[0] = (uint8_t)charge;
  ticket[1] = (uint8_t)(charge >> 8);
}
/* The number on a sample: the site above the reading of the gauge on that day. */
uint32_t label(uint32_t day, uint32_t site) { return site << 8 | (day < 6000 ? gauge[day] : 0); }
/* The kind of a bottle: two bottles lie on each place of the shelf. */
uint32_t shelf(uint32_t bottle) { return bottle < 7000 ? shelf_vintage[bottle] : 15; }
/* The kerb at a metre of a street. The plan goes on beyond what was built. */
uint32_t street(uint32_t metre) { return metre < 7000 ? street_kerb[metre] : 15; }
