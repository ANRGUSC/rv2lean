/* Zones along a line: a constant table gives the zone of every place, and the result is made from the zone. */
#include <stdint.h>
#include "runs.h"

/* The charge at a kilometre stone, as two bytes on the ticket. No charge beyond the last stone. */
void cc2lean_toll(uint32_t metre, uint8_t *ticket) {
  uint32_t charge = metre < TOLL_END ? 25u + 40u * toll_zone[metre] : 0;
  ticket[0] = (uint8_t)charge;
  ticket[1] = (uint8_t)(charge >> 8);
}

/* The mesh of the sieve at a place of the drum. The outlet, everything beyond, has mesh 900. */
uint32_t cc2lean_sieve(uint32_t mm) {
  if (mm >= SIEVE_END) return 900;
  return sieve_mesh[sieve_part[mm]];
}
