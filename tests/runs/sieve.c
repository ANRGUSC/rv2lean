/* The mesh of the sieve at a place of a drum. The outlet, everything beyond, has mesh 900. runs.sh writes sieve.h. */
#include <stdint.h>
#include "sieve.h"
uint32_t sieve(uint32_t mm) {
  if (mm >= SIEVE_END) return 900;
  return sieve_mesh[sieve_part[mm]];
}
