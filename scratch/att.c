/* Attack functions of the review of pull request 59. Own constructions, not for merging. */
#include <stdint.h>
#include "att.h"
#ifndef TOP
#define TOP 5000
#endif
uint32_t cc2lean_moss(uint32_t a) { return a < TOP ? moss_tab[a] : 3; }
#ifdef NEXT
uint32_t cc2lean_moss2(uint32_t a) { return sand[a & 63]; }
#endif
uint32_t cc2lean_ram(uint32_t a) { return a < 5000 ? ram_tab[a] : 3; }
uint32_t cc2lean_put(uint32_t a) { ram_tab[17] = 1; return a < 5000 ? ram_tab[a] : 3; }
uint32_t cc2lean_roam(uint32_t a) { ram_tab[(a >> 3) & 255] = 1; return a < 5000 ? ram_tab[a] : 3; }
uint32_t cc2lean_lobe(uint32_t a) { return a < 65536 ? lobe_leaf[lobe_root[a >> 5] * 48 + (a & 31)] : 11; }
uint32_t cc2lean_frost(uint32_t a) { return a < 3000 ? (uint32_t)(int32_t)frost_tab[a] : 0; }
