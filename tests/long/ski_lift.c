/* Shape B. A ski lift: a ticket packs the number of chairs and a run kind. */
#include <stdint.h>

/* requires count <= 300, kind <= 3; ticket has 2 bytes, chairs count + 1,
   apart. The store to chairs[0] could, for all the compiler knows, hit the
   ticket, so the ticket must be loaded again. */
uint32_t ski_lift(unsigned char *ticket, unsigned char *chairs,
                  uint32_t count, uint32_t kind)
{
    uint32_t word = (count << 2) | kind;
    uint32_t back, rides, i;
    ticket[0] = (unsigned char)word;
    ticket[1] = (unsigned char)(word >> 8);
    chairs[0] = 0xEEu;
    back = (uint32_t)ticket[0] | ((uint32_t)ticket[1] << 8);
    rides = back >> 2;
    for (i = 0; i < rides; i++) {
        if ((back & 3u) == 1u)
            chairs[i + 1u] = (unsigned char)(2u * i + 1u);
        else
            chairs[i + 1u] = (unsigned char)(200u - i);
    }
    return rides;
}
