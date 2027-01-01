/* Shape D (control). A tram battery over n stops, then a fixed timetable job. */
#include <stdint.h>

/* requires n <= 40; table has 64 bytes */
uint32_t tram_battery(unsigned char *table, uint32_t n, uint32_t charge)
{
    uint32_t i, p, j;
    for (i = 0; i < n; i++)
        charge = charge - (charge >> 4) + 37u;
    for (p = 0; p < 8u; p++)
        for (j = 0; j < 64u; j++)
            table[j] = (unsigned char)(3u * table[j] + 2u * p + j);
    return charge;
}
