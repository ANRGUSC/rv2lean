/* Shape C. A bakery oven: load n of m trays, then eight fixed baking passes. */
#include <stdint.h>

/* requires n <= m, m <= 40; rack has m bytes, oven 64, apart */
uint32_t bakery_oven(unsigned char *rack, unsigned char *oven,
                     uint32_t n, uint32_t m, uint32_t dough)
{
    uint32_t i, p, j;
    for (i = 0; i < n; i++)
        rack[i] = (unsigned char)dough;
    for (p = 0; p < 8u; p++)
        for (j = 0; j < 64u; j++)
            oven[j] = (unsigned char)(5u * oven[j] + p + j);
    return m - n;
}
