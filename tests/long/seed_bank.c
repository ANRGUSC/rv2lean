/* Shape C. A seed bank: mark n of m drawers, then set a fixed climate chart. */
#include <stdint.h>

/* requires n <= m, m <= 32; drawers has m bytes, chart 64, apart */
uint32_t seed_bank(unsigned char *drawers, unsigned char *chart,
                   uint32_t n, uint32_t m)
{
    uint32_t i, p, j;
    for (i = 0; i < n; i++)
        drawers[i] = 0xA5u;
    for (j = 0; j < 64u; j++)
        chart[j] = (unsigned char)(7u * j + 3u);
    for (p = 0; p < 7u; p++)
        for (j = 0; j < 64u; j++)
            chart[j] = (unsigned char)(chart[j]
                                       ^ ((chart[(j + 1u) & 63u] >> 1) + p));
    return n == m;
}
