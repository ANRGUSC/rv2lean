/* Shape D (control). A beehive's honey over n days, then a fixed comb chart. */
#include <stdint.h>

/* no bound required on n: the code cuts it at 32; comb has 64 bytes */
uint32_t beehive_honey(unsigned char *comb, uint32_t n, uint32_t honey,
                       uint32_t nectar)
{
    uint32_t i, p, j;
    if (n > 32u)
        n = 32u;
    for (i = 0; i < n; i++)
        honey = (honey >> 1) + (honey ^ nectar);
    for (j = 0; j < 64u; j++)
        comb[j] = (unsigned char)(11u * j + 6u);
    for (p = 0; p < 7u; p++)
        for (j = 0; j < 64u; j++)
            comb[j] = (unsigned char)(comb[j]
                                      + (comb[(j + 1u) & 63u] ^ p));
    return honey;
}
