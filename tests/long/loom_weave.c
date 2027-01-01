/* Shape A. A carpet loom: n warp threads dyed from a pattern, one selvedge. */
#include <stdint.h>

static unsigned char warp[281];

/* requires 1 <= n <= 280; pattern has n bytes, cloth n + 1, all apart */
uint32_t loom_weave(const unsigned char *pattern, unsigned char *cloth,
                    uint32_t n, uint32_t selvedge)
{
    uint32_t i;
    for (i = 0; i < n; i++)
        warp[i] = (unsigned char)(pattern[i] + i);
    warp[n] = (unsigned char)selvedge;
    for (i = 0; i < n + 1u; i++)
        cloth[i] = (unsigned char)((warp[i] >> 1) + 9u);
    return n + 1u;
}
