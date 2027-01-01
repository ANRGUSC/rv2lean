/* Shape A. A lighthouse log: n computed glow levels, then one beacon level. */
#include <stdint.h>

static unsigned char glow[301];

/* requires n <= 300; out has n + 1 bytes, apart from glow */
void lighthouse_sweep(unsigned char *out, uint32_t n, uint32_t phase,
                      uint32_t beacon)
{
    uint32_t i;
    for (i = 0; i < n; i++)
        glow[i] = (unsigned char)(phase + 3u * i);
    glow[n] = (unsigned char)beacon;
    for (i = 0; i <= n; i++)
        out[i] = (unsigned char)(glow[i] ^ 0x5Au);
}
