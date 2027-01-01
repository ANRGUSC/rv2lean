/* A parade: n of at most m lanterns count down from m, then a fixed number. */
typedef unsigned char u8;
typedef unsigned int u32;

__attribute__((noinline))
u32 lantern_parade(u8 *lanterns, u32 n, u32 m)
{
    for (u32 i = 0; i < n; i++)
        lanterns[i] = (u8)(m - i);
    u32 flame = 0x6E5, wind = 0x4B2D;
    for (u32 r = 0; r < 420; r++) {
        flame = (flame << 5) | (flame >> 27);
        wind -= flame;
        flame ^= wind;
        wind += 0x3D;
    }
    return flame - wind;
}
