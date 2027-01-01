/* A snowball: n rolls from a given size, then a fixed slope word is added. */
typedef unsigned int u32;

__attribute__((noinline))
u32 snowball_roll(u32 n, u32 snow)
{
    for (u32 i = 0; i < n; i++)
        snow = snow * 9 + 4;
    u32 slope = 0xB17;
    for (u32 r = 0; r < 550; r++) {
        slope += slope << 4;
        slope ^= slope >> 13;
        slope += 0x29;
    }
    return snow + slope;
}
