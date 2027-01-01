/* A kettle with m cups on the tray: n <= m cups get the same mark, then the chime is worked out. */
typedef unsigned char u8;
typedef unsigned int u32;

__attribute__((noinline))
u32 kettle_chime_m(u8 *cups, u32 n, u32 m)
{
    (void)m;                    /* m only bounds n, in the precondition */
    for (u32 i = 0; i < n; i++)
        cups[i] = 0x3C;
    u32 x = 0x1D2F;
    for (u32 r = 0; r < 600; r++) {
        x ^= x << 7;
        x ^= x >> 9;
        x += 0x6B;
    }
    return x;
}
