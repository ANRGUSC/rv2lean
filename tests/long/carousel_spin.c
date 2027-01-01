/* A carousel: n horses are numbered from 17, then the crank word is spun. */
typedef unsigned char u8;
typedef unsigned int u32;

__attribute__((noinline))
u32 carousel_spin(u8 *horses, u32 n, u32 crank)
{
    for (u32 i = 0; i < n; i++)
        horses[i] = (u8)(i + 17);
    u32 x = crank, y = 0x7A31;
    for (u32 r = 0; r < 350; r++) {
        x += y << 2;
        y ^= x >> 5;
        x = x * 3 + 1;
    }
    return x ^ y;
}
