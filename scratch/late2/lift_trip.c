/* Elevator: order = 8 * stops + service mode. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int lift_mode(unsigned int order)
{
    return order & 7u;
}

unsigned int lift_trip(unsigned int order, unsigned int start,
                       unsigned char *log)
{
    unsigned int stops = order >> 3, mode, i;

    ONE_ROUND
    for (i = 0; i < stops; i++)
        log[i] = (unsigned char)(start + i);
    mode = lift_mode(order);
    if (mode == 0) {
        log[26] = (unsigned char)(start + stops);
        return stops;
    }
    if (mode == 1) {
        log[27] = 1;
        return 2u * stops + 3u;
    }
    if (mode == 2) {
        log[28] = (unsigned char)stops;
        return 0;
    }
    return 0xFFFFFFFFu;
}
