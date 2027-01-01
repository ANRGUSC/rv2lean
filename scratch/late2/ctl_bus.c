/* Bus timetable: shift n departure marks, then note the kind of day. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int ctl_bus(unsigned int day, unsigned int shift, unsigned int n,
                     unsigned char *dep)
{
    unsigned int i;

    ONE_ROUND
    for (i = 0; i < n; i++)
        dep[i] = (unsigned char)(dep[i] + shift);
    if (day < 5u) {                 /* working day */
        dep[13] = (unsigned char)day;
        return n;
    }
    if (day == 5u) {                /* Saturday */
        dep[14] = (unsigned char)shift;
        dep[17] = (unsigned char)(n + 3u);
        dep[19] = (unsigned char)(5u * shift);
        return 2u * n;
    }
    if (day == 6u) {                /* Sunday */
        dep[15] = (unsigned char)n;
        return shift;
    }
    if (day == 7u) {                /* holiday */
        dep[16] = 1;
        return 0;
    }
    return 0xFFFFFFFFu;             /* no such day */
}
