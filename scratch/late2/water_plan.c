/* Irrigation: opening and closing marks of n valves for one water source. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int water_plan(unsigned int source, unsigned int n,
                        unsigned char *opens, unsigned char *shuts)
{
    unsigned int first, step, i;

    if (source < 10u) {             /* well */
        opens[30] = (unsigned char)source;
        first = 3u * source;
        step = 2;
    } else if (source < 100u) {     /* rain barrel */
        shuts[30] = (unsigned char)(source - 10u);
        first = source;
        step = 5;
    } else {                        /* mains */
        first = 240;
        step = 7;
    }
    ONE_ROUND
    for (i = 0; i < n; i++)
        opens[i] = (unsigned char)(first + step * i);
    ONE_ROUND
    for (i = 0; i < n; i++)
        shuts[i] = (unsigned char)(opens[i] + 6u);
    return step * n;
}
