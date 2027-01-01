/* Chess clock: thinking time of one side, noted on that side's dial. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int ctl_chess(const unsigned char *used, unsigned int n,
                       unsigned int black, unsigned char *dial)
{
    unsigned int spent = 0, i;

    ONE_ROUND
    for (i = 0; i < n; i++)
        spent += used[i];
    if (black != 0) {
        dial[1] = (unsigned char)spent;
        dial[3] = (unsigned char)(n + 9u);
        dial[5] = (unsigned char)black;
        return spent + 5u;
    }
    dial[0] = (unsigned char)n;
    dial[2] = (unsigned char)(3u * spent);
    dial[4] = 1;
    return spent;
}
