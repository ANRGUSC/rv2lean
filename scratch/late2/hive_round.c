/* Bee hives: label = 4 * frames + colour of the queen's mark. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int hive_round(unsigned int label, unsigned char *slip,
                        const unsigned char *comb, unsigned char *tray)
{
    unsigned int frames = label >> 2, honey = 0, i;

    slip[0] = (unsigned char)label;
    ONE_ROUND
    for (i = 0; i < frames; i++) {
        honey += comb[i];
        tray[i] = (unsigned char)(comb[i] ^ 0x55u);
    }
    switch (slip[0] & 3u) {
    case 0:
        slip[1] = (unsigned char)honey;
        slip[4] = (unsigned char)(honey + frames);
        slip[6] = (unsigned char)(5u * honey);
        return honey;
    case 1:
        slip[2] = (unsigned char)frames;
        return honey + 2u * frames;
    case 2:
        slip[3] = 7;
        return 3u * honey;
    default:
        return 500u;
    }
}
