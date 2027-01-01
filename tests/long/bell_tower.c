/* Shape B. A bell tower: a card packs the number of strokes and a peal kind. */
#include <stdint.h>

/* requires strokes <= 290, kind <= 7; card has 4 bytes, peal strokes, apart.
   The card is read back through a volatile pointer, so it is really loaded. */
uint32_t bell_tower(unsigned char *card, unsigned char *peal,
                    uint32_t strokes, uint32_t kind, uint32_t tone)
{
    const volatile unsigned char *seen = card;
    uint32_t word = (strokes << 3) | kind;
    uint32_t back, left, i;
    card[0] = (unsigned char)word;
    card[1] = (unsigned char)(word >> 8);
    card[2] = (unsigned char)(word >> 16);
    card[3] = (unsigned char)(word >> 24);
    back = seen[0];
    back |= (uint32_t)seen[1] << 8;
    back |= (uint32_t)seen[2] << 16;
    back |= (uint32_t)seen[3] << 24;
    left = back >> 3;
    if ((back & 7u) == 5u) {
        for (i = 0; i < left; i++)
            peal[i] = (unsigned char)(tone ^ i);
    } else {
        for (i = 0; i < left; i++)
            peal[i] = (unsigned char)(tone + 4u * i);
    }
    return back & 7u;
}
