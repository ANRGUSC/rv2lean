#include <stdint.h>
/* Loops that end on a byte they read. Each contract in scans.sh is for every place of that byte in its region. */
/* The number of bytes before the first semicolon. */
uint32_t cc2lean_seek(const uint8_t *p) { uint32_t n = 0; while (p[n] != 0x3b) n++; return n; }
/* Copy a line with its line feed. */
void cc2lean_line(uint8_t *to, const uint8_t *from) { uint8_t c; do { c = *from++; *to++ = c; } while (c != 0x0a); }
/* Put spaces over a field, up to its tab. */
void cc2lean_blank(uint8_t *p) { for (uint32_t i = 0; p[i] != 9; i++) p[i] = 0x20; }
/* Reads one byte further than the search has looked. */
uint32_t cc2lean_peek(const uint8_t *p) { uint32_t n = 0; while (p[n + 1] != 0x3b) n++; return n; }
/* Changes the byte ahead of the search, so the tab that should end it may be gone. */
void cc2lean_blot(uint8_t *p) { for (uint32_t i = 0; p[i] != 9; i++) p[i + 1] ^= 0x20; }
/* A field of 40 bytes: dashes, over them the word with its first space, a colon in place of that space, a hash mark at the end.
   A copy of the field goes to `out`. */
void cc2lean_stamp(uint8_t *field, const uint8_t *word, uint8_t *out) {
  for (uint32_t i = 0; i < 40; i++) field[i] = 0x2d;
  uint32_t n = 0;
  uint8_t c;
  do { c = word[n]; field[n] = c; n++; } while (c != 0x20);
  field[n - 1] = 0x3a;
  field[39] = 0x23;
  for (uint32_t i = 0; i < 40; i++) out[i] = field[i];
}
/* A card of 32 bytes goes to `out` with a mark of two bytes in front and, after the mark, the title up to its first
   unit separator, which becomes a tilde. The copy is made in a buffer of its own. */
void cc2lean_crest(uint8_t *out, const uint8_t *card, const uint8_t *title) {
  uint8_t tmp[32];
  for (uint32_t i = 0; i < 32; i++) tmp[i] = card[i];
  tmp[0] = 0xc3;
  tmp[1] = 0x5a;
  uint32_t n = 0;
  uint8_t c;
  do { c = title[n]; tmp[2 + n] = c; n++; } while (c != 0x1f);
  tmp[1 + n] = 0x7e;
  for (uint32_t i = 0; i < 32; i++) out[i] = tmp[i];
}
