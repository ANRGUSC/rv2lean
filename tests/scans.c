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
/* Writes ahead of the search, so the tab that should end it may be gone. */
void cc2lean_blot(uint8_t *p) { for (uint32_t i = 0; p[i] != 9; i++) p[i + 1] = 0x20; }
