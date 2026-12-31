#include <stdint.h>
/* Loops whose number of iterations is an argument. Each contract in loops.sh is for every count. */
void cc2lean_tail(uint8_t *p, uint32_t n, uint32_t k, uint8_t v) { while (k < n) p[k++] = v; }
void cc2lean_raise(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[i] += 3; }
void cc2lean_veil(const uint8_t *from, uint8_t *to, uint32_t n) { for (; n; n--) *to++ = *from++ ^ 0x5a; }
void cc2lean_parts(uint8_t *p, uint32_t n, uint32_t m) {
  for (uint32_t i = 0; i < m; i++) p[i] = 1;
  for (uint32_t i = m; i < n; i++) p[i] = 2;
}
/* Two short counts, a mark at a constant place, and the parts after it. */
void cc2lean_join(const uint8_t *a, uint32_t n, const uint8_t *b, uint32_t m, uint8_t *out) {
  *out++ = 42;
  for (uint32_t i = 0; i < n; i++) *out++ = a[i];
  for (uint32_t i = 0; i < m; i++) *out++ = b[i];
}
/* The first k bytes, or all if there are fewer, between two marks. */
void cc2lean_clip(const uint8_t *a, uint32_t n, uint32_t k, uint8_t *out) {
  if (k > n) k = n;
  out[0] = 1; out[1] = (uint8_t)k;
  for (uint32_t i = 0; i < k; i++) out[2 + i] = a[i];
}
/* The length in two bytes behind the text. */
void cc2lean_trail(const uint8_t *a, uint32_t n, uint8_t *out) {
  for (uint32_t i = 0; i < n; i++) out[i] = a[i];
  out[n] = (uint8_t)n; out[n + 1] = (uint8_t)(n >> 8);
}
/* One of two texts, and which one it was. */
void cc2lean_either(uint8_t s, const uint8_t *a, uint32_t n, const uint8_t *b, uint32_t m, uint8_t *out) {
  const uint8_t *p = a; uint32_t k = n;
  if (s) { p = b; k = m; }
  *out++ = s != 0;
  for (uint32_t i = 0; i < k; i++) *out++ = p[i];
}
/* Through a buffer of its own. */
void cc2lean_relay(const uint8_t *a, uint32_t n, uint8_t *out) {
  static uint8_t hold[64];
  for (uint32_t i = 0; i < n; i++) hold[i] = a[i] ^ 1;
  __asm__ volatile("" ::: "memory");
  for (uint32_t i = 0; i < n; i++) out[i] = hold[i];
}
/* Two texts in one buffer, the second at a multiple of 8, and back in the other order. */
void cc2lean_slots(const uint8_t *a, uint32_t n, const uint8_t *b, uint32_t m, uint8_t *out) {
  static uint8_t pool[160];
  uint32_t at = (n + 7) & ~7u;
  for (uint32_t i = 0; i < n; i++) pool[i] = a[i];
  for (uint32_t i = 0; i < m; i++) pool[at + i] = b[i];
  __asm__ volatile("" ::: "memory");
  for (uint32_t i = 0; i < m; i++) out[i] = pool[at + i];
  for (uint32_t i = 0; i < n; i++) out[m + i] = pool[i];
}
/* One row of knitting: an edge stitch, the chart in relief or a plain ground, a hem behind it. Then the chart is wiped. */
void cc2lean_knit(uint8_t *row, uint8_t *chart, uint32_t width, uint32_t hem, uint8_t relief) {
  if (relief) for (uint32_t i = 0; i < width; i++) row[1 + i] = chart[i] | 0x80;
  else for (uint32_t i = 0; i < width; i++) row[1 + i] = 0x11;
  row[0] = 0x7e;
  for (uint32_t i = 0; i < hem; i++) row[1 + width + i] = 0x33;
  for (uint32_t i = 0; i < width; i++) chart[i] = 0;
}
/* Nothing without permission: the pointer is masked. */
uint32_t cc2lean_gate(uint8_t on, const uint8_t *a, uint32_t n, uint8_t *out) {
  const uint8_t *p = on ? a : 0;
  __asm__("" : "+r"(p));
  if (!p) return 0;
  for (uint32_t i = 0; i < n; i++) out[i] = p[i];
  return 1;
}
/* No summary fits these. */
void cc2lean_comb(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i += 2) p[i] = 9; }
void cc2lean_leap(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i != n; i += 2) p[i] = p[i + 1] = 9; }
void cc2lean_root(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i * i < n; i++) p[i] = 9; }
static uint8_t __attribute__((noinline)) twice(uint8_t x) { __asm__ volatile(""); return 2 * x; }
void cc2lean_each(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[i] = twice(p[i]); }
/* The length of a text, looked for byte by byte, and then the text without the lowest bit of each byte. */
static uint32_t __attribute__((noinline)) length(const uint8_t *s) { uint32_t n = 0; while (s[n++]); return n - 1; }
uint32_t cc2lean_even(const uint8_t *s, uint8_t *out) {
  uint32_t n = length(s);
  for (uint32_t i = 0; i < n; i++) out[i] = s[i] & 0xfe;
  return n;
}
/* A strip of 90 dots, then the characters of a text punched over the first of them. */
void cc2lean_tape(const uint8_t *s, uint8_t *strip) {
  for (uint32_t i = 0; i < 90; i++) strip[i] = '.';
  uint32_t n = length(s);
  for (uint32_t i = 0; i < n; i++) strip[i] = s[i] ^ 0x40;
}
/* A code of at least 7 characters is scrambled and sealed, any other gives ten question marks. */
uint32_t cc2lean_badge(const uint8_t *s, uint8_t *out) {
  uint32_t n = length(s), good = n >= 7;
  if (good) {
    for (uint32_t i = 0; i < n; i++) out[i] = s[i] ^ 0x15;
    out[n] = '!';
  } else for (uint32_t i = 0; i < 10; i++) out[i] = '?';
  return good;
}
/* Controls: conditionals within conditionals at the end of a path, closed also by splitting all of them at once. */
/* A pennant of three bands, the middle one in another colour at night. What is behind it stays. */
void cc2lean_pennant(uint8_t *cloth, uint32_t top, uint32_t mid, uint32_t low, uint8_t night) {
  uint8_t dye = night ? 0x61 : 0x24;
  uint32_t i = 0;
  for (; i < top; i++) cloth[i] = 0x52;
  for (; i < mid; i++) cloth[i] = dye;
  for (; i < low; i++) cloth[i] = 0x47;
}
/* A window of n panes seen through tinted glass, with a blind over the first of them. */
void cc2lean_blind(const uint8_t *view, uint8_t *pane, uint32_t n, uint32_t down) {
  for (uint32_t i = 0; i < n; i++) pane[i] = view[i] ^ 0x0c;
  for (uint32_t i = 0; i < down; i++) pane[i] = 0x77;
}
