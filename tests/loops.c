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
/* The shorter part of a text if it is wanted, and what was asked for in front, low byte first. */
void cc2lean_ask(uint8_t want, const uint8_t *a, uint32_t n, uint32_t k, uint8_t *out) {
  static uint32_t asked; static uint8_t yes;
  asked = k; yes = want != 0;
  __asm__ volatile("" ::: "memory");
  for (int i = 0; i < 4; i++) out[i] = (uint8_t)(asked >> 8 * i);
  if (yes) for (uint32_t i = 0; i < (k < n ? k : n); i++) out[4 + i] = a[i];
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
/* A text of any length into a card of 96 bytes, by way of a copy on the stack. */
void cc2lean_label(const uint8_t *s, uint8_t *card) {
  uint8_t t[96];
  for (uint32_t i = 0; i < 96; i++) t[i] = card[i];
  uint32_t n = length(s);
  for (uint32_t i = 0; i < n; i++) t[8 + i] = s[i];
  t[8 + n] = 0;
  __asm__ volatile("" : : "r"(t) : "memory");
  for (uint32_t i = 0; i < 96; i++) card[i] = t[i];
}
/* A text in brackets if it is short, else its first 12 characters. */
uint32_t cc2lean_quote(const uint8_t *s, uint8_t *out) {
  uint32_t n = length(s);
  if (n < 20) {
    out[0] = '<';
    for (uint32_t i = 0; i < n; i++) out[1 + i] = s[i];
    out[1 + n] = '>';
    return n + 2;
  }
  for (uint32_t i = 0; i < 12; i++) out[i] = s[i];
  return 12;
}
