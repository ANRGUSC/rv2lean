#include <stdint.h>
/* Loops whose number of iterations is an argument. Each contract in loops.sh is for every count. */
void cc2lean_tail(uint8_t *p, uint32_t n, uint32_t k, uint8_t v) { while (k < n) p[k++] = v; }
void cc2lean_raise(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[i] += 3; }
void cc2lean_veil(const uint8_t *from, uint8_t *to, uint32_t n) { for (; n; n--) *to++ = *from++ ^ 0x5a; }
void cc2lean_parts(uint8_t *p, uint32_t n, uint32_t m) {
  for (uint32_t i = 0; i < m; i++) p[i] = 1;
  for (uint32_t i = m; i < n; i++) p[i] = 2;
}
/* No summary fits these. */
void cc2lean_comb(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i += 2) p[i] = 9; }
void cc2lean_leap(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i != n; i += 2) p[i] = p[i + 1] = 9; }
void cc2lean_root(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i * i < n; i++) p[i] = 9; }
static uint8_t __attribute__((noinline)) twice(uint8_t x) { __asm__ volatile(""); return 2 * x; }
void cc2lean_each(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[i] = twice(p[i]); }
