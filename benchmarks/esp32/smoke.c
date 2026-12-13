// Freestanding QEMU user-mode driver. Each upstream file is a separate object.
// The exit status of a failed check is the source line number.
#include "dsp_common.h"
#include "dsps_add.h"
#include "dsps_sub.h"
#include "dsps_mul.h"
#include "dsps_mulc.h"
#include "dsps_dotprod.h"
#include "dspi_dotprod.h"
#include "dspm_mult.h"
#include "yuv.h"

#define CHECK(ok) do { if (!(ok)) return __LINE__; } while (0)

static int check(void)
{
    CHECK(dsp_is_power_of_two(1024) && !dsp_is_power_of_two(0));
    CHECK(!dsp_is_power_of_two(1025) && dsp_power_of_two(1025) == 10);

    // Two rows of three elements. The third element of each row is negative.
    static const int8_t x[] = { 2, 4, -2, 6, 8, -4 };
    static const int8_t y[] = { 3, 2, 4 };
    static int8_t z[] = { 0, 91, 0, 91, 0 };
    CHECK(dsps_add_s8_ansi(x, y, z, 3, 1, 1, 2, 0) == ESP_OK);
    CHECK(z[0] == 5 && z[2] == 6 && z[4] == 2 && z[1] == 91 && z[3] == 91);
    CHECK(dsps_sub_s8_ansi(x, y, z, 3, 2, 1, 1, 0) == ESP_OK);
    CHECK(z[0] == -1 && z[1] == -4 && z[2] == 4);
    CHECK(dsps_mul_s8_ansi(x, y, z, 3, 1, 1, 1, 1) == ESP_OK);
    CHECK(z[0] == 3 && z[1] == 4 && z[2] == -4);
    CHECK(dsps_mul_s8_ansi(NULL, y, z, 3, 1, 1, 1, 0) == ESP_ERR_DSP_PARAM_OUTOFRANGE);
    int32_t dots[2];
    CHECK(dsps_dp_s8_ansi(x, y, dots, 0) == ESP_OK && dots[0] == 0);
    CHECK(dsps_dp_s8_ansi(x, y, dots, 3) == ESP_OK && dots[0] == 6);
    CHECK(dspm_mult_mxn_1xm_int8_ansi(x, y, dots, 2, 3) == ESP_OK);
    CHECK(dots[0] == 6 && dots[1] == 18);

    static const int16_t a[] = { 2, 4, 6, 8 };
    static const int16_t b[] = { 1, 2, 3, 4 };
    int16_t c[4];
    CHECK(dsps_add_s16_ansi(a, b, c, 4, 1, 1, 1, 0) == ESP_OK);
    CHECK(c[0] == 3 && c[1] == 6 && c[2] == 9 && c[3] == 12);
    CHECK(dsps_sub_s16_ansi(b, a, c, 2, 1, 2, 1, 0) == ESP_OK);
    CHECK(c[0] == -1 && c[1] == -4);
    CHECK(dsps_mul_s16_ansi(a, b, c, 2, 2, 2, 1, 1) == ESP_OK);
    CHECK(c[0] == 1 && c[1] == 9);
    CHECK(dsps_mulc_s16_ansi(a, c, 4, 16384, 1, 1) == ESP_OK);
    CHECK(c[0] == 1 && c[1] == 2 && c[2] == 3 && c[3] == 4);
    CHECK(dsps_dotprod_s16_ansi(a, b, c, 4, 15) == ESP_OK && c[0] == 60);
    CHECK(dspm_mult_s16_ansi(a, b, c, 2, 2, 2, 15) == ESP_OK);
    CHECK(c[0] == 14 && c[1] == 20 && c[2] == 30 && c[3] == 44);

    static uint8_t pixels[] = { 2, 5, 7, 1 };
    static uint8_t kernel[] = { 1, 1, 1, 1 };
    static image2d_t img = { pixels, 1, 1, 2, 2, 2, 2 };
    static image2d_t filter = { kernel, 1, 1, 2, 2, 2, 2 };
    uint8_t r, g, blue;
    CHECK(dspi_dotprod_u8_ansi(&img, &filter, &r, 2, 2, 1) == ESP_OK && r == 8);
    CHECK(dspi_dotprod_u8_ansi(&img, &filter, &r, 3, 2, 1) == ESP_ERR_DSP_PARAM_OUTOFRANGE);
    yuv2rgb(16, 128, 128, &r, &g, &blue);
    CHECK(r == 0 && g == 0 && blue == 0);
    yuv2rgb(128, 0, 255, &r, &g, &blue);
    CHECK(r == 255 && g == 185 && blue == 0);
    return 0;
}

void app_main(void)
{
    register int status __asm__("a0") = check();
    register int exit_nr __asm__("a7") = 93;
    __asm__ volatile ("ecall" : : "r"(status), "r"(exit_nr) : "memory");
    __builtin_unreachable();
}
