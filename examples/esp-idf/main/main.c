#include <stdint.h>
#include "driver/gptimer.h"
#include "esp_rom_sys.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"

extern uint32_t merge_component(uint32_t, uint32_t);

static bool IRAM_ATTR wake(gptimer_handle_t timer,
                           const gptimer_alarm_event_data_t *event, void *arg) {
    BaseType_t yield = pdFALSE;
    vTaskNotifyGiveFromISR((TaskHandle_t)arg, &yield);
    return yield == pdTRUE;
}

void app_main(void) {
    gptimer_handle_t timer = NULL;
    const gptimer_config_t cfg = {
        .clk_src = GPTIMER_CLK_SRC_DEFAULT, .direction = GPTIMER_COUNT_UP,
        .resolution_hz = 1000000
    };
    const gptimer_event_callbacks_t callbacks = {.on_alarm = wake};
    const gptimer_alarm_config_t alarm = {.alarm_count = 25000};
    ESP_ERROR_CHECK(gptimer_new_timer(&cfg, &timer));
    ESP_ERROR_CHECK(gptimer_register_event_callbacks(timer, &callbacks, xTaskGetCurrentTaskHandle()));
    ESP_ERROR_CHECK(gptimer_enable(timer));
    ESP_ERROR_CHECK(gptimer_set_alarm_action(timer, &alarm));
    ESP_ERROR_CHECK(gptimer_start(timer));
    if (ulTaskNotifyTake(pdTRUE, pdMS_TO_TICKS(2000)) != 1) {
        esp_rom_printf("RV2LEAN_FAIL timer\n");
        return;
    }
    ESP_ERROR_CHECK(gptimer_stop(timer));
    ESP_ERROR_CHECK(gptimer_disable(timer));
    ESP_ERROR_CHECK(gptimer_del_timer(timer));
    const uint32_t local[] = {2, 17, 0x80000000, 7};
    const uint32_t remote[] = {5, 1, 0x7fffffff, 7};
    const uint32_t expected[] = {5, 17, 0x80000000, 7};
    for (unsigned i = 0; i < 4; ++i) {
        if (merge_component(local[i], remote[i]) != expected[i]) {
            esp_rom_printf("RV2LEAN_FAIL merge\n");
            return;
        }
    }
    esp_rom_printf("RV2LEAN_OK timer-isr task merge\n");
}
