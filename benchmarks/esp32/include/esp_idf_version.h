// Select the esp_cpu.h declarations in dsp_common.h. No SDK calls are linked.
#define ESP_IDF_VERSION_VAL(a,b,c) (((a) << 16) | ((b) << 8) | (c))
#define ESP_IDF_VERSION ESP_IDF_VERSION_VAL(5,0,0)
