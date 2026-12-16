#include "lv_tlsf.h"

void *initialize(void *control, void *pool, size_t length)
{
    lv_tlsf_t tlsf = lv_tlsf_create(control);
    if (!tlsf) return NULL;
    return lv_tlsf_add_pool(tlsf, pool, length);
}
