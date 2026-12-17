"""Post-disclosure experimental provider instances on five regression callers."""
import csv
import json
from check import HERE, manifests, require

PROVIDERS={
    "FT_New_Library":"arena_alloc",
    "mui_u8g2_draw_button_utf":"u8g2_font_calc_vref_top",
    "FT_ClassicKern_Free":"arena_free",
    "u8x8_cad_SendData":"capture_byte",
    "u8g2_Setup_ssd1309_128x128_noname0_2":"configure_display",
}

def cohort():
    manifests()
    with (HERE/"heldout-callbacks.csv").open() as f:
        keys={(r["project"],r["symbol"]) for r in csv.DictReader(f) if r["status"]=="conditional"}
    items={r["symbol"]:r for r in map(json.loads,(HERE/"test.jsonl").read_text().splitlines())
           if (r["project"],r["symbol"]) in keys}
    require(len(items)==len(keys)==5,"wrong callback cohort")
    return items

def fixture(symbol,raw,*,effects=False):
    a,b,c,d=0x1000,0x2000,0x3000,0x4000
    addr=0x80000
    args=[a,b,c,d,2,1,3,5]
    patches={}
    def word(p,x):
        patches.update(enumerate(x.to_bytes(4,'little'),p))
    if symbol=="FT_New_Library":
        word(a,c)
        word(a+4,addr)
        word(c,d)
        word(c+4,4096)
    elif symbol=="FT_ClassicKern_Free":
        word(a+100,c)
        word(c,d)
        word(c+8,addr)
        word(d,0x5000)
    elif symbol=="u8x8_cad_SendData":
        word(a+12,addr)
        args[1]=1
        word(c,65)
    elif symbol.startswith("u8g2_Setup"):
        word(b,addr)
        word(b+4,addr)
    elif symbol=="mui_u8g2_draw_button_utf":
        word(a,b)
        word(b+92,addr)
        word(b+142,8)
        args[1:6]=[1,12,1,1,c]
        word(a+42,20 | (20<<16))
    else:
        raise ValueError(symbol)
    return args,patches
