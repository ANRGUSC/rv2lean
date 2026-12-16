"""Concrete development fixtures. These seed proof search only."""
from io import BytesIO
from elftools.elf.elffile import ELFFile

PROVIDERS = dict(luaZ_fill='read_chunk',luaD_rawrunprotected='record_state',
                 luaM_free_='recycle',luaH_free='recycle',luaE_freethread='recycle',
                 luaF_freeproto='recycle',POOL_tryAdd='count_job',
                 lv_font_get_glyph_width='mono_glyph',mbedtls_ssl_set_timer_cb='set_timer',
                 mbedtls_cipher_setup='reserve_context')


def fixture(symbol,raw,*,effects=False):
    a,b,c,d = 0x1000,0x2000,0x3000,0x4000
    args = [a,b,c,d,2,1,3,5]
    patches = {}
    def word(p,w):
        patches.update((p+i,v) for i,v in enumerate(w.to_bytes(4,'little')))
    provider = 0x80000
    role = PROVIDERS.get(symbol)
    if role == 'recycle':
        word(a+16,c)
        word(c,provider)
        word(c+4,d)
        word(c+12,1024)
        args[2] = 32
        if symbol=='luaH_free':
            word(b+8,1)
            word(b+12,0x5000)
        if symbol=='luaF_freeproto':
            word(b+20,2)
            word(b+52,0x5000)
    elif role=='read_chunk':
        word(a+8,provider)
        word(a+12,b)
        word(a+16,d)
        word(b,c)
        word(b+4,4)
        word(c,0x64636261)
    elif role in ('record_state','count_job'):
        args[1] = provider
    elif role=='mono_glyph':
        word(a,provider)
        args[1:3] = [65,66]
    elif role=='set_timer':
        args[2] = provider
        word(b,10)
        word(b+4,40)
    elif role=='reserve_context':
        word(b+28,c)
        word(c+40,provider)
        word(b+4,2)
    elif symbol=='mbedtls_ctr_drbg_update':
        args[2] = 1
        word(b,7)
        # Generate a warm AES-256 context and initialized lookup tables
        # with this ELF's own key scheduler. This is only an input proposal,
        # not a trusted initialization primitive or a claim about AES.
        from realize import image, propose
        span,initial = image(raw)
        table = ELFFile(BytesIO(raw)).get_section_by_name('.symtab')
        key_entry = table.get_symbol_by_name('mbedtls_aes_setkey_enc')[0]['st_value']
        def capture(pc,ins,reg,mem):
            if ins.args == (0,1,0) and ins.op=='jalr' and reg[1]==0:
                patches.update((p,x) for p,x in mem.items()
                               if a+32<=p<a+32+280 or span[0]+len(span[3])<=p<0x80000)
        propose((span[0],key_entry,*span[2:]),[a+32,c,256,1,2,3,4,5],initial,visit=capture)
        if patches.get(a+32)!=14:
            raise ValueError('missing AES-256 key schedule')
    elif symbol.startswith(('lv_spinbox','lv_textarea','lv_list')):
        syms = ELFFile(BytesIO(raw)).get_section_by_name('.symtab')
        def address(name):
            return syms.get_symbol_by_name(name)[0]['st_value']
        # LVGL's 32-bit TLSF control, one 4 KiB free block and trailing sentinel.
        delete = effects and symbol=='lv_textarea_del_char_forward'
        if symbol != 'lv_textarea_del_char_forward' or delete:
            word(address('_lv_anim_ll'),68)
            from heap_layout import CONTROL, words
            word(address('tlsf'),CONTROL)
            for p,w in words().items():
                if w:  # The probe already initializes all other bytes to zero.
                    word(p,w)
        if symbol=='lv_list_add_text' or delete:
            # Screen object, display list, driver and two distinct timers.
            # Keep the display's default theme absent, as supported by LVGL.
            disp,screens = 0x8000,0x9000
            word(address('_lv_anim_tmr'),0xa000)
            word(address('disp_def'),disp)
            word(address('_lv_disp_ll')+4,disp)
            word(address('_lv_disp_ll')+8,disp)
            word(disp,0xb000)
            word(0xb000,320 + (240 << 16))
            word(disp+4,0xc000)
            word(disp+12,screens)
            word(disp+36,1)
            word(screens,a)
        if symbol=='lv_list_add_text':
            word(a,address('lv_obj_class'))
            word(b,65)  # NUL-terminated "A"
        else:
            word(a+36,b)
            word(b+36,c)
            word(b+4,a)
            word(b+72,8)  # static text
            if delete:
                word(c,0x4241)  # writable buffer containing AB and a terminator
        if symbol.startswith('lv_spinbox'):
            word(a+104,9)
            word(a+112,1)
            word(a+116,1)
            args[1:3] = [1,9]
    else:
        raise ValueError(symbol)
    return args,patches


# Additional, independently checkable consequences of the example layouts.
# The first argument of each pair is an address, or None for the return register.
EFFECTS = {
    'POOL_tryAdd': (0x3000,1),
    'luaZ_fill': (None,97),
    'luaD_rawrunprotected': (0x3000,0x1000),
    'luaM_free_': (0x4000,0x2000),
    'luaH_free': (0x4000,0x2000),
    'luaE_freethread': (0x4000,0x1ffc),
    'luaF_freeproto': (0x4000,0x2000),
    'lv_font_get_glyph_width': (None,8),
    'lv_textarea_del_char_forward': (0x3000,0x42),
    'mbedtls_ssl_set_timer_cb': (0x2004,0),
    'mbedtls_cipher_setup': (0x103c,0x8103c),
}


def effect_source(symbol):
    p,value = EFFECTS[symbol]
    output = '(summary sampleLayout witness_ok v h)'
    if symbol=='lv_textarea_del_char_forward':
        return f"""
namespace Program
set_option maxHeartbeats 160000000
set_option maxRecDepth 65536

def sampleLayout := witnessMemory.layout fieldAddresses witnessRegs 1048576

theorem sample_inhabited : ∃ v, sampleLayout.Entry v :=
  witnessMemory.entry fieldAddresses witnessRegs 1048576 rfl

theorem buffer_checked : layoutCheck.postBytes sampleLayout {p} 2 = .known {value} := by
  decide +kernel

theorem sample_effect (v : Flow.Values) (h : sampleLayout.Entry v) :
    mask (Stride.fetch v.ram {p} 4) = 0x4241 ∧
    mask (Stride.fetch {output}.ram {p} 2) = {value} := by
  have before := h.memory {p} (by decide)
  rw [show sampleLayout.initial.cell {p} = .known 0x4241 by decide +kernel] at before
  exact ⟨before, layoutCheck.result_bytes witness_ok v h {p} 2 (by decide) buffer_checked⟩

end Program
"""
    if p is None:
        claim = f'{output}.get 10'
        rule = 'result_known witness_ok v h 10'
    else:
        claim = f'mask (Stride.fetch {output}.ram {p} 4)'
        rule = f'result_word witness_ok v h {p} (by decide)'
    return f"""
namespace Program

def sampleLayout := witnessMemory.layout fieldAddresses witnessRegs 1048576

theorem sample_inhabited : ∃ v, sampleLayout.Entry v :=
  witnessMemory.entry fieldAddresses witnessRegs 1048576 rfl

theorem sample_effect (v : Flow.Values) (h : sampleLayout.Entry v) :
    {claim} = {value} :=
  layoutCheck.{rule} (by decide +kernel)

end Program
"""
