"""Post-disclosure provider fixtures for the eleven prospective conditional results."""
from blind_report import MANIFEST, require, key
import csv,json,hashlib
from check import HERE

PROVIDERS={
    'BrotliDestroyBlockSplit':'recycle_block',
    'BrotliBootstrapFree':'recycle_block',
    'BrotliDestroyManagedDictionary':'recycle_block',
    'BrotliDecoderDestroyInstance':'recycle_block',
    'BrotliDecoderStateCleanup':'recycle_block',
    'BrotliDecoderStateCleanupAfterMetablock':'recycle_block',
    'BrotliSharedDictionaryDestroyInstance':'recycle_block',
    'BrotliDecoderHuffmanTreeGroupInit':'reserve_tree',
    'protobuf_c_service_invoke_internal':'record_request',
    'WebPRescalerImportRow':'import_pixel',
    'VP8GetCostLuma4':'set_dc',
}

def cohort():
    data=(HERE/'blind.jsonl').read_bytes()
    require(hashlib.sha256(data).hexdigest()==MANIFEST,'manifest drift')
    with (HERE/'blind-callbacks.csv').open() as f:
        keys={key(r) for r in csv.DictReader(f) if r['status']=='conditional'}
    rows={x['symbol']:x for x in map(json.loads,data.splitlines()) if key(x) in keys}
    require(len(keys)==11 and rows.keys()==PROVIDERS.keys(),'callback cohort mismatch')
    return rows

def fixture(symbol,raw,*,effects=False):
    a,b,c,d=0x1000,0x2000,0x3000,0x4000
    fn=0x80000
    args=[a,b,c,d,2,1,3,5]
    patches={}
    def word(p,x):
        patches.update(enumerate(x.to_bytes(4,'little'),p))
    def free(base,offset):
        word(base+offset,fn)
        word(base+offset+4,c)
    if symbol=='BrotliBootstrapFree':free(b,4)
    elif symbol=='BrotliDestroyManagedDictionary':free(a,8)
    elif symbol=='BrotliDestroyBlockSplit':
        free(a,4)
        word(b+8,d)
        word(b+12,d+256)
    elif symbol=='BrotliSharedDictionaryDestroyInstance':
        free(a,0x2dc)
        for i,offset in enumerate((0x2c8,0x2d0,0x2d4)):word(a+offset,d+i*256)
    elif symbol=='BrotliDecoderHuffmanTreeGroupInit':
        word(a+28,fn)
        word(a+32,c)  # unused word in this fixed layout
        word(a+36,c)
        word(c,d)
        word(c+4,8192)
        args[2:5]=[256,256,2]
    elif symbol.startswith('BrotliDecoder'):
        free(a,32)
        for i,offset in enumerate((0x258,0x254,0xfc,0x7c,0x8c,0x9c,0x260,0x64,0xac)):
            word(a+offset,d+i*256)
    elif symbol=='protobuf_c_service_invoke_internal':
        args[1]=1
        args[4]=0x5000
        word(a+16,fn)
        word(c,1234)
    elif symbol=='WebPRescalerImportRow':
        word(0x2203c,fn)
        word(a+84,d)
        for offset in (12,48,52,56,60):word(a+offset,1)
        word(b,127)
    elif symbol=='VP8GetCostLuma4':
        word(a+24,d)
        word(a+92,1)
        word(b,7)
        word(0x2210c,fn)
    else:raise ValueError(symbol)
    return args,patches
