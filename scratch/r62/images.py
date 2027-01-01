"""Numbers about the 50 images: writable sections, padding, readers. Ids and sizes only."""
import os, pathlib, sys
ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'benchmarks/contracts'), str(ROOT / 'tools')]
import contract as P, judge as J
from elftools.elf.elffile import ELFFile
n = with_data = padded = refused = differ = 0; most = 0
for f in sorted(pathlib.Path(os.environ['ADHOC_IMAGES']).rglob('*')):
    if not f.is_file() or f.read_bytes()[:4] != b'\x7fELF' or f.read_bytes()[16:18] != b'\x02\x00': continue
    n += 1; s, x, w = J.places(f.read_bytes()); i = P.Image(f)
    e = ELFFile(open(f, 'rb'))
    mine = [(t['sh_addr'], t['sh_size'], e.get_section(k).data() if t['sh_type'] == 'SHT_PROGBITS' else b'') for k, t in enumerate(e.iter_sections()) if t['sh_flags'] & 3 == 3 and t['sh_size']]
    same = sorted((a, m, b.rstrip(b'\0')) for a, m, b in mine) == [(a, m, b.rstrip(b'\0')) for a, m, b in x]
    differ += not same or (i.start, i.no_start) != (x, w); refused += bool(w); with_data += bool(x)
    pad = sum(b for _, b in s) - sum(m for _, m, _ in x); padded += pad > 0; most = max(most, pad)
    print('image', f.stem[:40], 'segments', len(s), 'sections', len(x), 'padding', pad, 'reason', w or 'none', 'same', same)
print('images', n, 'with writable data', with_data, 'padded', padded, 'most', most, 'refused', refused, 'differ', differ)
