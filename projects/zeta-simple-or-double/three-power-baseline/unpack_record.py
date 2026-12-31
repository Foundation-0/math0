"""Decode the public ajp88 board packet as data. Never evaluate submitted commands."""
from pathlib import Path
import hashlib
import lzma
import re
import sys


def checksum(buf):
    h = 2166136261
    for x in buf:
        h = ((h ^ x) * 16777619) & 0xffffffff
    return h


def unpack(source):
    if hashlib.sha256(source).hexdigest() != '23a74989deb0cfd7d67ff62be4ba63847088fa3f60df8c2768abf08739d0c2ef':
        raise ValueError("unexpected Solution.lean revision")
    packet = source.split(b'\n#board_text ')[1].split(b'\n#board_run')[0].splitlines()
    n, h = map(int, packet[0].split())
    txt = b''.join(line[1:-1] for line in packet[1:])
    data = bytearray()
    for i in range(0, len(txt), 16):
        x = 0
        for b in txt[i:i + 16]:
            x = 93*x + (b-32-(b > 34)-(b > 92))
        data.extend(x.to_bytes(13, 'little'))
    dec = lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=[
        dict(id=lzma.FILTER_LZMA1, dict_size=1 << 23, lc=4, lp=0, pb=0)])
    raw = dec.decompress(data, max_length=n)
    if (len(raw), checksum(raw)) != (n, h):
        raise ValueError("packet checksum")
    pieces = []
    p = 0
    for _ in range(668):
        size = raw[p]
        pieces.append(raw[p+1:p+1+size])
        p += 1+size
    out = bytearray()
    while p < n:
        b = raw[p]
        p += 1
        if 32 <= b < 127 or b in (10, 30):
            out.append(b)
        elif b == 255:
            out.append(raw[p])
            p += 1
        else:
            j = b-97 if b >= 127 else b-(b > 10)-(b > 30)
            if b >= 253:
                j = 156 + (b-253)*256 + raw[p]
                p += 1
            out.extend(pieces[j])
    chunks = [re.sub(rb'\xc2\xa7(\d+)\xc2\xa7', rb'BoardSource.data\1', blob)
              for blob in bytes(out).split(b'\x1e')]
    runs = re.findall(rb'\n#board_run (\d+) (\d+) (\d+)', source)
    if len(chunks) != len(runs) or len(runs) != 11:
        raise ValueError("chunk count")
    for i, (blob, run) in enumerate(zip(chunks, runs)):
        if (i, len(blob), checksum(blob)) != tuple(map(int, run)):
            raise ValueError(f"chunk {i}")
        print(i, len(blob), checksum(blob), hashlib.sha256(blob).hexdigest())
    return chunks


if __name__ == '__main__':
    result = unpack((Path(__file__).resolve().parent/'sources/Solution.lean').read_bytes())
    if len(sys.argv) == 2:
        folder = Path(sys.argv[1])
        folder.mkdir(exist_ok=True)
        for idx, chunk in enumerate(result):
            (folder/f'chunk{idx}.txt').write_bytes(chunk)
