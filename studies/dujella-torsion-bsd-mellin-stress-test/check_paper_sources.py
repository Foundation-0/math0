"""Optional source-label check for locally supplied upstream TeX files.

This never downloads or redistributes source text; it checks two labels
and hashes, not the papers' mathematical claims.
"""
from pathlib import Path
import sys
import hashlib
import json

def main():
    if len(sys.argv)!=2:
        raise SystemExit("usage: check_paper_sources.py LOCAL_TEX_DIRECTORY")
    pins=json.loads((Path(__file__).resolve().parent/"PAPER_SOURCES.json").read_text())
    for name,pin in pins.items():
        raw=(Path(sys.argv[1])/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=pin["sha256"] or pin["label"] not in raw.decode():
            raise ValueError("source mismatch: "+name)
        print(name+": hash and label checked")
if __name__=="__main__":
    main()
