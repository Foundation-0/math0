"""Adversarial input rows plus valid baselines for both parsers."""
from pathlib import Path
from sys import argv
from itertools import islice

def line_at(file, index):
    with open(file, encoding="ascii") as fp:
        return next(islice(fp,index-1,index)).rstrip("\n")

s = line_at("39.g6",6919)
w = line_at("39.cert",6919)
e = "E012212123365432415342003616054156403405"
a,b = map(int,w[1:].split())
c = line_at("21.cert",2)
g = line_at("21.g6",2)
yes = [(39,s,w),(39,s,e),(21,g,c)]
no = [(39,s,r) for r in [
    "", "W", "T"+w[1:], w+" ", w+" 0", w.replace(" ","  "), w.replace(" ",","),
    "W0"+w[1:], "W+"+w[1:], f"W-1 {b}", f"W0 {b}", f"W{a} 0",
    f"W{a+1} {b}", f"W{a} {b+1}", f"W{a} {a}", f"W{a|2} {b}", f"W{a} {b|256}",
    f"W{a+(1<<39)} {b}", f"W{a} {b+(1<<62)}", f"W{1<<64} {b}",
    f"W{a} {1<<80}", f"W256 {b}", f"W{a} 14", f"W{a&768} {b}",
    e[:-1], e+"0", "E7"+e[2:], "E11"+e[3:], "C"+e[1:], "C"+"0"*39
]]
no += [(21,g,r) for r in ["C","C"+"0"*21, "C6"+c[2:], c[:-1], c+"1", "c"+c[1:],"C/"+c[2:]]]
no += [(39,r,w) for r in [s[:-1],s+"?",s[0]+"!"+s[2:],s[:2]+chr(ord(s[2])+1)+s[3:],s[0]+"?"*(len(s)-1)]]
no += [(38,s,w),(40,s,w),(21,g,e),(39,s,w.replace("W","E"))]
if len(no)!=len(set(no)) or len(no)<25:
    raise ValueError("repeated or missing controls")
root = Path(argv[1])
root.joinpath("cases").write_text("".join(f"{n}\n{x}\n{p}\n" for n,x,p in yes+no),encoding="ascii")
root.joinpath("expect").write_text("ACCEPT\n"*len(yes)+"REJECT\n"*len(no),encoding="ascii")
print(f"{len(yes)} valid baselines, {len(no)} distinct negative controls")
