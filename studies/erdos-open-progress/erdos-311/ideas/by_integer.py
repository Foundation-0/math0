"""Audit using a common integer denominator, forward transitions and equality tests."""
from pathlib import Path
import sys
import json

def stop(message):
    raise ValueError(message)

def ensure(ok, tag):
    if not ok:
        stop(tag)

def unique(kv):
    v = dict(kv)
    ensure(len(v)==len(kv), "duplicate")
    return v

def run():
    cert = json.loads(Path(sys.argv[1]).read_bytes(),object_pairs_hook=unique,
                      parse_float=stop,parse_constant=stop)
    ensure(type(cert) is dict and set(cert)=={"ratio","test_rate","total","support","sixths","next"}, "header")
    ensure(cert["ratio"]==[215217015056249937,200000000000000000], "q")
    ensure(cert["test_rate"]==[8127213450919989,10**16], "c")
    a,b = cert["ratio"]
    c,d = cert["test_rate"]
    mass = cert["total"]
    rows = cert["support"]
    ensure(type(mass) is int and mass>0, "total")
    ensure(type(rows) is list and len(rows)==7, "row count")
    ensure(40*a>43*b and 1000*a<1077*b, "window")
    ensure(2*c*(a+2*b)<5*d*b, "pair bound")
    cuts = [6*b**15,2*a**15,3*a**10*b**5,6*a*b**14]
    ensure(all(x<y for x,y in zip(cuts,cuts[1:])), "cut order")
    ensure(a**9<2*b**9 and 2*b**10<a**10, "first switch")
    ensure(a**14<3*b**14 and 3*b**15<a**15, "second switch")
    groups = {(9,14):0, (9,15):0, (10,15):0}
    choices = {0}
    for cofactor in (1,2,3):
        choices |= {v+6//cofactor for v in choices}
    digits = cert["sixths"]
    ensure(type(digits) is list and all(type(n) is int for n in digits), "digit types")
    ensure(len(choices)==8 and digits==sorted(choices), "cofactor alphabet")
    ensure({3*n for n in range(4)}<=choices and max(choices)*2<=22, "sixths scaling")
    table = cert["next"]
    ensure(type(table) is list and len(table)==8, "transition height")
    for y,row in zip(digits,table):
        ensure(type(row) is list and len(row)==8, "transition width")
        for z,x in zip(digits,row):
            forbidden = {0,y,z,y+z,y-z,z-y}
            options = choices-forbidden
            ensure(len(options)>=2 and type(x) is int and x==min(options), "unsafe continuation")
    count = first = second = 0
    totals = [0]*6
    for item in rows:
        ensure(type(item) is list and len(item)==3,"row fields")
        i,word,m = item
        ensure(type(m) is int and m>0 and i in (9,10),"bad mass or length")
        ensure(type(word) is str and len(word) in (i+5,i+6) and len(word)<=15,"word size")
        ensure(set(word[:i])<={"0","2"} and set(word[i:])<=set("0123"), "label")
        groups[i,len(word)] += m
        count += m
        first += m*b**i*a**(15-i)
        second += m*b**len(word)*a**(15-len(word))
        z = y = 0
        for k,digit in enumerate(word):
            x = int(digit)
            weight = m*(a-b)*a**(14-k)*b**k
            for j,cancel in enumerate((x==0, x==y, x==z, x==y+z, x+z==y, x+y==z)):
                if cancel:
                    totals[j] += weight
            z,y = y,x
    for x,y,g in zip(cuts,cuts[1:],groups.values()):
        ensure(g==(y-x)*10**21, "phase count")
    ensure(count==mass, "sum")
    scale = mass*a**15
    ensure(2*first==scale and 3*second==scale, "moments")
    for gain,age in zip(totals,(a*a,a*b,b*b,b*b,b*b,b*b)):
        slack = (scale-gain)*a*b*d - scale*c*age
        ensure(slack*10**18 > 17*scale*a*b*d, "insufficient slack")

if __name__=="__main__":
    try:
        run()
    except ValueError as e:
        print("REJECT",str(e),file=sys.stderr)
        sys.exit(1)
    print("PASS")
