"""Audit with normalized probabilities and reverse polynomial evaluation."""
from fractions import Fraction as Q
from itertools import product
import json
import sys

class Invalid(Exception):
    pass

def reject(_):
    raise Invalid

def read_object(pairs):
    table = {}
    for name,data in pairs:
        if name in table:
            raise Invalid
        table[name] = data
    return table

def prove(test):
    if not test:
        raise Invalid

def decode(words,denominator):
    prove(type(words) is list and len(words)==7)
    for line in words:
        prove(type(line) is list and len(line)==3)
        switch,s,numer = line
        prove(type(switch) is int and type(numer) is int and isinstance(s,str))
        prove(0<numer<=denominator)
        prove((switch,len(s)) in {(9,14),(9,15),(10,15)})
        padded = [0,0]
        for index,ch in enumerate(s):
            if ch not in ("02" if index<switch else "0123"):
                raise Invalid
            padded.append(int(ch))
        yield Q(numer,denominator),switch,padded

def audit(path):
    with open(path,encoding="utf8") as source:
        o = json.load(source,object_pairs_hook=read_object,
                      parse_float=reject,parse_constant=reject)
    prove(isinstance(o,dict) and sorted(o)==["next","ratio","sixths","support","test_rate","total"])
    for key in ["ratio","test_rate"]:
        prove(type(o[key]) is list and len(o[key])==2)
        prove(all(type(entry) is int and entry>0 for entry in o[key]))
    q,r = (Q(*o[key]) for key in ("ratio","test_rate"))
    prove(q==Q("1.076085075281249685") and r==Q("0.8127213450919989"))
    prove(Q(43,40)<q<Q(1077,1000) and r<Q(5,2)/(q+2))
    prove(type(o["total"]) is int and o["total"]>0)
    samples = list(decode(o["support"],o["total"]))
    prove(sum(p for p,_,_ in samples)==1)
    prove(sum(p/q**i for p,i,_ in samples)==Q(1,2))
    prove(sum(p/q**(len(s)-2) for p,_,s in samples)==Q(1,3))
    prove(o["total"]==6*(q.numerator-q.denominator)*q.denominator**14*10**21)
    for i,j in [(9,14),(9,15),(10,15)]:
        lo = max(1/q,q**(i-1)/2,q**(j-1)/3)
        hi = min(1,q**i/2,q**j/3)
        actual = sum(p for p,h,w in samples if (h,len(w)-2)==(i,j))
        prove(actual==(hi-lo)/(1-1/q) and actual>0)
    forms = [(1,), (1,-1), (1,0,-1), (1,-1,-1), (1,-1,1), (1,1,-1)]
    alphabet = sorted(sum(Q(bit,den) for den,bit in enumerate(bits,1))
                      for bits in product(range(2),repeat=3))
    digits = o["sixths"]
    prove(type(digits) is list and len(digits)==8 and all(type(k) is int for k in digits))
    prove([Q(k,6) for k in digits]==alphabet and len(set(alphabet))==8)
    prove(all(Q(k,2) in alphabet for k in range(4)))
    table = o["next"]
    prove(type(table) is list and len(table)==8)
    prove(all(type(r) is list and len(r)==8 and all(type(x) is int for x in r) for r in table))
    # Exhaust all triples in V_3 as rational numbers. Each entry must be the
    # least simultaneous nonroot. Bounding the cleared forms handles all p>22.
    first = {}
    for candidate in product(alphabet,repeat=3):
        evaluations = [6*sum(a*b for a,b in zip(coeff,candidate)) for coeff in forms]
        prove(all(v.denominator==1 and abs(v)<=22 for v in evaluations))
        if all(evaluations):
            x,y,z=candidate
            first.setdefault((y,z),x)
    prove(len(first)==64)
    for j,z in enumerate(alphabet):
        for i,y in enumerate(alphabet):
            prove(first[y,z]==Q(table[i][j],6))
    for coeff in forms:
        retained = Q(0)
        for probability,_,s in samples:
            value = Q(1)  # Every term after the last digit can retain a pole.
            for idx in range(len(s)-1,1,-1):
                label = sum(coeff[h]*s[idx-h] for h in range(len(coeff)))
                value = (value + (q-1)*int(bool(label)))/q
            retained += probability*value
        prove(retained-r*q**(2-len(coeff))>Q(17,10**18))

if __name__=="__main__":
    try:
        audit(sys.argv[1])
    except (Invalid,ValueError):
        print("REJECT invalid witness",file=sys.stderr)
        sys.exit(1)
    print("PASS")
