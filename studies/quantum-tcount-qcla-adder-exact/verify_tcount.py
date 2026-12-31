from hashlib import sha256
from itertools import combinations
from collections import Counter
import re
def check(ok):
    if not ok: raise ValueError("certificate mismatch")
def sha(s): return sha256(s.encode()).hexdigest()
lib="""OPENQASM 2.0;
include "qelib1.inc";
gate mix a,b,z { cx a,z; cx b,z; cx z,a; cx z,b; }
gate unmix a,b,z { cx z,b; cx z,a; cx b,z; cx a,z; }
gate neg a,b,z { tdg a; tdg b; t z; }
gate pos a,b,z { t a; t b; tdg z; }
gate low a,b,z { mix a,b,z; neg a,b,z; unmix a,b,z; }
gate mid a,b,c,d,z { mix a,b,z; mix c,d,b; tdg a; neg c,d,b; t z; unmix c,d,b; unmix a,b,z; }
gate tail a,b { cx a,b; tdg b; cx a,b; }
gate fan a,b,z { h z; low a,b,z; t a; t b; t z; tail a,b; h z; }
gate duo a,b,c,d,z { h z; mid a,b,c,d,z; mix c,d,a; pos c,d,a; t b; t z; unmix c,d,a; tail a,b; h z; }
gate tri a,b,c,d,e,f,z { h z; mix a,b,z; mix c,d,b; mix e,f,a; neg c,d,b; neg e,f,a; t z; unmix e,f,a; unmix c,d,b; unmix a,b,z; mix c,d,a; mix e,f,b; pos c,d,a; pos e,f,b; t z; unmix e,f,b; unmix c,d,a; tail a,b; h z; }
gate rel a,b,z { h z; low a,b,z; t z; h z; }
gate pair a,b,c,d,z { h z; mid a,b,c,d,z; t z; h z; }
gate back a,b,z { h z; tdg z; mix a,b,z; pos a,b,z; unmix a,b,z; h z; }
gate undo a,b,c,d,z { h z; tdg z; mix a,b,z; mix c,d,b; t a; pos c,d,b; tdg z; unmix c,d,b; unmix a,b,z; h z; }
"""
src=["2 5 8 9 c f g j k n o r u v y 012 345 679 abc deg hik lmo pqr stv wxy 34 67 ab de hi lm pq st wx 7b8 eif mqn txu 2 8 9 f g n o u v 245 9bc gik oqr vxy fnj 5 j k 58c knr c k cjr cfk r k 9 g o v j 579 ceg kmo rtv ruy fnj 8 f n u 7b8 eif mqn txu 9 g o v y j 8 f n u 1z 42 75 b9 ec ig mk qo tr xu 0z 34 67 ab de hi lm pq st wx",
     "!0 !3 !6 !a !d !h !l 2 5 8 9 c f g j k n 012 345 679 abc deg hik lmn 34 67 ab de hi lm 7b8 eif 2 8 9 f g j fmj 245 9bc gik 5 j k 58c kmn c cjn c j k 58c 9bc gik fmj 5 245 2 8 9 f g 7b8 eif 34 67 ab de hi lm 012 345 679 abc deg hik 2 5 8 9 c f g j k n !0 !3 !6 !a !d !h !l !n",
     "!4 4 034 234 4 34 4 124 4 24 4 014 4 14 04"]
program=["""qreg q[36];
cx q[0],q[1]; cx q[0],q[2]; fan q[0],q[1],q[2]; cx q[3],q[4]; cx q[3],q[5];
cx q[2],q[3]; fan q[3],q[4],q[5]; cx q[2],q[3]; cx q[6],q[7]; cx q[6],q[9];
cx q[5],q[6]; fan q[6],q[7],q[9]; cx q[5],q[6]; cx q[10],q[11]; cx q[10],q[12];
cx q[9],q[10]; duo q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10]; cx q[13],q[14]; cx q[13],q[16];
cx q[12],q[13]; fan q[13],q[14],q[16]; cx q[12],q[13]; cx q[17],q[18]; cx q[17],q[20];
cx q[16],q[17]; duo q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17]; cx q[21],q[22]; cx q[21],q[24];
cx q[20],q[21]; fan q[21],q[22],q[24]; cx q[20],q[21]; cx q[25],q[26]; cx q[25],q[27];
cx q[24],q[25]; tri q[25],q[26],q[20],q[23],q[12],q[19],q[27]; cx q[24],q[25]; cx q[28],q[29]; cx q[28],q[31];
cx q[27],q[28]; fan q[28],q[29],q[31]; cx q[27],q[28]; cx q[32],q[33]; cx q[32],q[34];
cx q[31],q[32]; duo q[32],q[33],q[27],q[30],q[34]; cx q[31],q[32]; cx q[1],q[35]; cx q[4],q[2];
cx q[7],q[5]; cx q[11],q[9]; cx q[14],q[12]; cx q[18],q[16]; cx q[22],q[20];
cx q[26],q[24]; cx q[29],q[27]; cx q[33],q[30]; cx q[0],q[1]; cx q[3],q[4];
cx q[6],q[7]; cx q[10],q[11]; cx q[13],q[14]; cx q[17],q[18]; cx q[21],q[22];
cx q[25],q[26]; cx q[28],q[29]; cx q[32],q[33];
""","""qreg q[24];
h q[19];
x q[0]; x q[3]; x q[6]; x q[10]; x q[13];
x q[17]; x q[21]; cx q[0],q[1]; cx q[0],q[2]; rel q[0],q[1],q[2];
cx q[3],q[4]; cx q[3],q[5]; cx q[2],q[3]; rel q[3],q[4],q[5]; cx q[2],q[3];
cx q[6],q[7]; cx q[6],q[9]; cx q[5],q[6]; rel q[6],q[7],q[9]; cx q[5],q[6];
cx q[10],q[11]; cx q[10],q[12]; cx q[9],q[10]; pair q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10];
cx q[13],q[14]; cx q[13],q[16]; cx q[12],q[13]; rel q[13],q[14],q[16]; cx q[12],q[13];
cx q[17],q[18]; cx q[17],q[20]; cx q[16],q[17]; pair q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17];
cx q[21],q[22]; cx q[21],q[23]; cx q[20],q[21]; duo q[21],q[22],q[12],q[19],q[23]; cx q[20],q[21];
cx q[21],q[22]; cx q[16],q[17]; undo q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17]; cx q[17],q[20];
cx q[17],q[18]; cx q[12],q[13]; back q[13],q[14],q[16]; cx q[12],q[13]; cx q[13],q[16];
cx q[13],q[14]; cx q[9],q[10]; undo q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10]; cx q[10],q[12];
cx q[10],q[11]; cx q[5],q[6]; back q[6],q[7],q[9]; cx q[5],q[6]; cx q[6],q[9];
cx q[6],q[7]; cx q[2],q[3]; back q[3],q[4],q[5]; cx q[2],q[3]; cx q[3],q[5];
cx q[3],q[4]; back q[0],q[1],q[2]; cx q[0],q[2]; cx q[0],q[1]; x q[0];
x q[3]; x q[6]; x q[10]; x q[13]; x q[17];
x q[21]; x q[23];
""","""qreg q[5];
x q[4]; cx q[2],q[0]; cx q[3],q[1]; fan q[0],q[1],q[4]; cx q[0],q[4];
cx q[1],q[4]; cx q[3],q[1]; cx q[2],q[0];
"""]
def calls(s):
    a=s.strip().split(';')
    check(a.pop()=='')
    for l in a:
        g,w=l.split()
        yield g,w.split(',')

def parse(L):
    head='OPENQASM 2.0;\ninclude "qelib1.inc";\n'
    check(L.startswith(head))
    d={}
    for line in L[len(head):].splitlines():
        h,b=line.split('{')
        gate,k,w=h.split()
        check(gate=='gate' and b.endswith('}') and k not in d)
        names=w.split(',')
        flat=[]
        for g,v in calls(b[:-1]):
            q=[names.index(x) for x in v]
            if g in d:
                ar,sub=d[g]
                check(ar==len(q))
                flat.extend((op,[q[i] for i in a]) for op,a in sub)
            else:
                check(g in ['t','tdg','cx','h'] and len(q)==1+(g=='cx'))
                flat.append((g,q))
        d[k]=len(names),flat
    return d

def poly(masks):
    c=Counter()
    for a in masks:
        bits=[1<<i for i in range(abs(a).bit_length()) if abs(a)>>i&1]
        for j in (1,2,3):
            for I in combinations(bits,j):
                c[sum(I)]+=(-2)**(j-1)*(1 if a>0 else -1)
    return {i:x%8 for i,x in c.items() if x%8}

cols={'fan':[-6,-5,7,1,2,4,-3],
      'duo':[-18,-25,-21,29,19,9,5,-13,2,16,-3],
      'tri':[-73,-69,77,-98,-82,114,67,9,5,-13,34,18,-50,64,-3],
      'rel':[-6,-5,7,4],'pair':[-18,-25,-21,29,19,16]}
for g,h in [('back','rel'),('undo','pair')]:
    cols[g]=[-cols[h][-1]]+[-x for x in cols[h][:-1]]
def block(g,d):
    n,ops=d[g]
    z=n-1
    check(ops[0]==ops[-1]==('h',[z]))
    v=[1<<i for i in range(n)]
    m=[]
    for op,q in ops[1:-1]:
        if op=='cx': v[q[1]]^=v[q[0]]
        else:
            check(op in ('t','tdg'))
            m.append(v[q[0]]*(1 if op=='t' else -1))
    check(v==[1<<i for i in range(n)] and m==cols[g])
    p=poly(m)
    t=1<<z
    check({a:b for a,b in p.items() if a&t}==
          {t|(3<<j):4 for j in range(0,z,2)})
    if g in ('fan','duo','tri'): check(all(a&t for a in p))
    for x,r in enumerate(simulate(n,ops)):
        f=sum((x>>j&3)==3 for j in range(0,z,2))%2
        e=sum(b for a,b in p.items() if not a&t and x&a==a)%8
        check(r=={(x^(t*f),e%4):1 if e<4 else -1})
    return p

def raw(s):
    for u in s.split():
        q=[int(x,36) for x in u.lstrip('!')]
        yield 'x' if u.startswith('!') else ['','h','cx','ccz'][len(q)],q
def start(n): return [frozenset([1<<i]) for i in range(n)]
def step(v,q):
    for i in range(0,len(q)-1,2):
        r=set()
        for a in v[q[i]]:
            for b in v[q[i+1]]: r^={a|b}
        v[q[-1]]^=r
def reference(n,s):
    v=start(n)
    frame=set()
    for g,q in raw(s):
        check(max(q)<n and len(q)==len(set(q)))
        z=q[-1]
        if g=='h': frame^={z}
        elif g=='ccz':
            check(frame.intersection(q)=={z})
            step(v,q)
        else:
            check(not frame.intersection(q))
            v[z]^={0} if g=='x' else v[q[0]]
    check(not frame)
    return v
def simulate(n,ops):
    # Integer numerators in Z[w]/(w^4+1), denominator sqrt(2)^h
    out=[]
    h=sum(g=='h' for g,q in ops)
    check(h%2==0)
    for x in range(1<<n):
        r={(x,0):1}
        for g,q in ops:
            t=1<<q[-1]
            a=Counter()
            for (y,p),c in r.items():
                if g=='h':
                    a[y&~t,p]+=c
                    a[y|t,p]+=(-c if y&t else c)
                elif g in ('t','tdg'):
                    j=(p+((1 if g=='t' else -1) if y&t else 0))%8
                    a[y,j%4]+=c if j<4 else -c
                elif g=='ccz': a[y,p]+=(-c if all(y>>i&1 for i in q) else c)
                else: a[y^(t if g=='x' or y>>q[0]&1 else 0),p]+=c
            r={k:c for k,c in a.items() if c}
        check(all(c%(1<<(h//2))==0 for c in r.values()))
        out.append({k:c//(1<<(h//2)) for k,c in r.items()})
    return out

def verify(n,s,Q,cost,L=lib):
    d=parse(L)
    pp={k:block(k,d) for k in cols}
    v=start(n)
    phase=Counter()
    ops=[]
    head,body=Q.split(';',1)
    check(head=='qreg q[%d]'%n)
    if n==24:
        first,body=body.split(';',1)
        check(first.strip()=='h q[19]')
        s='j '+s
    for g,w in calls(body):
        q=[int(re.fullmatch(r'q\[(\d+)\]',x)[1]) for x in w]
        check(max(q)<n and len(set(q))==len(q))
        if g in ('x','cx'):
            check(len(q)==1+(g=='cx'))
            v[q[-1]]^={0} if g=='x' else v[q[0]]
            ops.append((g,q))
        else:
            check(len(q)==d[g][0])
            for a,b in pp[g].items():
                if not a>>(len(q)-1):
                    key=tuple(v[j] for i,j in enumerate(q) if a>>i&1)
                    phase[key]+=b
            step(v,q)
            ops.extend((op,[q[i] for i in t]) for op,t in d[g][1])
    check(all(b%8==0 for b in phase.values()))
    check(v==reference(n,s))
    check(sum(g in ('t','tdg') for g,q in ops)==cost)
    if n<=12: check(simulate(n,ops)==simulate(n,list(raw(s))))
    depth=[0]*n
    for g,q in ops:
        t=max(depth[i] for i in q)+(g in ('t','tdg'))
        for i in q:depth[i]=t
    return sum(g=='cx' for g,q in ops),max(depth),sum(map(len,v))
def rank(V):
    d={}
    for a in V:
        while a:
            j=a.bit_length()
            if j not in d:
                d[j]=a
                break
            a^=d[j]
    return len(d)

def bounds():
    for m in (4,5,6,7):
        c=Counter()
        goal={}
        for i in range(m):
            A=[1<<i,1<<((i+1)%m),1<<(m+i)]
            goal[sum(A)]=4
            y=2^(((1<<i)-1)<<m if i<m-1 else 0)
            for j in range(8):
                a=y^sum(b for k,b in enumerate(A) if j>>k&1)
                c[a]+=(-1)**(j.bit_count()+(i==m-1))
        S=[a*b for a,b in c.items() if a*b]
        check(max(map(abs,c.values()))==1 and len(S)==4*m+3 and poly(S)==goal)
    levels=[[998,703,972,1015,450,767,1022,909],
            [1023,87,1017,920,626,1020,351,1019],
            [229,175,511,383,825,787,559]]
    V=sum(levels,[])
    check(all(rank(L)==len(L) for L in levels))
    def contract(x):
        R=[0]*10
        for v in V:
            if (x&v).bit_count()%2:
                for j in range(10):
                    if v>>j&1:R[j]^=v
        return rank(R)
    check(all(sum((v>>i&1)*(v>>j&1) for v in V)%2==0
              for i in range(10) for j in range(10)))
    check(Counter(map(contract,range(1,1024)))=={4:15,6:360,8:648})
    print("cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK")

def main():
    for i,(n,t) in enumerate([(36,90),(24,67),(5,7)]):
        cx,dep,size=verify(n,src[i],program[i],t)
        print(n,t,cx,dep,size,sha(lib+program[i]))
    bounds()
    bad=[(36,src[0],program[0].replace("q[33],q[30]","q[33],q[31]"),90),
         (24,src[1],program[1].replace("h q[19];",""),67),
         (24,src[1],program[1].replace("back ","rel "),67),
         (5,src[2],program[2],7,lib.replace("tdg a;","t a;",1)),
         (5,src[2],program[2],7,lib.replace("cx z,b;","cx a,b;",1))]
    for args in bad:
        try:verify(*args)
        except ValueError:continue
        raise RuntimeError("accepted corruption")
    print("5/5 corruptions rejected | 32x32 OK | PASS")
if __name__=="__main__":main()
