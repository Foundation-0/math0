"""Expand each selected orbit word into a full ternary matrix, one JSON per tuple."""
import json
from pathlib import Path

out=Path('../results/weighing_butson')
flip=str.maketrans('+-','-+')

def emit(n,w,matrix,source,verdict):
    d=dict(kind='W',n=n,w=w,matrix=matrix,source=source,verdict=verdict)
    (out/f'W{n}_{w}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')

def gs(p,r,words):
    # Group coordinates x+p*y+p²*z. The reversal sends j to -j.
    m=p*p*r
    def shift(i,j,u,v):
        x=(u*(i%p)+v*(j%p))%p
        y=(u*(i//p%p)+v*(j//p%p))%p
        z=(u*(i//(p*p))+v*(j//(p*p)))%r
        return x+p*(y+p*z)
    # A, BR, CR, DR and B^t R, C^t R, D^t R
    blocks={}
    for h,(s,u,v) in enumerate([(0,-1,1),(1,-1,-1),(2,-1,-1),(3,-1,-1),
                                 (1,1,1),(2,1,1),(3,1,1)],1):
        b=[''.join(words[s][shift(i,j,u,v)] for j in range(m)) for i in range(m)]
        blocks[h]=b
        blocks[-h]=[row.translate(flip) for row in b]
    pattern=((1,2,3,4),(-2,1,7,-6),(-3,-7,1,5),(-4,6,-5,1))
    return [''.join(blocks[h][i] for h in spec) for spec in pattern for i in range(m)]

def circulants(words):
    a=words[0]
    m=len(a)
    if len(words)==1:
        return [a[-i:]+a[:-i] for i in range(m)]
    b=words[1]
    return [a[-i:]+a[:-i]+b[-i:]+b[:-i] for i in range(m)]+[
        ''.join(b[(i-j)%m] for j in range(m)).translate(flip)+
        ''.join(a[(i-j)%m] for j in range(m)) for i in range(m)]

def octonion(words):
    # Standard eight-square identity. A negative block number negates the block.
    design=((1,2,3,4,5,6,7,8),(-2,1,4,-3,6,-5,-8,7),
            (-3,-4,1,2,7,8,-5,-6),(-4,3,-2,1,8,-7,6,-5),
            (-5,-6,-7,-8,1,2,3,4),(-6,5,-8,7,-2,1,-4,3),
            (-7,8,5,-6,-3,4,1,-2),(-8,-7,6,5,-4,-3,2,1))
    # Check the symbolic design before substituting circulants.
    for i,u in enumerate(design):
        for v in design[:i]:
            coeff={}
            for x,y in zip(u,v):
                key=tuple(sorted([abs(x),abs(y)]))
                coeff[key]=coeff.get(key,0)+(1 if x*y>0 else -1)
            if any(coeff.values()): raise ValueError((i,u,v,coeff))
    blocks={i+1:circulants([r]) for i,r in enumerate(words)}
    blocks.update({-i:[r.translate(flip) for r in rows] for i,rows in blocks.items()})
    return [''.join(blocks[h][i] for h in line) for line in design for i in range(23)]

def main():
    for name in ('oct','oct2'):
        for idx,line in enumerate(Path(name+'.txt').read_text().splitlines(),1):
            m,w,*words=line.split()
            if int(w) in (95,111,127,143,159):
                emit(184,int(w),octonion(words),f'designs/{name}.txt:{idx}','N0' if int(w)==111 else 'N1')

    two_sq={x*x+y*y for x in range(15) for y in range(15)}
    for name in ['hits','dense','extra','final']:
        for idx,line in enumerate(Path(name+'.txt').read_text().splitlines(),1):
            p,r,w,*words=line.split()
            p,r,w=map(int,(p,r,w))
            n=4*p*p*r
            if n in (180,196) and w not in two_sq:
                verdict='N0'
            elif n==200 and w in (101,113,125,145,149):
                verdict='N0'
            else:
                continue
            emit(n,w,gs(p,r,words),f'designs/{name}.txt:{idx}',verdict)
    for idx,line in enumerate(Path('two.txt').read_text().splitlines(),1):
        n,w,*words=line.split()
        n,w=int(n),int(w)
        if n%2 or (n,w) in ((58,37),(70,45),(74,65),(38,37),(30,29),(26,25),(50,49),(82,81)):
            emit(n,w,circulants(words),f'designs/two.txt:{idx}','N0')
if __name__=='__main__':
    main()
