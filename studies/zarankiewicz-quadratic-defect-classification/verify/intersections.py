"""Independent check using a bit string for each row. No imports from the other audit."""
import math
from pathlib import Path

base = Path(__file__).resolve().parent.parent
data = base.joinpath('data')


def require(condition):
    if not condition:
        raise ArithmeticError('inconsistent certificate')


def masks(file):
    return tuple(map(int, data.joinpath(file+'.txt').read_bytes().split()))


def subsets(v, s):
    word = (1 << s)-1
    while word < (1 << v):
        yield word
        bit = word & -word
        jump = word+bit
        word = jump | (((jump ^ word) >> 2)//bit)


def matrix(columns, v, s, index, size, edges, uniform=0):
    require(size == len(columns))
    bits = [0]*v
    for j, col in enumerate(columns):
        require(col >= 0 and col >> v == 0)
        if uniform:
            require(bin(col).count('1') == uniform)
        for i in range(v):
            bits[i] |= ((col >> i) & 1) << j
    require(sum(r.bit_count() for r in bits) == edges)
    if uniform:
        require(len(frozenset(columns)) == size)
    count = 0
    for word in subsets(v,s):
        count += 1
        meet = (1 << size)-1
        while word:
            row = word.bit_length()-1
            meet &= bits[row]
            word ^= 1 << row
        require(meet.bit_count() == index if uniform else meet.bit_count() <= index)
    require(count == math.comb(v,s))
    return count


def finite():
    require(matrix(masks('octads'),24,5,1,759,6072,8) == 42504)
    require(matrix(masks('witt'),12,5,1,132,792,6) == 792)
    matrix(masks('derived'),11,4,1,66,330,5)
    require(set(masks('derived')) == {a//2 for a in masks('witt') if a%2})
    for v,n in [(8,14),(16,140)]:
        blocks = masks('sqs'+str(v))
        matrix(blocks,v,3,1,n,n*4,4)
        for word in blocks:
            x = 0
            for i in range(v):
                if (word >> i) % 2:
                    x ^= i
            require(x == 0)
    B = masks('biplane')
    matrix(B,16,2,2,16,96,6)
    require(max((a & b).bit_count() for a in B for b in B if a != b) == 2)
    matrix(masks('quad'),10,3,1,30,120,4)
    matrix(masks('quad')[:28],10,3,1,28,112)
    matrix(masks('pent'),10,3,3,36,180,5)
    for l in range(1,4):
        w = masks('three')[:l*30]
        matrix(w,10,3,l,l*30,l*120,4)
        matrix(tuple(i for i in subsets(10,4) if i not in w),10,3,7-l,210-l*30,840-l*120,4)
    matrix(tuple(subsets(10,4)),10,3,7,210,840,4)
    matrix(masks('early'),10,3,1,25,100)
    matrix(masks('seed'),10,3,4,52,252)
    matrix(masks('secondSeed'),10,3,5,64,311)
    matrix(masks('endpoint'),10,3,3,37,182)
    code = base.joinpath('lean','Defect','Blocks.lean').read_text()
    for label in ('witt','early','seed','secondSeed','sqs8','sqs16','quad','pent','endpoint'):
        part = code.split('def '+label+' : L := [')[1].partition(']')[0]
        require(tuple(map(int,part.split(','))) == masks(label))


def cuts():
    # Back out the maximum permitted column weight from ordered incidences.
    for k in range(161):
        pairs = k*(k-1)
        triples = pairs*(k-2)
        require((1560+5*triples+12*pairs*(max(k-2,0)//3))//420 >= k)
        if k < 11:
            slack = triples+120-36*k
            require(slack >= 0 and (slack == 0) == (4 <= k <= 5))
            require(slack == 0 or slack >= 18)
            if k == 6:
                require(slack == 24)
            a = (k-1)*(k-2) if k else 0
            link = a+(k==6)
            link -= link%3
            for j, coefficient, factor, offset, slope in ((1,5,13,1640,440),(2,2,7,940,268)):
                credit = k*coefficient*link+factor*pairs*(max(0,j*(k-2))//3)
                require((offset+credit)//slope >= k)
        if k <= 12:
            require(6+triples*(k-3)*(max(k-4,0)//3)//840 >= k)
    # Split at a largest column. Use ordered mixed triples.
    for width in range(6,11):
        y = 10-width
        require(12*width+3*y*(y-1)*width+y*(y-1)*(y-2) <= 312)
    for b in range(1024):
        k = b.bit_count()
        i = (b & 31).bit_count()
        j = k-i
        if i <= 2 and (i or j < 4):
            debt = j*(j-1)*i + i*(i-1)*(j//2)
            require(debt >= 6*k-18)
            require(9*debt+j*(j-1)*(j-2) >= 78*k-258)
        if i <= 2:
            t = (b & 480).bit_count()
            u = b >> 9
            if t <= 2:
                price = t*(t-1)*(i//2)+i*t*u
                require(price >= max(2*k-6,4*k-14))
        for width in range(6,11):
            x = (b & ((1 << width)-1)).bit_count()
            y = k-x
            if x <= 2:
                require(y*(y-1)*(3*x+y-2) >= 12*k-36)
    for a in range(11):
        d = max(0,a-1)
        charge = d*(d-1)
        require(a*(charge-charge%6) >= 36*a-120+2*(a not in {4,5}))
        if a < 6:
            require(22*a-80 <= {4:8,5:30}.get(a,0))
        if a > 6:
            require(a*(a-1)*(a-2)+120-36*a > 48)
    for t in range(25):
        l = 2+3*t
        for y in range(6*l+1):
            x = min(12*l-2*y,(9*(10+16*t)-8*y)//3)
            require(x < 0 or 6*y+2*x <= 66+108*t)
        require(22*(12+60*l)-80*(4+12*l) > 10*(66+108*t))
        require(6*9 < 2*(4*6+6))
    # Triple deficits at the conjectured score and one above it.
    for u in range(4):
        for z in range(4):
            D = 8-4*z-3*u
            if D < 0:
                continue
            X = 8+z-2*u
            if z > 1:
                require(D == 0 and u == 0 and z == 2)
            elif u:
                require(6*X < 90-2*(3*D+15*z+3*u))
            elif z:
                require(z == 1 and D*3 == 12 and X*6 < 60)
            else:
                require(60-3*D > 4*X)
    for l in (2,5,8,11):
        for a in range(4*l+1):
            for b in range(8*l//3+1):
                h = 8*l-2*a-3*b
                if h >= 0:
                    require(a+2*h >= 2)
                    if h == 0:
                        require(a >= 2)
    for D in range(9):
        for a in range(33):
            if 18 <= 3*a+4*D and (3*a+D)%6 == 0:
                require(a >= 6-D)
    for b in range(8,13):
        require(b-6+4*2+2*2 <= 19)
    require(3*3 > 8 and 4*3-3 > 8 and 11*3 < 4*9 and 12*8 < 5*20)
    for i in range(4):
        c = 78+5*i
        n = 132-c
        require(c%5 == 3 and 7*c <= 5*132)
        require((n*30+2*c)//5-1 == 354-28*i)
        require(354-28*i-(6*n+11880*2//840) == 2*i+2)
        require(354-28*i-6*n-19 == 11+2*i)


def large():
    for v in (4**r for r in range(2,65)):
        lines = v*(v-1)//12
        triples = 2*lines*(v-2)
        T = triples//4
        c = (3*T)//5
        c -= (c+1)%3
        n = T-c
        require(5*c <= 3*T < 5*(c+3) and c%3 == 2)
        pred = 4*n+(2*c-1)//3-1
        d = 10*n-triples
        require(d in (4,10,16,22,28))
        numerator = 48*lines-8*d-280
        gap = (numerator+209)//210
        require(gap*210 > 48*lines-520 and gap*128 >= v*v)
        bound = pred-gap
        require(bound == (1560*n+30*triples+12*v*(v-1)*((v-2)//3))//420)
        if v < 256:
            require((v,n,bound) in ((16,57,279),(64,4168,20761)))
            continue
        raw = lines+(triples-4*lines)//10
        q,r = divmod(raw-n,896)
        require(q <= (v//32)*(v//256))
        require((triples-4*lines)%10 == 0 and (v-1)*(v-4)%12 == 0)
        require((v-10)%3 == 0 and (v-4)%3 == 0 and (2*45)%6 == 0)
        require(20*6 == 120 and 16*15 == 240)
        require(5*raw-lines-104*32*q-6*r >= bound-3000)
    for t in range(5,30,2):
        m = t+1+3*math.factorial(t+1)
        for j in range(t):
            require(math.comb(m-j,t-j)%(t+1-j) == 0)
        require((m-t+1)%3 == 2)
        top = math.comb(t+2,t-1)
        require(math.comb(t+2,t-2) >= top)
        v = math.comb(m,t)//(t+1)
        c = v*t//(t+2)
        c -= (c-(t+1)//2)%t
        n = v-c
        p = (t+1)*n+2*c//t-1
        w = math.comb(m,t-1)
        upper = (t+1)*n+w*((m-t+1)//3)//top
        require(3*top*(p-upper+5) >= 2*w)


def tables():
    witnesses = {}
    more = {}
    for file,dest in [('bases',witnesses),('lower',more)]:
        for row in data.joinpath(file+'.txt').read_bytes().splitlines():
            l,q,*cols = map(int,row.split())
            require((l,q) not in dest)
            dest[l,q] = tuple(cols)
    # Close under appending either layer, then test each resulting matrix.
    for layer in range(1,9):
        for q in range(6*layer):
            key = (layer,q)
            if key in witnesses:
                w = witnesses[key]
                n = 30*layer-3*q-2
                matrix(w,10,3,layer,n,n*4+q*2)
                witnesses.setdefault((layer+1,q),w+masks("quad"))
                witnesses.setdefault((layer+3,q+18),w+masks("pent"))
    lines = data.joinpath('grid.tsv').read_text().splitlines()
    require(len(lines) == 217)
    wins,losses,open_cases = 0,0,[]
    for l in range(1,9):
        for c in range(2,18*l,3):
            n = 30*l-c
            p = 4*n+(2*c)//3-1
            q = (c-2)//3
            row = lines[1+3*l*(l-1)+q].split('\t')
            require(list(map(int,row[:4])) == [l,c,n,p])
            actual,low,high = row[4],int(row[5]),int(row[6])
            if (l,q) in witnesses:
                wins += 1
                require(actual == 'exact' and low == p == high)
                continue
            matrix(more.pop((l,q)),10,3,l,n,low)
            bound = p
            if l == 1:
                bound = max(n*4,min(3*n+25,max(3*n+23,(484+86*n)//26,(28+7*n)//2)))
            if c == 18*l-1:
                if l%3:
                    bound = min(bound,(1640*n+3600*l+1170*(8*l//3))//440,
                                (940*n+1440*l+630*(16*l//3))//268)
            if c == 18*l-4 and l%3 == 2:
                bound = p-1
            require(high == bound and low <= high <= p)
            if bound < p:
                require(actual == 'failure')
                losses += 1
            else:
                require(actual == 'open')
                open_cases.append((l,c))
    require(not more and (wins,losses,open_cases) == (202,13,[(2,29)]))


def mutations():
    tests = 0
    for name, v, s in [('early',10,3),('witt',12,5),('octads',24,5)]:
        w = masks(name)
        n = len(w)
        e = sum(i.bit_count() for i in w)
        for corrupt in [w[1:],w[:-1]+(w[0],),w[:-1]+(w[-1] | (1 << v),),w+(-1,)]:
            try:
                matrix(corrupt,v,s,1,n,e)
            except ArithmeticError:
                tests += 1
            else:
                raise RuntimeError('invalid matrix passed')
    require(tests == 12)


if __name__ == '__main__':
    finite()
    cuts()
    large()
    tables()
    mutations()
    print('intersections OK. 202 equalities, 13 exclusions, one open case, 12 mutations rejected')
