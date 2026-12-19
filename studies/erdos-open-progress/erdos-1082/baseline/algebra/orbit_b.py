"""Quadratic finite field oracle via exhaustive inverse square tables."""


def factors(a):
    d = 2
    while d*d <= a:
        if a % d == 0:
            yield d
        while a % d == 0:
            a //= d
        d += 1
    if a > 1:
        yield a


def verify(m,offset):
    if type(m) is not int or type(offset) is not int or not 2<=m<=88 or offset not in {0,1}:
        raise ValueError('unsupported orbit')
    for k in range(80000//m, 80000//m+500):
        p = 2*m*k+1
        if next(factors(p)) == p:
            break
    else:
        raise ArithmeticError(m)
    divs = list(factors(p-1))
    g = next(a for a in range(2,p) if all(pow(a,(p-1)//d,p) != 1 for d in divs))
    w = pow(g,k,p)
    chords = set()
    angles = set()
    for j in range(m):
        a = pow(w,2*j,p)
        chords.add((2-a-pow(a,-1,p))%p)
        b = a if offset == 0 else (a*w)%p
        angles.add((b+pow(b,-1,p))%p)
    chords.remove(0)
    if len(chords) != m//2 or len(angles)!=m-m//2+int(m%2==0 and offset==0):
        raise ArithmeticError('trace collision')
    square = {i*i%p:i for i in range(p//2+1)}
    candidates = set()
    for b in angles:
        middle = b*pow(2,-1,p)%p
        for c in chords:
            norm = (middle*middle+c-1)%p
            if norm in square:
                delta = square[norm]
                candidates.update([((middle+delta)%p,0),((middle-delta)%p,0)])
            else:
                ordinate = square[norm*pow(g,-1,p)%p]
                candidates.update([(middle,ordinate),(middle,p-ordinate)])
    candidates.difference_update(((0,0),(1,0),(p-1,0)))
    first = {(t,0) for t in chords}
    for x,y in candidates:
        a,b = (x*x+g*y*y)%p, 2*x*y%p
        cross = {((1+a-x*u)%p,(b-y*u)%p) for u in angles}
        both = first | cross
        if len(both)<3*m//4 or len(both | {((a*c)%p,(b*c)%p) for c in chords})<m:
            raise ArithmeticError((m,offset,p,x,y,len(both)))
    return len(candidates)


if __name__=='__main__':
    for m in range(2,89):
        for e in (0,1):
            print(m,e,verify(m,e))
