"""Independent entry construction, polynomial powers and Taylor enclosures."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb, isqrt, prod


def entry(name, i, j):
    if name == 'S32':
        return (-1)**((i & j).bit_count())
    if name == 'D11':
        return (-1)**((i//12)*(j//12))*entry('P11', i % 12, j % 12)
    k = int(name[1:])
    if name[0] == 'W':
        indices = ( (0,1,2,3), (1,0,3,2), (2,3,0,1), (3,2,1,0) )
        negative = {(1,0), (1,2), (2,0), (2,3), (3,0), (3,1)}
        r, s = i//k, j//k
        positives = {5: ({0}, {0}, {0,2,3}, {0,1,4}),
                     7: ({0}, {0,3,4}, {0,2,5}, {0,1,6})}
        sign = 1 if (i-j) % k in positives[k][indices[r][s]] else -1
        return -sign if (r, s) in negative else sign
    a, r = divmod(i, k+1)
    b, s = divmod(j, k+1)
    if r == s:
        return 1 if (a, b) == (0,0) else -1
    if not r:
        c = 1
    elif not s:
        c = -1 if k % 4 == 3 else 1
    else:
        c = 1 if pow(r-s, (k-1)//2, k) == 1 else -1
    return -c if a == b == 1 else c


def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def power_basis(row):
    # Real and imaginary parts at z=x+i sqrt(1-x^2), Horner order.
    real, imag = [row[-1]], []
    for c in reversed(row[:-1]):
        A, B = [c]+real, real[:]
        for i, y in enumerate(imag):
            A[i] -= y
            A[i+2] += y
            B[i+1] += y
        real, imag = A, B
    ans = multiply(real, real)
    for i, z in enumerate(multiply(imag, imag)):
        ans[i] += z
        ans[i+2] -= z
    if any(ans[len(row):]):
        raise AssertionError('degree cancellation failed')
    return ans[:len(row)]


def peak(row):
    n = len(row)
    d = n-1
    # On each subinterval the free variable runs from -1 to 1.
    change = [[comb(j,k) << (d-j) for j in range(k,n)] for k in range(n)]
    todo = [(power_basis(row), n)]
    best = 0
    while todo:
        coeff, den = todo.pop()
        if den.bit_length() > 3000:
            raise AssertionError('unresolved Taylor interval')
        best = max(best, (8192*coeff[0]+den)//(2*den))
        if 8192*(coeff[0]+sum(map(abs, coeff[1:]))) < (2*best+1)*den:
            continue
        left, right = [], []
        for k in range(n):
            terms = [a*b for a,b in zip(coeff[k:], change[k])]
            even, odd = sum(terms[::2]), sum(terms[1::2])
            left.append(even-odd)
            right.append(even+odd)
        if left[0] > right[0]:
            left, right = right, left
        todo.extend([(left, den << d), (right, den << d)])
    return best


def lower(n, fourth, sixth, peak_id):
    U = 1+isqrt((2*peak_id+1)*128)
    den = n**3
    b = U*U*(n*fourth)-1024**2*sixth
    a = U*U*den-1024**2*n*fourth
    m = max(1, isqrt((1024**2*b)//a))
    v, u = Fraction(U,1024), Fraction(m,1024)
    if not 0 < u < v:
        raise AssertionError('interpolation nodes')
    # Solve q(u^2)=1/u, q'(u^2)=-1/(2u^3), q(v^2)=1/v.
    c2 = (1/v-1/u+(v*v-u*u)/(2*u**3))/(v*v-u*u)**2
    c1 = -1/(2*u**3)-2*c2*u*u
    c0 = 1/u-u*u*(c1+c2*u*u)
    return (10000*(c0*den+c1*n*fourth+c2*sixth))//den


def inspect(name, n):
    matrix = [[entry(name, i, j) for j in range(n)] for i in range(n)]
    columns = list(zip(*matrix))
    for i, x in enumerate(columns):
        for j, y in enumerate(columns):
            if sum(a*b for a,b in zip(x,y)) != (n if i == j else 0):
                raise AssertionError(name)
    hist, edges = {}, set()
    for group in combinations(range(n),4):
        z = abs(sum(prod(col[i] for i in group) for col in columns))
        hist[z] = hist.get(z, 0)+1
        if n == 20 and z == 12:
            edges.add(frozenset(group))
    out = {'order': n, 'quad': hist, 'rows': [],
           'sha256': sha256(bytes((1-t)//2 for r in matrix for t in r)).hexdigest()}
    if n == 20:
        out['closure'] = sum(len(f & g) == 2 and ((f-g)|(g-f)) in edges
                             for f,g in combinations(edges, 2))
    for x in matrix:
        square = multiply(x,x)
        fourth = sum(c*c for c in square)
        sixth = sum(c*c for c in multiply(square,x))
        P = peak(x)
        row = [(fourth-n*n)//2, sixth, P, lower(n, fourth, sixth, P)]
        out['rows'].append(row)
    return out


if __name__ == '__main__':
    pairs = [('P19', 'W5'), ('P23', 'D11'), ('P13', 'W7'), ('P31', 'S32')]
    print(json.dumps({s: inspect(s,n) for n, pair in zip(range(20,33,4), pairs)
                      for s in pair}, sort_keys=True))
