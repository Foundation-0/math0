"""Generate cyclic test inputs over prime base fields. Checks of the sets
themselves are the responsibility of each oracle. No imports from the oracles."""
from itertools import product


def primitive_powers(p, degree):
    # Quotient by x^degree - sum_i c_i x^i. Accept only a complete
    # cycle on all nonzero vectors, which certifies the field and generator.
    order = p**degree - 1
    one = (1,) + (0,) * (degree - 1)
    for c in product(range(p), repeat=degree):
        if not c[0]:
            continue
        v = one
        cycle = []
        for _ in range(order):
            cycle.append(v)
            top = v[-1]
            v = tuple(((v[i-1] if i else 0) + top*c[i]) % p for i in range(degree))
            if v == one:
                break
        if v == one and len(cycle) == order:
            return cycle, c
    raise ArithmeticError(p)


def emit(label, p, m, seq, cert):
    with open('construction.txt','a') as fp:
        print(label+str(p), *cert, file=fp)
    print(label+str(p), m, ','.join(map(str,seq)))


def generate():
    with open('construction.txt','w') as fp:
        print('# S/B: x^d = sum c_i x^i, coefficients low first. R: primitive root.',file=fp)
    for p in range(2,32):
        if any(not p % i for i in range(2,p)):
            continue
        cyc, poly = primitive_powers(p,3)
        m = p*p+p+1
        # projective classes whose x^2 coefficient is zero
        emit('S',p,m,[i for i in range(m) if cyc[i][2]==0],poly)
        if p >= 3:
            cyc, poly = primitive_powers(p,2)
            emit('B',p,p*p-1,[i for i,v in enumerate(cyc) if v[1]==1],poly)
        if p >= 5:
            g = next(u for u in range(2,p) if len({pow(u,i,p) for i in range(p-1)})==p-1)
            m = p*(p-1)
            emit('R',p,m,[i for i in range(m) if i%p == pow(g,i,p)],(g,))


if __name__ == '__main__':
    generate()
