"""Second local checker. Test the two discriminants and the reduced rational expression."""
import math
import fractions
import os.path

def residue(integer, p):
    return pow(integer, (p-1)//2, p) in {0,1}

def solve(words):
    numbers = [int(x) for x in words[1:]]
    match words[0]:
        case 'local':
            b,c,p,left,right = numbers
            if p < 3 or any(p % k == 0 for k in range(2,math.isqrt(p)+1)):
                raise ValueError('invalid odd prime')
            if b*c*(b+c) % p == 0:
                raise ValueError('singular input')
            square = residue(b*c,p)
            discriminants = [c*c + sign * 4*c*(b+c) for sign in [-1,1]]
            second = any(residue(d,p) for d in discriminants)
            observed = f'{int(square)},{int(second)}'
            return observed, observed == f'{left},{right}'
        case 'height':
            a,b,c,d,top,bottom = numbers
            factor = 2*b*d-c*c
            base = 2*a*c-b*b
            if math.gcd(base,a) != 1 or not base or not factor:
                raise ValueError('degenerate case')
            exact = fractions.Fraction(factor,base*base)*a*a
            if math.gcd(exact.numerator,a*a) != a*a:
                raise RuntimeError('missing square divisor')
            return str(exact), top*exact.denominator == bottom*exact.numerator and bottom > 0
        case _:
            raise ValueError('invalid operation')

total = errors_caught = 0
with open(os.path.join(os.path.dirname(__file__),'cases.txt'), encoding='ascii') as f:
    for line in f:
        fields = line.strip().split()
        actual,ok = solve(fields[1:])
        symbol = '+' if ok else '-'
        total += 1
        if fields[0] != symbol:
            raise RuntimeError(f'case {total} received {symbol}')
        if symbol == '-':
            errors_caught += 1
        print(total, symbol, actual)
if errors_caught != 72 or total != 144:
    raise RuntimeError('wrong corpus size')
print('PASS', total, errors_caught)
