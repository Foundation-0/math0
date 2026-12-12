"""Human-readable projection of the checked integer records."""


def polynomial(p, variable, step=1):
    parts = []
    for exponent, c in sorted(p.items(), reverse=True):
        if parts:
            parts.append('+' if c > 0 else '-')
        elif c < 0:
            parts.append('-')
        if abs(c) != 1 or exponent == 0:
            parts.append(str(abs(c)))
        if exponent:
            parts.append(variable)
            if exponent != step:
                power = str(exponent//step) if exponent % step == 0 else f'{exponent}/{step}'
                parts.append('^{'+power+'}')
    return '$'+''.join(parts)+'$'


def table(rows):
    lines = [
        '# Exact values by diagram', '',
        'The Jones variable is $t$. For links we use $q=t^{1/2}$. The span column',
        'is in $t$ for both tables. All signs refer to the displayed inputs.',
        'The last column lists primes with nonconstant colors. A superscript',
        'gives the full dimension including constant colors, normally two.',
        'All prime divisors in the knot table occur in the checked list.', '',
        '| Knot | $V(t)$ | $\\Delta(t)$ | $\\nabla(z)$ | Span | Det | Signature | Colors |',
        '|---|---|---|---|---:|---:|---:|---|',
    ]
    from .fox import PRIMES
    for name, r in rows.items():
        if 'matrix' not in r or name.startswith('Hard'):
            continue
        primes = [str(p) if d == 2 else f'{p}^{d}' for p, d in zip(PRIMES, r['dims']) if d > 1]
        values = [name, polynomial(r['jones'], 't', 2), polynomial(r['alex'], 't'),
                  polynomial(r['conway'], 'z'), r['span'], r['det'], r['signature'],
                  '$'+', '.join(primes)+'$' if primes else 'none']
        lines.append('| '+' | '.join(map(str, values))+' |')
    lines += ['', '| Link | $V(q^2)$ | Span | Linking numbers | Smith diagonal |',
              '|---|---|---:|---|---|']
    for name, r in rows.items():
        if 'matrix' not in r:
            values = [name, polynomial(r['jones'], 'q'), r['span'], r['linking'], r['smith']]
            lines.append('| '+' | '.join(map(str, values))+' |')
    lines += ['', 'All sixteen locked starts in the main file have unit Jones, Alexander and',
              'Conway polynomials, determinant one, signature zero and only constant',
              'Fox colorings. Their [simplifications](HARD.md) give the unknot proofs.']
    return '\n'.join(lines)+'\n'
