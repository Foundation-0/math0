"""Lower certificates for fixed formal path signatures and permitted supports."""


def rank(rows):
    piv = {}
    for a in rows:
        while a and a.bit_length() in piv:
            a ^= piv[a.bit_length()]
        if a:
            piv[a.bit_length()] = a
    return len(piv)


def axes(n,ops):
    # Ignore complements, which only flip the odd rotation signs modulo Clifford.
    wires = [1<<j for j in range(n)]
    first = set()
    fresh = n
    selectors = []
    labels = []
    for op,*q in ops:
        i = q[-1]
        if op=='h':
            if i not in first:
                selectors.append(fresh)
            first.symmetric_difference_update([i])
            wires[i] = 1<<fresh
            fresh += 1
        elif op=='cx':
            wires[i] ^= wires[q[0]]
        elif op in ('t','tdg'):
            labels.append(wires[i])
        elif op not in ('s','sdg','x','z'):
            raise ValueError(op)
    if first:
        raise ValueError('unpaired Fourier wires')
    return fresh,labels,selectors


def gram(rows,columns):
    return [sum(((a&b&columns).bit_count()%2)<<i for i,b in enumerate(rows)) for a in rows]


def certificate(n,ops):
    m,labels,selectors = axes(n,ops)
    rows = [sum(((label>>i)&1)<<j for j,label in enumerate(labels)) for i in range(m)]
    allcols = (1<<len(labels))-1
    if any(gram(rows,allcols)):
        raise ValueError('nonzero repeated-index moment')
    pairs = sorted(set(a&b for i,a in enumerate(rows) for b in rows[i:])-{0})
    r = rank(sum(((a&b).bit_count()%2)<<j for j,b in enumerate(pairs)) for a in rows)
    result = {'slice_rank':r,'unrestricted_parity_floor':2*r+1}
    if any(rows[i]&rows[j] for i in selectors for j in selectors if i<j):
        return result
    control = [a for i,a in enumerate(rows) if i not in selectors]
    plain = allcols
    ranks = []
    for i in selectors:
        plain ^= rows[i]
        ranks.append(rank(gram(control,rows[i])))
    last = rank(gram(control,plain))
    result['conditional_ranks'] = ranks
    result['remaining_rank'] = last
    result['one_selector_floor'] = sum(k+2 for k in ranks if k) + (last+1 if last else 0)
    return result
