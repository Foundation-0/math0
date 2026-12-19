"""Produce isolated, compilable edits of the three production kernels."""


def source(path):
    with open('src/' + path, encoding='utf-8') as stream:
        return stream.read()


def edit(body, before, after):
    if body.count(before) != 1 or before == after:
        raise ValueError('mutation site must be unique: ' + before)
    return body.replace(before, after)


# Mutate operations before storage. The same mathematical errors have
# separate spellings in the scalar source and the vector template.
sites = [
    ('vol +=', 'vol -=', 'ADD(vol, MUL', 'SUB(vol, MUL'),
    ('d - incoming', 'd + incoming', 'SUB(degree, incoming)', 'ADD(degree, incoming)'),
    ('= vol * (w - vol)', '= vol * (w + vol)', 'SUB(w, vol)', 'ADD(w, vol)'),
    ('boundary - g->numerator', 'boundary + g->numerator',
     'SUB(MUL(SET(g->denominator)', 'ADD(MUL(SET(g->denominator)'),
    ('tv += abs(delta)', 'tv += delta', 'ABS(delta)', 'delta'),
    ('delta + d', 'delta - d', 'ADD(delta, hold)', 'SUB(delta, hold)'),
    ('energy -=', 'energy +=', 'SUB(energy, MUL', 'ADD(energy, MUL'),
    ('- mean * mean', '+ mean * mean', 'SUB(SET(g->total', 'ADD(SET(g->total'),
    ('2 * g->low', '3 * g->low', 'SET(2 * g->low)', 'SET(3 * g->low)'),
    ('- g->high * vol', '+ g->high * vol', 'SUB(MUL(SET(g->grid *', 'ADD(MUL(SET(g->grid *'),
    ('masks[k] >> i', 'masks[k] >> (i + 1)', 'SHIFT(bits, SET(i))', 'SHIFT(bits, SET(i + 1))'),
    ('image += f[v]', 'image += f[i]', 'ADD(image, f[v])', 'ADD(image, f[i])'),
]
methods = []
scalar = source('scalar.c')
for i, (before, after, _, _) in enumerate(sites):
    name = f'mut_scalar_{i}'
    print(edit(edit(scalar, before, after), 'void scalar(', 'void ' + name + '('))
    methods.append(('SCALAR', name))

template = source('vector.inc')
driver = source('vector.c').split('#include "vector.inc"')
if len(driver) != 3:
    raise ValueError('expected two instantiations')
for prefix, engine in zip(driver[:2], ['AVX2', 'AVX512F']):
    print(prefix)
    for i, (_, _, before, after) in enumerate(sites):
        name = f'mut_{engine}_{i}'
        print('#undef FUNCTION')
        print('#define FUNCTION ' + name)
        print(edit(template, before, after))
        methods.append((engine, name))

print(driver[2])
print('const Method mutants[] = {')
for engine, name in methods:
    print(f'    {{ {engine}, "{name}", {name} }},')
print('};')
print('const size_t mutant_count = sizeof mutants / sizeof *mutants;')

drift = source('rounding.c')
names = []
for before, after in [('b + 0x1p-24f', 'b - 0x1p-24f'),
                      ('state[i][k]', 'state[k][i]'),
                      ('next[i][(i+2)%3]', 'next[i][(i+1)%3]'),
                      ('(next[i][0] + next[i][1]) + next[i][2]',
                       'next[i][0] + (next[i][1] + next[i][2])')]:
    name = f'mut_drift_{len(names)}'
    print(edit(edit(drift, before, after), 'void drift(', 'void ' + name + '('))
    names.append(name)
print('Drift *const drift_faults[] = {' + ', '.join(names) + '};')
print('const size_t drift_count = sizeof drift_faults / sizeof *drift_faults;')
