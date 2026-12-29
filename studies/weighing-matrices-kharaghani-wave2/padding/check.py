"""Verify the published inputs and every claimed deduction by aperiodic correlation."""
from pathlib import Path
import csv
import json

ROOT = Path(__file__).resolve().parent.parent


def check(ok):
    if not ok:
        raise ArithmeticError('padding deduction')


def aperiodic(rows, w):
    for d in range(max(map(len,rows))):
        check(sum(a*b for row in rows for a,b in zip(row,row[d:])) == w*(d==0))


def read(name):
    data = {}
    for line in (ROOT/f'padding/{name}/{name}.txt').read_text().splitlines():
        k,*words = line.split()
        k = int(k)
        rows = [[{'0':0,'+':1,'-':-1}[s] for s in word] for word in words]
        check(k not in data)
        data[k] = rows
        if name=='upper':
            check([len(x) for x in rows]==[k+1,k+1,k,k])
            check(all(all(r) for r in rows))
            aperiodic(rows,4*k+2)
        else:
            check([len(x) for x in rows]==[k]*4)
            check(all(sum(map(abs,c))==1 for c in zip(*rows)))
            aperiodic(rows,k)
    return data


ts,bs = read('lower'),read('upper')
check(set(ts)==set(range(24,48))|{53,55,57})
check(set(bs)==set(range(24,44)))
# Each column selects one signed column of a fixed order-four weighing matrix.
columns = {3:('0---','+0-+','++0-','+-+0'),4:('++++','+-+-','++--','+--+')}
total = 0
for item in csv.DictReader((ROOT/'results/summary.csv').read_text().splitlines()):
    if item['verdict']!='derived':
        continue
    n,w = int(item['n']),int(item['weight_or_q_or_H_order'])
    m = n//4
    for weight in (4,3):
        if w%weight or w//weight not in ts or w//weight>m:
            continue
        t = ts[w//weight]
        out = [[],[],[],[]]
        for col in zip(*t):
            i = next(j for j,v in enumerate(col) if v)
            for r,sign in zip(out,columns[weight][i]):
                r.append(col[i]*('-0+'.index(sign)-1))
        break
    else:
        check(w%4==2)
        out = bs[(w-2)//4]
    check(all(len(x)<=m for x in out))
    aperiodic(out,w)
    if n in (164,172,188):
        words = [''.join('-0+'[x+1] for x in r).ljust(m,'0') for r in out]
        check(words==json.loads((ROOT/item['path']).read_bytes())['words'])
    total += 1
check(total==59)
print('Padding checked',len(ts),'T-sequences,',len(bs),'base sequences,',total,'deductions')
