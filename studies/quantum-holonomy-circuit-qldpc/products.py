"""Generate or validate the five expanded cyclic examples and their plane rotations."""
from pathlib import Path
from hashlib import sha256
import sys
import json
import runpy

root = Path(__file__).resolve().parent
lib = runpy.run_path(str(root/'verify_meta02_exact.py'))
check, build, css, schedule, planes, spectral, kernel, cayley, words, bits, mask = (
    lib[k] for k in ('check','build','css','schedule','planes','spectral',
                     'kernel','cayley','words','bits','mask'))


def export(m,n,S,T):
    x,z,g,r = build(m,n,S,T)
    h = m*n
    output = {'axes':[m,n], 'A':S, 'B':T, 'hx':x, 'hz':z, 'ticks':g,
              'rotations':r, 'data':2*h, 'depth':len(g)}
    output['components'] = planes(2*h,x+z,r)
    output['spectral_test'] = spectral(n,T)
    schedule(2*h,x,z,g)
    upper = {}
    for side,sign in enumerate((1,-1)):
        A,B = (kernel(cayley(q,s,sign),q) for q,s in ((m,S),(n,T)))
        a,b = (min(words(kernel(cayley(q,s,-sign),q))[1:],key=int.bit_count)
               for q,s in ((m,S),(n,T)))
        k = 2*len(A)*len(B)
        d = min(a.bit_count(),b.bit_count())
        first,second = side*h,(1-side)*h
        if a.bit_count()<=b.bit_count():
            value = mask(second+j*n+next(bits(B[0])) for j in bits(a))
        else:
            value = b<<(first+n*next(bits(A[0])))
        basis = css(2*h,k,x,z)[side]
        L = list(bits(value))
        lib['logical'](L,2*h,d,list(map(mask,x if side else z)),basis)
        upper['XZ'[side]]=L
    output.update({'logical':upper, 'k':k, 'distance':d})
    return output


def run():
    write = sys.argv[1:]==['--write']
    check(write or len(sys.argv)==1,'arguments')
    directory = root/'products'
    if write:
        directory.mkdir(exist_ok=True)
    for x in [(12,28,[0,1],[0,1,2,11]),(14,30,[0,1],[0,1,2,7]),
              (13,42,[0,1],[0,1,3,8]),(13,63,[0,1],[0,1,8]),
              (21,21,[0,1,3],[0,1,3])]:
        item = export(*x)
        filename = '%d-%d-%d.json'%(item['data'],item['k'],item['distance'])
        data = (json.dumps(item,sort_keys=True,separators=(',',':'))+'\n').encode()
        if write:
            (directory/filename).write_bytes(data)
        check((directory/filename).read_bytes()==data,'expanded product')
        print(filename,sha256(data).hexdigest())


if __name__=='__main__':
    run()
