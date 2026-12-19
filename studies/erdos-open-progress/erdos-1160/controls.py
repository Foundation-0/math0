"""In-memory substitutions, validated against the unmutated exact probes."""
import ast
from pathlib import Path
from fractions import Fraction

def source(name):
    return Path(name+'.py').read_text()

def load(text):
    data={'__name__':'component'}
    exec(compile(text,'<control>','exec'), data)
    return data

def controls():
    checks=[
        ('early_a','2**d - 2**h','2**d - 1','gen(6)'),
        ('early_a','4**h-1','4**h+1','sizes(8)'),
        ('early_a','2**h+sgn','2**h+1','sizes(9)'),
        ('early_a','1139','1140','early(15,1,32)'),
        ('early_a','2*y*t//3','y*t//3','lifts(4,13,8)'),
        ('early_a','-(1 << (tri(d)-t))','-1','lifts(7,8,2)'),
        ('early_a','9-d','8-d','inherited(7,3)'),
        ('early_a','2*v, other-v','v, other-v','moving(12,True)'),
        ('early_a','if reflect else 1','if False else 1','moving(11,True)'),
        ('early_a','index*(2**t-1)','index*(2**t+1)','early(14,1,12)'),
        ('early_b','3 * even + odd','2 * even + odd','ORBIT[7]'),
        ('early_b','(dimension - 1)','dimension','LINEAR[4]'),
        ('early_b','count << free','count << (free+1)','extension_rows(56)[0]'),
        ('early_b','32 if power','31 if power','divisor(15)'),
        ('small_a','6 if q==7','3 if q==7','shorter(7,10)'),
        ('small_a','if simple and 0<h<r','if False','shorter(15,9)'),
        ('small_a','[[0,0],[1,1,1]','[[0,0],[1,1]','charge(9,1,10,7)'),
        ('small_a','(t,2) for t','(t,3) for t','charge(9,3,10,7)'),
        ('small_a','(1-p))**d','(1-p))**(d+1)','[plain(5,i) for i in range(10,24)]'),
        ('small_b','step=degree.get(q,1)','step=1','poly(5,9,1)'),
        ('small_b','(2,3,1)','(2,3,0)','list(strata(9,15))'),
        ('small_b','3*i-3','3*i','[polar(20,23,i) for i in range(1,22)]'),
        ('wide_a','max(5,q.bit_length())','9','labels(60)'),
        ('wide_a','if i==v','if False','labels(4374)'),
        ('wide_a','prime**((e-x)*h)','prime**((e-x)*(h+1))','smooth(3,8,3)'),
        ('wide_a','(c**3+19)//20','(c**3+19)//21','overhead(14,5)'),
        ('wide_a','2*c)','3*c)','seed(8,6)'),
        ('wide_a','a-5-below','a-4-below','margins(256,5)'),
        ('wide_b','p**k*gauss','p**(k+1)*gauss','supply(13)'),
        ('wide_b','order*=comb(atoms+e,e)','order*=1','odd_info(45)'),
        ('growth_a','Q(1, 28)','Q(1, 29)','high()'),
        ('growth_b','3507*a','3506*a','linear_checks()'),
        ('growth_b','112*units**3','113*units**3','cover(1)'),
        ('growth_b','28*rest','27*rest','cover(1)'),
    ]
    for name,old,new,probe in checks:
        text=source(name)
        if old==new or old not in text:
            raise ValueError((name,old))
        correct=eval(probe,load(text))
        try:
            different=eval(probe,load(text.replace(old,new)))!=correct
        except ArithmeticError:
            different=True
        if not different:
            raise ValueError(('escaped',name,old))
        print('detected',name,old,'->',new)
    print(len(checks),'/',len(checks),'mutations detected')

if __name__=='__main__':
    for f in sorted(Path('.').glob('*_?.py')):
        tree=list(ast.walk(ast.parse(f.read_text())))
        for node in tree:
            if isinstance(node,ast.Assert) or isinstance(node,ast.Constant) and isinstance(node.value,float):
                raise ArithmeticError(f)
            if isinstance(node,ast.Name) and node.id=='float':
                raise ArithmeticError(f)
        divisions=[x.lineno for x in tree if isinstance(x,ast.BinOp) and isinstance(x.op,ast.Div)]
        print(f,'Fraction division lines',sorted(divisions))
        if divisions and f.name not in {'growth_a.py','wide_a.py'}:
            raise ArithmeticError(f)
    controls()
