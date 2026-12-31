"""The two first rows printed by the multiplier search at order 34."""
from json import dumps

def matrix(u,v):
    m=len(u)
    a,b=([int(x) for x in w] for w in (u,v))
    top=[[a[(j-i)%m] for j in range(m)]+[b[(j-i)%m] for j in range(m)] for i in range(m)]
    bottom=[[(5-b[(i-j)%m])%10 for j in range(m)]+[-a[(i-j)%m]%10 for j in range(m)] for i in range(m)]
    return {'n':2*m,'q':10,'rows':top+bottom}

if __name__=='__main__':
    print(dumps(matrix('08628200660028268','01371755335571731'),separators=(',',':')))
