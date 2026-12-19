"""Use integer polynomials and bisection to compute a second tail certificate."""


def test(N,A,R,Q,B,J):
    G = N-R
    if J<0 or A<0 or R<0 or B<J or 9*R>=2*G:
        return False
    W = (N+A)**2
    D = 4*G*W
    direct = (G-4*A)*G*W
    alternate = G*(N*(N-A)**2-R*W)-8*J*N*(N+A)
    L = max(direct,alternate)-(Q+R)*D
    if L<=0:
        return False
    excess = 2*D*(G*(Q+R)+3*B+2*J)-(2*G-9*R)*L
    left = (4*G*G-12*G*R-3*R*R)*L*L
    right = 4*G*D*((6*B+J)*L+A*J*D)+max(0,excess)**2
    return left>right


def solve(n):
    if n == 0:
        N,Q,B,width,first,add = 1000,11,9050,10,190,0
    else:
        if not 4<=n<500:
            raise ValueError('range')
        N = n
        d = (1009*N)//3000
        if d<=N//3:
            return []
        Q = 3*d+1-N
        B = Q*N+6*d+3-3*N
        width,first,add = 1,N//4,1
    rem = B
    sequence = []
    prev = 0
    for A in range(first,-1,-width):
        available = rem-A*prev
        if available<0:
            return sequence
        low,high = prev-add,N//6+1-add
        while high-low>1:
            pivot = (low+high)//2
            if test(N,A,pivot,Q,B,available):
                low = pivot
            else:
                high = pivot
        if low>=prev and not test(N,A,low,Q,B,available):
            raise ArithmeticError('bisection')
        prev = low+add
        sequence.append(prev)
        if prev*A>rem:
            return sequence
        rem -= prev*width
    raise ArithmeticError(n)


if __name__=='__main__':
    for i in list(range(4,500))+[0]:
        print(i or 'large',*solve(i))
