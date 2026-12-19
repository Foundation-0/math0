"""Elementary rational certificates for the large-index estimates."""
from fractions import Fraction as R

def bounds(x):
    z=term=R(1)
    for k in range(1,101):
        term*=x/k
        z+=term
    return z,z+(term*x/101)/(1-x/102)

def check(c):
    if not c:
        raise ArithmeticError("constant comparison")

for x,n in [(R(20),5*10**8),(R(9),10000),(R(69,10),1000),(R(138,100),4)]:
    check(bounds(x)[1]<n)
check(bounds(R(7))[0]>1000)
check(bounds(R(33,5))[0]>666)
check(bounds(R(41,100))[0]*(R(2,3)-R(1,1000))>1)
check(bounds(R(1,1000))[0]*R(9999,10000)>1)
check((R(2,3)+R(1,1000))*R(1000,999)<R(669,1000))
check(R(1)+R(12762,10000)/R(69,10)<R(126,100))
check(R(126,100)/R(69,10)<R(183,1000))
check(1-R(9,1000)-R(669,1000)*R(146,100)>0)
check(R(331-183,1000)*9>R(126,100))
check(2*1999**256>2000**256)
check(2**248<4096*10**72)
print('rational comparisons PASS')
