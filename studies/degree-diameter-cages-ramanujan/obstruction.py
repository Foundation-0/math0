"""Necessary arithmetic condition for equality in the diameter-two Moore bound."""
from math import isqrt
from graph_core import need


def arithmetic():
    # (4d-3)t^2 = d^2(d-2)^2 and 16d(d-2)+15 = (4d-3)(4d-5).
    # Hence 4d-3 divides 225, so d<=57 for d>=2.
    after_divisibility = []
    feasible = []
    for d in range(2,58):
        delta = 4*d-3
        t2,r = divmod((d*(d-2))**2,delta)
        if 225%delta:
            need(r!=0, "residue obstruction")
            continue
        after_divisibility.append(d)
        t = isqrt(t2)
        if r or t*t!=t2 or (d*d-t)%2:
            continue
        a,b = (d*d+t)//2,(d*d-t)//2
        need(b>=0 and (a-b)**2*delta==(d*d-2*d)**2, "trace obstruction")
        feasible.append([d,a,b])
    need([x[0] for x in feasible]==[2,3,7,57],"unexpected degrees")
    return dict(label="OBSTRUCTION", scope="diameter two, order d^2+1, d >= 2",
                survivors_of_divisibility=after_divisibility, degrees_and_multiplicities=feasible,
                general_upper_d10_to_20=[[d,d*d] for d in range(10,21)],
                cage_g5_lower_k8_to_16=[[d,d*d+2+d%2] for d in range(8,17)])
