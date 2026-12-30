"""Finite part of the A399492 lower bound. Exact integer certificate checker.
Run with Python 3.8+ and no dependencies. See Overlap.md and finite_lower.
"""
from functools import lru_cache
from math import isqrt


@lru_cache(None)
def adjustment(D):
    price_sum = 0
    cost = 0
    for x in range(1, D + 1):
        d = D - x
        c = min(3*x, d)
        cost += 36*d*d + (2 if 2*x <= D else 1)*c*c + 12*c
        for r in range(1, min(x - 1, d) + 1):
            price_sum += min(c, 3*(d - r))
    return 12*price_sum - cost


def verify():
    a = [0, 1]
    for N in range(2, 40):
        g = a[-1] - a[-2]
        hits = sum(y + g in a for y in a)
        a.append(a[-1] + 1 + hits)
    for N in range(56444):
        if N < 40:
            B = 144*a[N]
        else:
            D = 1 + isqrt((2880*N)//1327)
            B = 72*D*(N-1) + adjustment(D)
        if B < 0 or 1327*B*B < 320*144*144*N**3:
            raise ArithmeticError((N, B))
    print("Verified all 56444 indices from 0 through 56443.")


if __name__ == "__main__":
    verify()
