"""Exact arithmetic and numerical Fourier regressions for the positive-node convention."""
from fractions import Fraction as Q
from math import gcd, prod

def primes(d):
    return [p for p in range(2,d+1) if d%p==0 and all(p%j for j in range(2,p))]

def check_prices(nodes, n):
    """Verify neighboring affine differences on every cell, and all pairs through n=15."""
    m = len(nodes)
    prices = [Q(0)]
    for j in range(1, m):
        b = Q(j, m)
        prices.append(prices[-1] + (nodes[j]-b)**2 - (nodes[j-1]-b)**2)
    for i, x in enumerate(nodes):
        for t in (Q(i, m), Q(i+1, m)):
            own = (x-t)**2 - prices[i]
            candidates = range(m) if n <= 15 else (i-1, i+1, 0, m-1)
            for j in candidates:
                if 0 <= j < m and own > (nodes[j]-t)**2 - prices[j]:
                    raise ValueError(('dual feasibility', n, i, j, t))

def check_fourier(nodes, n, M):
    """Exact grid weights and a separate floating-point character regression."""
    from collections import Counter
    from cmath import exp, pi
    weights = Counter()
    for d in range(1, n+1):
        for j in range(1, d+1):
            weights[Q(j, d)] += M[n//d]
    if weights != Counter(nodes):
        raise ValueError(('grid weights', n))
    for h in range(1, 101):
        rhs = sum(d*M[n//d] for d in range(1, n+1) if h % d == 0)
        lhs = sum(exp(2j*pi*((h*x.numerator) % x.denominator)/x.denominator) for x in nodes)
        if abs(lhs-rhs) > 1e-9:
            raise ValueError(('Fourier sum', n, h, lhs, rhs))

def check(limit):
    P = [primes(i) for i in range(limit+1)]
    M, F, w = [0], [Q(0)], [0]
    for j in range(1,limit+1):
        M.append(M[-1]+((-1)**len(P[j]) if all(j%(p*p) for p in P[j]) else 0))
        F.append(F[-1]+Q(prod(1-p for p in P[j]),j))
        w.append(prod(1-Q(1,p*p) for p in P[j]))
    for n in range(1,limit+1):
        I = range(1,n+1)
        A = sorted({Q(i,j) for j in I for i in range(1,j+1)})
        check_fourier(A, n, M)
        m = len(A)
        check_prices(A, n)
        E = sum((x-Q(k,m))**2 for k,x in enumerate(A,1))
        V = sum(Q(gcd(a,b)**2*M[n//a]*M[n//b],a*b) for a in I for b in I)
        S = sum(w[d]*F[n//d]**2 for d in I)
        T = sum(((x-Q(k-1,m))**3-(x-Q(k,m))**3)/3 for k,x in enumerate(A,1))
        if not (12*m*E+1 == V == S and T == E/m+Q(1,3*m*m)
                and sum(A)==Q(m+1,2) and F[n]==sum(Q(M[n//a],a) for a in I)):
            raise ValueError((n,E,V,S,T))
    print(f'Exact arithmetic and Fourier comparisons passed for all orders 1 through {limit}')

if __name__ == '__main__':
    check(100)
