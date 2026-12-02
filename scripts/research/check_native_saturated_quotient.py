"""Exact finite regression, requires SymPy. Not an asymptotic proof."""
from fractions import Fraction as Q
from math import gcd, lcm, prod
from functools import reduce
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng = Random(1216)
primes = [3, 5, 7, 11, 13, 17]
checks = dict(quotient_ratios=0, sum_smith_indices=0,
              cyclic_smith_quotients=0, saturation_membership=0,
              two_label_gluing_bound=0)

def rgcd(xs):
    den = lcm(*(x.denominator for x in xs))
    return Q(reduce(gcd, (abs(int(x * den)) for x in xs), 0), den)

for _ in range(1000):
    d = rng.randint(2, 6)
    ps = rng.sample(primes, d)
    ex = [rng.randint(-4, 4) for _ in ps]
    if all(s == 0 for s in ex):
        continue
    a = [p ** max(0, -s) for p, s in zip(ps, ex)]
    b = [p ** max(0, s) for p, s in zip(ps, ex)]
    r = [Q(B, A) for A, B in zip(a, b)]
    if len(set(r)) == 1:
        continue
    A, B = prod(a), prod(b)
    td = rgcd([x - r[0] for x in r[1:]])
    te = rgcd([1 / x - 1 / r[0] for x in r[1:]])
    assert td / te == Q(B, A)
    g = td * A
    assert g.denominator == 1 and g == te * B
    g = int(g)
    assert gcd(g, A * B) == 1
    checks["quotient_ratios"] += 1

    # Actual two star column matrices, expressed in gcd coordinates.
    X = Matrix(d, 2 * (d - 1), lambda i, j:
               (b if j < d - 1 else a)[i] *
               (-1 if i == 0 else 1 if i == j % (d - 1) + 1 else 0))
    S = smith_normal_form(X, domain=ZZ)
    diag = [abs(int(S[i, i])) for i in range(d)]
    assert prod(diag) == g
    checks["sum_smith_indices"] += 1
    assert diag[:-1] == [1] * (d - 1)
    checks["cyclic_smith_quotients"] += 1
    for i in range(d):
        for j in range(i):
            cross = abs(b[i] * a[j] - b[j] * a[i])
            assert cross % g == 0
            if cross:
                assert g <= cross
            checks["two_label_gluing_bound"] += 1

    # A rational nullspace basis, cleared to integer vectors.
    for z in Matrix([[1] * d, r]).nullspace():
        den = lcm(*(int(v.q) for v in z))
        u = [int(v * den) for v in z]
        assert sum(u) == 0 and sum(v * s for v, s in zip(u, r)) == 0
        assert all((v * s).denominator == 1 for v, s in zip(u, r))
        y = [int(v * s) for v, s in zip(u, r)]
        assert sum(y) == 0 and all(Q(v, 1) / s == w
                                    for v, s, w in zip(y, r, u))
        checks["saturation_membership"] += 1

print(checks, "total", sum(checks.values()))
