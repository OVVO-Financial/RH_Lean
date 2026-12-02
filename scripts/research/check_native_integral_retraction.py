#!/usr/bin/env python3
"""Exact diagnostics for the physical integral retraction in #1216.

All intervals retain every original address. The tested operator is the
actual factorization Hasse matrix, and the grading is the existing paired
Fourier degree. These checks neither supply a signed estimate nor assert
the qualified arithmetic test condition.
"""

from collections import Counter
from fractions import Fraction as Q
from random import Random

from check_native_physical_paired_evaluation import (
    diagonal, factorization, gram, hasse, identity, integral, inverse,
    multiply, psd, star, transpose,
)


def retraction(slots, layers, degrees):
    """Select existing degree maxima, retaining all rows and columns."""
    n, d = len(slots), 1 + max(layers)
    e = [[Q(i == j) for j in range(d)] for i in layers]
    t, r = hasse(slots, 1), hasse(slots, -1)
    representatives = [
        max((a for a in range(n) if layers[a] == i), key=degrees.__getitem__)
        for i in range(d)
    ]
    select = [[Q(a == representatives[i]) for a in range(n)] for i in range(d)]
    j, k = multiply(t, e), multiply(select, r)
    return multiply(j, k), j, k, t


def check_profile(lower, counts, rng, checks):
    d, n = len(counts), sum(counts)
    slots = list(range(lower + 1, lower + n + 1))
    upper = slots[-1]
    layers = [i for i in reversed(range(d)) for _ in range(counts[i])]
    primes = rng.sample([2, 3, 5, 7, 11], d)
    profiles = [[p ** rng.randint(0, 3) for p in primes] for _ in range(2)]
    for prime in (2, 3, 5):
        for pairs in range(3):
            degrees = [max(0, (2 * pairs + 1) * factorization(s).get(prime, 0) - pairs)
                       for s in slots]
            q, j, k, t = retraction(slots, layers, degrees)
            assert integral(q) and integral(k)
            assert multiply(k, j) == identity(d)
            assert multiply(q, q) == q
            assert multiply(q, j) == j
            orthogonal = multiply(multiply(j, inverse(gram(j))), transpose(j))
            assert multiply(orthogonal, q) == q
            assert multiply(q, orthogonal) == orthogonal
            checks["integral_retraction_and_common_range"] += 1

            for level in (7, 97):
                c = diagonal([Q(level ** degree) for degree in degrees])
                ci = diagonal([Q(1, level ** degree) for degree in degrees])
                assert integral(multiply(multiply(ci, q), c))
                assert integral(multiply(multiply(c, transpose(q)), ci))
                checks["primal_and_dual_degree_clearing"] += 1

            qtq = gram(q)
            assert psd([[Q(upper ** 9) * (a == b) - qtq[a][b]
                         for b in range(n)] for a in range(n)])
            checks["real_norm_bound"] += 1

            if d > 1:
                for depths in profiles:
                    b = multiply(t, star(depths, layers))
                    assert multiply(q, b) == b
                    assert gram(multiply(q, b)) == gram(b)
                    y = [[Q(rng.randint(-3, 3)) for _ in range(d)] for _ in range(n)]
                    dual = multiply(transpose(q), y)
                    assert integral(dual)
                    assert multiply(transpose(dual), b) == multiply(transpose(y), b)
                    checks["original_retained_frame_and_full_dual_pairing"] += 1
            else:
                # The empty retained star does not discard the genuine layer.
                assert len(j[0]) == 1 and multiply(q, j) == j
                checks["singleton_common_layer_retained"] += 1


def orthogonal_countercheck(checks):
    slots, layers, degrees = [1, 2, 3], [1, 0, 0], [0, 2, 0]
    q, j, _, _ = retraction(slots, layers, degrees)
    assert q == [[1, 1, -1], [0, 1, 0], [0, 1, 0]]
    assert q != transpose(q)
    p = multiply(multiply(j, inverse(gram(j))), transpose(j))
    y = [[Q(0)], [Q(0)], [Q(1)]]
    ci = diagonal([Q(1), Q(1, 49), Q(1)])
    assert integral(multiply(ci, y))
    assert multiply(q, y) == [[-1], [0], [0]]
    assert integral(multiply(multiply(ci, q), y))
    cleared_orthogonal = [[2 * value for value in row] for row in multiply(p, y)]
    assert cleared_orthogonal == [[0], [1], [1]]
    assert not integral(multiply(ci, cleared_orthogonal))
    checks["same_address_orthogonal_failure_and_oblique_success"] += 1


def main():
    rng, checks = Random(121620261130), Counter()
    check_profile(0, [2, 1], rng, checks)
    check_profile(3, [4], rng, checks)
    for _ in range(30):
        count = rng.randint(1, 4)
        check_profile(rng.randint(0, 4), [rng.randint(1, 3) for _ in range(count)],
                      rng, checks)
    orthogonal_countercheck(checks)
    for name in sorted(checks):
        print(f"{name}: {checks[name]}")
    print("Exact physical integral-retraction diagnostics passed.")
    print("Qualified arithmetic attachment and signed estimate: OPEN.")


if __name__ == "__main__":
    main()
