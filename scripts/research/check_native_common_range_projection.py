#!/usr/bin/env python3
"""Exact diagnostics for the common anchored physical range.

The uniform arguments are in NATIVE_COMMON_RANGE_ARITHMETIC_ATTACHMENT_20261129.md.
These finite checks are not a Lean verification or a signed prime estimate.
All addresses in each original interval are kept. Depth profiles are varied
diagnostic inputs, not asserted instances of the calibrated certificate.
"""

from collections import Counter
from fractions import Fraction as Q
from math import prod
from random import Random

from check_native_physical_paired_evaluation import (
    determinant, diagonal, factorization, gram, hasse, identity, integral,
    inverse, multiply, psd, star, transpose, valuation,
)


def amplitude(depths):
    d = len(depths)
    return [[Q(1)] + [Q(depths[i] * ((i == j + 1) - (i == 0)))
                     for j in range(d - 1)] for i in range(d)]


def check_profile(lower, counts, depths, other, rng, checks):
    d, n = len(counts), sum(counts)
    slots = list(range(lower + 1, lower + n + 1))
    # The root is the highest original interval, as in the physical bands.
    layers = [i for i in reversed(range(d)) for _ in range(counts[i])]
    e = [[Q(i == j) for j in range(d)] for i in layers]
    t, r = hasse(slots, 1), hasse(slots, -1)
    assert multiply(t, r) == identity(n)
    j = multiply(t, e)
    h, a, b = gram(j), amplitude(depths), amplitude(other)
    delta = determinant(h)
    p = multiply(multiply(j, inverse(h)), transpose(j))
    ua, ub = multiply(j, a), multiply(j, b)
    qa = sum(prod(depths[k] for k in range(d) if k != i) for i in range(d))
    qb = sum(prod(other[k] for k in range(d) if k != i) for i in range(d))
    assert determinant(a) == qa and determinant(b) == qb
    assert delta >= 1 and delta <= slots[-1] ** (4 * d) * prod(counts)
    assert delta <= slots[-1] ** (5 * d)
    assert determinant(gram(ua)) == delta * qa ** 2
    assert determinant(gram(ua)) / determinant(gram(ub)) == Q(qa, qb) ** 2
    for u in (ua, ub):
        assert multiply(multiply(u, inverse(gram(u))), transpose(u)) == p
    assert integral([[delta * x for x in row] for row in p])
    # An arbitrary common injective change of metric also cancels.
    f = diagonal(range(1, n + 1))
    assert determinant(gram(multiply(f, ua))) / determinant(gram(multiply(f, ub))) == Q(qa, qb) ** 2
    checks["common_range_and_relative_gram"] += 1

    for k in range(1, d + 2):
        y = [[Q(rng.randint(-3, 3)) for _ in range(k)] for _ in range(n)]
        z = [[Q(rng.randint(-3, 3)) for _ in range(k)] for _ in range(n)]
        jt_y, zt_j = multiply(transpose(j), y), multiply(transpose(z), j)
        block = [h[i] + jt_y[i] for i in range(d)] + [row + [Q(0)] * k for row in zt_j]
        pair = multiply(multiply(transpose(z), p), y)
        assert determinant(block) == (-1) ** k * delta * determinant(pair)
        assert (delta * determinant(pair)).denominator == 1
        if k > d:
            assert determinant(pair) == 0
        checks["one_discriminant_projected_determinant"] += 1

    ai = inverse(a)
    assert psd([[identity(d)[i][k] - gram(ai)[i][k]
                 for k in range(d)] for i in range(d)])
    gd = multiply(multiply(j, inverse(h)), transpose(ai))
    assert multiply(transpose(ua), gd) == identity(d)
    assert multiply(p, gd) == gd
    assert determinant(gram(gd)) == Q(1, delta * qa ** 2)
    assert integral([[delta * qa * x for x in row] for row in gd])
    checks["canonical_common_table_and_amplitude"] += 1

    if d > 1:
        retained_m = diagonal(range(2, d + 1))
        retained = multiply([row[1:] for row in ua], retained_m)
        gamma = Q(3, 5)
        for prime in (2, 3, 5, 7, 11, 13, 17):
            owner = next(i for i in range(d)
                         if prod(depths[k] for k in range(d) if k != i) % prime)
            normal = prod(depths[k] for k in range(d) if k != owner)
            recombine = [[gamma * ai[i][owner]]
                         + ([Q(0)] * (d - 1) if i == 0 else retained_m[i - 1])
                         for i in range(d)]
            expected = [[gamma * j[i][owner]] + retained[i] for i in range(n)]
            assert multiply(ua, recombine) == expected
            assert determinant(recombine) == gamma * Q(normal, qa) * determinant(retained_m)
            assert valuation(determinant(recombine), prime) <= (
                valuation(gamma, prime) + valuation(determinant(retained_m), prime))
            checks["one_complement_local_recombination"] += 1

    for prime in (2, 3):
        for q in range(3):
            degrees = [max(0, (2 * q + 1) * factorization(s).get(prime, 0) - q)
                       for s in slots]
            for level in (97, 101):
                c = diagonal([level ** g for g in degrees])
                ci = diagonal([Q(1, level ** g) for g in degrees])
                ct, cr = multiply(multiply(ci, t), c), multiply(multiply(ci, r), c)
                assert integral(ct) and integral(cr)
                assert multiply(ct, cr) == identity(n)
                checks["monotone_clearing_lattice_automorphism"] += 1
                if d == 1:
                    continue
                maxima = [max(degrees[k] for k in range(n) if layers[k] == i)
                          for i in range(d)]
                leaves, root = maxima[1:], maxima[0]
                pivot = min(range(d - 1), key=leaves.__getitem__)
                bs = [max(root, g) if i == pivot else g for i, g in enumerate(leaves)]
                bframe = [[Q((1 if k == pivot else -1) if i == pivot else i == k)
                           * level ** bs[k] for k in range(d - 1)] for i in range(d - 1)]
                exponent = sum(leaves) + max(0, root - leaves[pivot])
                assert determinant(bframe) == level ** exponent
                assert exponent <= (d - 1) * max(degrees)
                for profile in (depths, other):
                    xb = multiply(star(profile, layers), bframe)
                    assert integral(multiply(ci, xb))
                    assert integral(multiply(multiply(ci, t), xb))
                checks["unchanged_retained_preimage_frame"] += 1


def counterchecks(checks):
    # Genuine physical exponents: projection clears ordinary denominators,
    # but it does not preserve the nonconstant degree-clearing lattice.
    t = hasse([1, 2, 3], 1)
    e = [[Q(0), Q(1)], [Q(1), Q(0)], [Q(1), Q(0)]]
    j = multiply(t, e)
    h = gram(j)
    assert h == [[6, 2], [2, 1]]
    p = multiply(multiply(j, inverse(h)), transpose(j))
    y = [[Q(0)], [Q(0)], [Q(1)]]
    ci = diagonal([1, Q(1, 49), 1])
    assert integral(multiply(ci, y))
    cleared = [[determinant(h) * x for x in row] for row in multiply(p, y)]
    assert cleared == [[0], [1], [1]]
    assert not integral(multiply(ci, cleared))
    checks["weighted_output_invariance_rejected"] += 1

    # A common projector can be exactly I while the comparison-table
    # denominator retains the amplitude. This is not a no-go theorem.
    for m in (1, 2, 17, 101):
        a = amplitude([1, m])
        g = transpose(inverse(a))
        assert multiply(transpose(a), g) == identity(2)
        assert determinant(gram(g)) == Q(1, (m + 1) ** 2)
    checks["identity_projector_does_not_erase_amplitude"] += 1


def main():
    rng, checks = Random(121620261129), Counter()
    check_profile(0, [2, 3, 2], [8, 9, 5], [2, 27, 25], rng, checks)
    check_profile(2, [3], [16], [9], rng, checks)
    for _ in range(24):
        d = rng.randint(2, 4)
        primes = rng.sample([2, 3, 5, 7], d)
        check_profile(rng.randint(0, 3), [rng.randint(1, 2) for _ in range(d)],
                      [p ** rng.randint(0, 3) for p in primes],
                      [p ** rng.randint(0, 3) for p in primes], rng, checks)
    counterchecks(checks)
    for key in sorted(checks):
        print(f"{key}: {checks[key]}")
    print("Exact common-range diagnostics passed. Arithmetic attachment: OPEN.")


if __name__ == "__main__":
    main()
