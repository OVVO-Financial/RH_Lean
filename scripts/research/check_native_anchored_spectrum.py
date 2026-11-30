#!/usr/bin/env python3
"""Exact diagnostics for the original anchored relative operator.

The proof is in NATIVE_ANCHORED_RELATIVE_SPECTRUM_20261130.md.  Every
physical address is kept.  Sampled depth profiles test the uniform
algebra; they are not asserted to be calibrated factorial profiles.
This is neither Lean verification nor an asymptotic prime bound.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

import sympy as sp

from check_native_common_range_projection import amplitude
from check_native_physical_paired_evaluation import hasse


def smatrix(rows):
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator)
                       if isinstance(x, Q) else sp.Rational(x)
                       for x in row] for row in rows])


def weighted_quotient(ratios, weights):
    """Rational basis of the original quotient, with its actual metric."""
    d = len(ratios)
    if d == 1:
        return sp.zeros(1, 0), sp.zeros(0), sp.zeros(0)
    q = sp.zeros(d, d - 1)
    for j in range(d - 1):
        q[0, j] = -weights[j + 1] / weights[0]
        q[j + 1, j] = 1
    metric = sp.diag(*weights)
    g = q.T * metric * q
    b = g.inv() * q.T * metric * sp.diag(*ratios) * q
    return q, g, b


def principal_minor_sum(a, k):
    return sum(a.extract(ix, ix).det() for ix in combinations(range(a.rows), k))


def check_profile(lower, counts, depths, other, checks):
    d, n = len(counts), sum(counts)
    slots = list(range(lower + 1, lower + n + 1))
    # Match the existing bands: the root is the highest physical interval.
    layers = [i for i in reversed(range(d)) for _ in range(counts[i])]
    e = sp.Matrix(n, d, lambda i, j: int(layers[i] == j))
    t, ti = smatrix(hasse(slots, 1)), smatrix(hasse(slots, -1))
    assert ti * t == sp.eye(n)
    j = t * e
    select = sp.zeros(d, n)
    for i in range(d):
        select[i, layers.index(i)] = 1
    left = select * ti
    assert left * j == sp.eye(d)

    ad, ae = smatrix(amplitude(depths)), smatrix(amplitude(other))
    a_d, a_e = ad.det(), ae.det()
    ratios = [sp.Rational(a, b) for a, b in zip(depths, other)]
    total = sum(sp.Rational(1, a) for a in other)
    weights = [sp.Rational(1, a) / total for a in other]
    w = sp.Matrix([weights])
    one = sp.ones(d, 1)
    diag_r = sp.diag(*ratios)
    c = ad * ae.inv()
    assert c == diag_r + (one - sp.Matrix(ratios)) * w
    assert c * one == one
    assert c.det() == a_d / a_e
    assert all(value.q == 1 for value in a_e * c)
    checks["exact_relative_operator_and_original_index"] += 1

    z = sp.Symbol("z")
    secular = sum(weights[i] * prod(z - ratios[k] for k in range(d) if k != i)
                  for i in range(d))
    assert sp.expand(c.charpoly(z).as_expr() - (z - 1) * secular) == 0
    top_multiplicity = sum(ri == max(ratios) for ri in ratios)
    for k in range(top_multiplicity - 1):
        assert sp.diff(secular, z, k).subs(z, max(ratios)) == 0
    assert sp.diff(secular, z, top_multiplicity - 1).subs(z, max(ratios)) != 0
    q, g, b = weighted_quotient(ratios, weights)
    assert sp.expand(b.charpoly(z).as_expr() - secular) == 0
    if d > 1:
        projection = sp.eye(d) - one * w
        assert projection * diag_r * q == q * b
        assert g * b == b.T * g
        assert g.is_positive_definite
        assert (g * b).is_positive_definite
        assert (g * b - min(ratios) * g).is_positive_semidefinite
        assert (max(ratios) * g - g * b).is_positive_semidefinite
    checks["positive_quotient_and_characteristic_polynomial"] += 1

    # All powers use the same complete physical matrix and integral retraction.
    physical = j * c * left
    assert physical * (j * ae) == j * ad
    assert physical * j == j * c
    assert all(value.q == 1 for value in a_e * physical)
    assert sp.expand(physical.charpoly(z).as_expr()
                     - z ** (n - d) * c.charpoly(z).as_expr()) == 0
    assert sp.expand((sp.eye(n) - z * physical).det()
                     - (sp.eye(d) - z * c).det()) == 0
    checks["full_address_transport_and_zero_complement"] += 1

    # Exact coefficient recurrence for z M'(z)/M(z), M(z)=sum mu_k z^k.
    moments = [sum(weights[i] * ratios[i] ** k for i in range(d))
               for k in range(9)]
    correction = [sp.Rational(0)]
    cp, pp = sp.eye(d), sp.eye(n)
    for k in range(1, 9):
        correction.append(k * moments[k] - sum(correction[a] * moments[k - a]
                                               for a in range(1, k)))
        cp, pp = cp * c, pp * physical
        expected = 1 + sum(r ** k for r in ratios) - correction[k]
        assert min(ratios) ** k <= correction[k] <= max(ratios) ** k
        assert cp.trace() == expected == pp.trace()
        assert cp.trace() == 1 + (b ** k).trace()
        checks["exact_positive_power_traces"] += 1

    inverse_weights = [weights[i] / ratios[i] / moments_inverse(ratios, weights)
                       for i in range(d)]
    cinv = sp.diag(*[1 / r for r in ratios]) + (
        one - sp.Matrix([1 / r for r in ratios])) * sp.Matrix([inverse_weights])
    assert cinv == c.inv() == ae * ad.inv()
    checks["reciprocal_operator_with_reweighted_metric"] += 1

    # Trace of the k-th exterior power is the sum of principal k-minors.
    p = [sum(weights[i] * sum(prod(ratios[j] for j in ix)
                              for ix in combinations([j for j in range(d) if j != i], k))
             for i in range(d)) for k in range(d)]
    p.append(sp.Rational(0))
    for k in range(d + 1):
        expected = p[k] + (p[k - 1] if k else 0)
        assert principal_minor_sum(c, k) == expected
        checks["exterior_power_traces_at_original_rank"] += 1

    # Determinants, but not positive Gram spectra, ignore the common Hasse metric.
    h = j.T * j
    gd, ge = ad.T * h * ad, ae.T * h * ae
    relative_gram = ge.inv() * gd
    assert relative_gram.det() == c.det() ** 2
    assert relative_gram.charpoly(z) == (h.inv() * c.T * h * c).charpoly(z)
    checks["actual_relative_gram_determinant"] += 1


def moments_inverse(ratios, weights):
    return sum(w / r for w, r in zip(weights, ratios))


def counterchecks(checks):
    # Distinct prime powers on the literal two-slot Hasse family.
    # The nontrivial Jordan block has all power traces of the identity.
    ad, ae = smatrix(amplitude([8, 3])), smatrix(amplitude([2, 9]))
    c = ad * ae.inv()
    assert c == sp.Matrix([[17, -6], [6, 5]]) / 11
    assert c != sp.eye(2) and (c - sp.eye(2)) ** 2 == sp.zeros(2)
    t = smatrix(hasse([1, 2], 1))
    j = t * sp.Matrix([[0, 1], [1, 0]])
    h = j.T * j
    positive_relative = h.inv() * c.T * h * c
    assert positive_relative.trace() == sp.Rational(1142, 121)
    assert positive_relative.det() == 1
    for k in range(1, 12):
        assert (c ** k).trace() == 2
    checks["transition_traces_do_not_bound_relative_gram"] += 1

    # The integral rectangular transport adds no denominator. It does not
    # make the original rational operator's iterates share one denominator.
    rational = smatrix(amplitude([2, 9])) * smatrix(amplitude([4, 3])).inv()
    for k in range(1, 9):
        assert (rational ** k).trace() == 1 + sp.Rational(11, 7) ** k
        assert (rational ** k).trace().q == 7 ** k
    checks["original_power_denominator_is_not_erased"] += 1

    # A positive compression does not delete one eigenvalue from a multiset.
    r = [sp.Rational(3), sp.Rational(5), sp.Rational(7)]
    w = [sp.Rational(1, 3)] * 3
    _, _, b = weighted_quotient(r, w)
    mu1, mu2 = sum(wi * ri for wi, ri in zip(w, r)), sum(wi * ri ** 2 for wi, ri in zip(w, r))
    assert sum(r) - b.trace() == mu1
    assert sum(ri ** 2 for ri in r) - (b ** 2).trace() == 2 * mu2 - mu1 ** 2
    assert 2 * mu2 - mu1 ** 2 != mu1 ** 2
    assert all(b.charpoly().eval(ri) != 0 for ri in r)
    checks["compression_is_not_positive_submultiset_cancellation"] += 1


def main():
    rng, checks = Random(121620261130), Counter()
    check_profile(0, [1], [16], [9], checks)
    check_profile(2, [2, 1], [8, 3], [2, 9], checks)
    check_profile(0, [2, 1, 2], [3, 5, 7], [1, 1, 1], checks)
    check_profile(3, [1, 2, 1], [4, 9, 25], [4, 9, 25], checks)
    for _ in range(28):
        d = rng.randint(2, 4)
        primes = rng.sample([2, 3, 5, 7], d)
        check_profile(rng.randint(0, 4), [rng.randint(1, 2) for _ in range(d)],
                      [p ** rng.randint(0, 3) for p in primes],
                      [p ** rng.randint(0, 3) for p in primes], checks)
    counterchecks(checks)
    for key in sorted(checks):
        print(f"{key}: {checks[key]}")
    print("Exact native anchored-spectrum diagnostics passed. Signed native bound: OPEN.")


if __name__ == "__main__":
    main()
