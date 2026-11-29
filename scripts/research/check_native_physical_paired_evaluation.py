#!/usr/bin/env python3
"""Exact finite diagnostics for the physical Hasse/contragredient pairing.

Run from the repository root:
    python scripts/research/check_native_physical_paired_evaluation.py

Only the standard library is used.  All matrix arithmetic is integer/Fraction.
The Hasse matrices use the genuine factorizations of every integer in a
contiguous physical interval; the star rows use nonempty contiguous layers.
The depth profiles are deliberately varied finite test inputs, NOT assertions
that arbitrary profiles arise from the calibrated factorial certificate.
Positive star ranks 1--3 are exercised; a separate rank-zero countercheck keeps
the missing scalar factor instead of treating its empty determinant as payment.

Checks cover full retained rank, integral CRT recovery, the unchanged counting
metric, contragredient cross tables, exact local elementary divisors and their
full-rank correction index.  A common integer count-recovery table cancels
every physical layer-count denominator for D, E and their common maximum,
without cropping slots.  Its aggregate bill uses local prime parts of the
place-dependent determinants, not a repeated product of entire determinants.
Nominal coefficient tests additionally evaluate the actual Fock monomials
over Gaussian rationals on the same physical addresses. Their common
factorial cancels at equal rank; shifted finite invariant factors and the
distinction between projection and a full arithmetic germ are checked.
Explicit counterchecks reject an unchanged Gram
ratio merely from ambient unimodularity, a universal identical decoder, and
dropping the omitted pivot factor.  These are diagnostics, not a Lean proof or
an asymptotic signed estimate.  The native forward-height bound remains OPEN.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, prod
from random import Random


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    assert len(a[0]) == len(b)
    bt = transpose(b)
    return [[sum((x * y for x, y in zip(row, col)), Q(0))
             for col in bt] for row in a]


def diagonal(values):
    return [[Q(v if i == j else 0) for j in range(len(values))]
            for i, v in enumerate(values)]


def submatrix(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def determinant(a):
    if not a:
        return Q(1)
    a = [[Q(x) for x in row] for row in a]
    n, answer = len(a), Q(1)
    assert all(len(row) == n for row in a)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            answer = -answer
        value = a[j][j]
        answer *= value
        for i in range(j + 1, n):
            scale = a[i][j] / value
            for k in range(j + 1, n):
                a[i][k] -= scale * a[j][k]
    return answer


def rank(a):
    a = [[Q(x) for x in row] for row in a]
    row = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(row, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        value = a[row][col]
        a[row] = [x / value for x in a[row]]
        for i in range(row + 1, len(a)):
            scale = a[i][col]
            a[i] = [x - scale * y for x, y in zip(a[i], a[row])]
        row += 1
        if row == len(a):
            break
    return row


def inverse(a):
    n = len(a)
    augmented = [[Q(x) for x in row] + unit
                 for row, unit in zip(a, identity(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if augmented[i][j])
        augmented[j], augmented[pivot] = augmented[pivot], augmented[j]
        scale = augmented[j][j]
        augmented[j] = [x / scale for x in augmented[j]]
        for i in range(n):
            if i != j:
                scale = augmented[i][j]
                augmented[i] = [x - scale * y
                                for x, y in zip(augmented[i], augmented[j])]
    return [row[n:] for row in augmented]


def integral(a):
    return all(Q(x).denominator == 1 for row in a for x in row)


def gram(a):
    return multiply(transpose(a), a)


def psd(a):
    """Exact symmetric PSD criterion: every principal minor is nonnegative."""
    assert a == transpose(a)
    return all(determinant(submatrix(a, indices, indices)) >= 0
               for k in range(1, len(a) + 1)
               for indices in combinations(range(len(a)), k))


def gram_bound(a, b, factor):
    ga, gb = gram(a), gram(b)
    return psd([[factor * ga[i][j] - gb[i][j]
                 for j in range(len(ga))] for i in range(len(ga))])


def factorization(n):
    result, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def hasse(slots, parameter):
    factors = {n: factorization(n) for n in slots}

    def entry(d, n):
        if n % d:
            return Q(0)
        return Q(prod(comb(e, factors[d].get(p, 0))
                      * parameter ** (e - factors[d].get(p, 0))
                      for p, e in factors[n].items()))

    return [[entry(d, n) for n in slots] for d in slots]


def star(depths, layers):
    r = len(depths) - 1
    return [[Q(-depths[0] if i == 0 else depths[i] if i == k + 1 else 0)
             for k in range(r)] for i in layers]


def sparse_dual(depths, counts, layers, pivot):
    return [[Q(int(i == k + 1) - int(pivot == k + 1), counts[i] * depths[i])
             for k in range(len(depths) - 1)] for i in layers]


def bezout(values):
    """Coefficients for the gcd, including signed minor determinants."""
    coefficients, g = [], 0
    for value in values:
        a, b, x0, x1, y0, y1 = g, abs(value), 1, 0, 0, 1
        while b:
            quotient = a // b
            a, b = b, a - quotient * b
            x0, x1 = x1, x0 - quotient * x1
            y0, y1 = y1, y0 - quotient * y1
        coefficients = [x0 * x for x in coefficients]
        coefficients.append(y0 if value >= 0 else -y0)
        g = a
    assert sum(x * y for x, y in zip(coefficients, values)) == g
    return g, coefficients


def crt_decoder(depths, layers):
    """Bezout-combine actual maximal-minor adjugates into an integer inverse."""
    d, r = len(depths), len(depths) - 1
    amplitude = star(depths, list(range(d)))
    determinants, partial = [], []
    for pivot in range(d):
        kept = [i for i in range(d) if i != pivot]
        a = submatrix(amplitude, kept, range(r))
        det = determinant(a)
        adjugate = [[det * x for x in row] for row in inverse(a)]
        assert integral(adjugate)
        extended = [[Q(0) for _ in range(d)] for _ in range(r)]
        for i in range(r):
            for j, original in enumerate(kept):
                extended[i][original] = adjugate[i][j]
        determinants.append(int(det))
        partial.append(extended)
    g, coefficients = bezout(determinants)
    assert g == 1
    amplitude_decoder = [[sum(c * a[i][j] for c, a in zip(coefficients, partial))
                          for j in range(d)] for i in range(r)]
    result = [[Q(0) for _ in layers] for _ in range(r)]
    for j in range(d):
        first_slot = layers.index(j)
        for i in range(r):
            result[i][first_slot] = amplitude_decoder[i][j]
    assert integral(result)
    return result


def minor_content(a):
    r, result = len(a[0]), 0
    for rows in combinations(range(len(a)), r):
        value = determinant(submatrix(a, rows, range(r)))
        assert value.denominator == 1
        result = gcd(result, abs(int(value)))
    return result


def valuation(value, p):
    value = Q(value)
    assert value
    numerator, denominator, result = abs(value.numerator), value.denominator, 0
    while numerator % p == 0:
        numerator //= p
        result += 1
    while denominator % p == 0:
        denominator //= p
        result -= 1
    return result


def minor_order(a, p, k):
    values = [determinant(submatrix(a, rows, cols))
              for rows in combinations(range(len(a)), k)
              for cols in combinations(range(len(a[0])), k)]
    return min(valuation(value, p) for value in values if value)


def local_kernel_index(a, p, pole):
    """Enumerate the exact congruence kernel, only for small finite quotients."""
    modulus, r = p ** pole, len(a)
    cleared = [[modulus * x for x in row] for row in a]
    residues = [[x.numerator * pow(x.denominator, -1, modulus) % modulus
                 for x in row] for row in cleared]
    size = sum(all(sum(x * y for x, y in zip(row, v)) % modulus == 0
                   for row in residues)
               for v in product(range(modulus), repeat=r))
    assert modulus ** r % size == 0
    return modulus ** r // size


def check_case(lower, counts, primes, beta, alpha, checks):
    d, r = len(counts), len(counts) - 1
    layers = [i for i, count in enumerate(counts) for _ in range(count)]
    slots = list(range(lower + 1, lower + len(layers) + 1))
    upper = slots[-1]
    depths_d = [p ** b for p, b in zip(primes, beta)]
    depths_e = [p ** a for p, a in zip(primes, alpha)]
    depths_m = [max(a, b) for a, b in zip(depths_d, depths_e)]
    ratios = [Q(a, b) for a, b in zip(depths_d, depths_e)]
    full_ratio = prod(ratios)
    delta = [b - a for b, a in zip(beta, alpha)]
    t, tinv = hasse(slots, 1), hasse(slots, -1)
    assert multiply(t, tinv) == multiply(tinv, t) == identity(len(slots))
    assert multiply(t, t) == hasse(slots, 2)
    assert determinant(t) == determinant(tinv) == 1
    degree = [sum(factorization(n).values()) for n in slots]
    assert all(sum(abs(row[j]) for row in t) <= 2 ** e <= slots[j]
               and sum(abs(row[j]) for row in tinv) <= 2 ** e
               for j, e in enumerate(degree))
    dilation = diagonal([5 ** e for e in degree])
    assert multiply(dilation, hasse(slots, 5)) == multiply(t, dilation)
    checks["physical_hasse_group_and_dilation"] += 1
    xd, xe = star(depths_d, layers), star(depths_e, layers)
    ud, ue = multiply(t, xd), multiply(t, xe)
    for depths, x, u in ((depths_d, xd, ud), (depths_e, xe, ue)):
        y = crt_decoder(depths, layers)
        lifted_y = multiply(y, tinv)
        assert multiply(y, x) == multiply(lifted_y, u) == identity(r)
        assert integral(lifted_y)
        assert minor_content(x) == minor_content(u) == 1
        expected = sum(prod(counts[k] * depths[k] ** 2
                            for k in range(d) if k != i) for i in range(d))
        assert determinant(gram(x)) == expected
        assert gram_bound(x, u, upper ** 4) and gram_bound(u, x, upper ** 4)
        checks["integral_recovery_rank_and_physical_gram"] += 1
    norm_d = sum(Q(1, n * v * v) for n, v in zip(counts, depths_d))
    norm_e = sum(Q(1, n * v * v) for n, v in zip(counts, depths_e))
    assert determinant(gram(xd)) / determinant(gram(xe)) == full_ratio ** 2 * norm_d / norm_e
    checks["full_signed_gram_ratio"] += 1
    count_tables, recovered_by_pivot = {}, {}
    for pivot in range(d):
        wd = sparse_dual(depths_d, counts, layers, pivot)
        we = sparse_dual(depths_e, counts, layers, pivot)
        vd, ve = multiply(transpose(tinv), wd), multiply(transpose(tinv), we)
        assert multiply(transpose(ud), vd) == multiply(transpose(ue), ve) == identity(r)
        cross = multiply(transpose(ud), ve)
        reverse = multiply(transpose(ue), vd)
        assert cross == multiply(transpose(xd), we)
        assert multiply(cross, reverse) == identity(r)
        direct = [[ratios[ell + 1] * int(ell == k)
                   + (ratios[0] - ratios[ell + 1]) * int(pivot == k + 1)
                   for k in range(r)] for ell in range(r)]
        assert cross == direct
        kept = [i for i in range(d) if i != pivot]
        cj = submatrix(star([1] * d, list(range(d))), kept, range(r))
        pmat = transpose(cj)
        assert abs(determinant(pmat)) == 1
        assert cross == multiply(multiply(pmat, diagonal([ratios[i] for i in kept])), inverse(pmat))
        assert determinant(cross) * ratios[pivot] == full_ratio
        assert gram_bound(we, ve, upper ** 4)
        correction = multiply(pmat, diagonal([ratios[i].denominator for i in kept]))
        assert integral(correction) and integral(multiply(cross, correction))
        assert abs(determinant(correction)) == prod(ratios[i].denominator for i in kept)
        checks["paired_table_conjugacy_and_pivot_restoration"] += 1

        # The SAME integer source table clears physical count denominators
        # for all three depth profiles.  Every original physical row remains.
        count_table = multiply(multiply(pmat, diagonal([counts[i] for i in kept])),
                               inverse(pmat))
        assert integral(count_table)
        assert determinant(count_table) == prod(counts[i] for i in kept) > 0
        count_tables[pivot] = count_table
        recovered_by_pivot[pivot] = []
        owner_prime = primes[pivot]
        for depths in (depths_d, depths_e, depths_m):
            original_test = sparse_dual(depths, counts, layers, pivot)
            lifted_test = multiply(transpose(tinv), original_test)
            recovered = multiply(original_test, count_table)
            depth_only = [[Q(int(i == k + 1) - int(pivot == k + 1), depths[i])
                           for k in range(r)] for i in layers]
            assert recovered == depth_only
            assert len(recovered) == len(layers)
            lifted_recovered = multiply(lifted_test, count_table)
            assert lifted_recovered == multiply(transpose(tinv), depth_only)
            actual_columns = multiply(t, star(depths, layers))
            assert multiply(transpose(actual_columns), lifted_recovered) == count_table
            assert gram_bound(depth_only, lifted_recovered, upper ** 4)
            assert all(not x or valuation(x, owner_prime) >= 0
                       for row in lifted_recovered for x in row)
            recovered_by_pivot[pivot].append(lifted_recovered)
            checks["common_count_recovery_all_slots"] += 1
            checks["common_count_recovery_owner_integrality"] += 1
            if any(counts[i] % owner_prime == 0 for i in kept):
                checks["common_count_recovery_nonunit_counts"] += 1

        for i, p in enumerate(primes):
            orders = sorted([delta[i] if i != pivot else 0] + [0] * (r - 1))
            assert all(minor_order(cross, p, k) == sum(orders[:k])
                       for k in range(1, r + 1))
            pole = max(0, -delta[i]) if i != pivot else 0
            assert sum(max(0, -v) for v in orders) == pole
            if pole and (p ** pole) ** r <= 512:
                assert local_kernel_index(cross, p, pole) == p ** pole
                checks["enumerated_minimal_local_index"] += 1
            checks["local_determinantal_content"] += 1
            for col in range(r):
                before = min(valuation(row[col], p) for row in we if row[col])
                after = min(valuation(row[col], p) for row in ve if row[col])
                assert before == after
                checks["contragredient_test_content"] += 1
            # No crop or unit cardinality is silently assumed.
            if all(counts[k] % p and depths_e[k] % p for k in kept):
                assert all(not x or valuation(x, p) >= 0 for row in ve for x in row)
                checks["qualified_local_test_integrality"] += 1

    # Each place chooses the pivot at its depth label (or any pivot outside
    # the depth labels).  The count prime may divide several layer counts.
    # Only its OWN prime part of the determinant is charged at that place.
    count_product = prod(counts)
    finite_places = sorted(set(primes) | set(factorization(count_product)))
    local_bill = 1
    for p in finite_places:
        assert all(0 <= valuation(determinant(table), p) <= valuation(count_product, p)
                   for table in count_tables.values())
        pivot = primes.index(p) if p in primes else p % d
        local_bill *= p ** valuation(determinant(count_tables[pivot]), p)
        for recovered in recovered_by_pivot[pivot]:
            assert all(not x or valuation(x, p) >= 0 for row in recovered for x in row)
            checks["common_count_recovery_all_finite_places"] += 1
    assert local_bill <= count_product and count_product % local_bill == 0
    checks["aggregate_local_count_index_bill"] += 1
    checks["finite_profile_cases"] += 1


def counterchecks(checks):
    layers = [0, 0, 1, 1, 1, 2, 2]
    xd, xe = star([8, 9, 5], layers), star([2, 27, 25], layers)
    t, tinv = hasse(list(range(1, 8)), 1), hasse(list(range(1, 8)), -1)
    original = (determinant(gram(xd)), determinant(gram(xe)))
    lifted = (determinant(gram(multiply(t, xd))), determinant(gram(multiply(t, xe))))
    assert determinant(t) == 1 and original[0] / original[1] != lifted[0] / lifted[1]
    assert original == (49654, 2761246) and lifted == (53079, 19605831)
    we = sparse_dual([2, 27, 25], [2, 3, 2], layers, 0)
    correct = multiply(transpose(multiply(t, xd)), multiply(transpose(tinv), we))
    wrong = multiply(transpose(multiply(t, xd)), multiply(transpose(t), we))
    assert wrong != correct
    assert determinant(correct) == Q(1, 15) != Q(4, 15)
    assert determinant(correct) * 4 == Q(4, 15)
    # Each decoder row would solve [X_D X_E]^T y = (e_k,e_k).
    equations = transpose([drow + erow for drow, erow in zip(xd, xe)])
    target = [1, 0, 1, 0]
    assert rank([row + [rhs] for row, rhs in zip(equations, target)]) > rank(equations)
    checks["rejected_false_shortcuts"] += 4
    # A one-layer star has no columns.  Its prime factor is still arithmetic.
    single_factor = Q(1, 8)
    assert determinant([]) == 1 != single_factor
    assert determinant([]) * single_factor == single_factor
    checks["zero_rank_scalar_restoration"] += 1
    # Counts (2,3,2), pivots at labels (2,3,5): determinants (6,4,6).
    # Multiplying all three entire determinants would pay the wrong bill.
    local_count_bill = 2 ** valuation(6, 2) * 3 ** valuation(4, 3) * 5 ** valuation(6, 5)
    assert local_count_bill == 2 <= 12 < 6 * 4 * 6
    checks["local_count_bill_not_repeated_global_determinant"] += 1
    print("Counterchecks: unimodular T changes retained Gram ratio;")
    print("  original determinants =", tuple(int(x) for x in original))
    print("  lifted determinants   =", tuple(int(x) for x in lifted))
    print("  one identical rational decoder does not exist;")
    print("  T^T is not T^(-T); pivot restoration changes 1/15 to 4/15.")
    print("  an empty star determinant does not discard its scalar factor 1/8.")
    print("  local count prime-parts cost 2 <= 12, not the repeated determinant product 144.")


def coefficient_attachment_checks(checks):
    """Evaluate actual monomial coefficients before comparing their matrices.

    Gaussian rationals are pairs, so no floating point enters the Fock
    pairing.  The nominal exponent is identical at every ORIGINAL address;
    there is no new polynomial tag for an address.  These are tests of the
    constructed native coefficient block, not of an unprovided theta germ.
    """
    zero = (Q(0), Q(0))

    def add(z, w):
        return (z[0] + w[0], z[1] + w[1])

    def scale(a, z):
        return (a * z[0], a * z[1])

    def cmul(z, w):
        return (z[0] * w[0] - z[1] * w[1],
                z[0] * w[1] + z[1] * w[0])

    def csum(values):
        total = zero
        for value in values:
            total = add(total, value)
        return total

    def fock_pair(f, g):
        return csum(scale(prod(factorial(e) for e in a),
                          cmul(z, (g[a][0], -g[a][1])))
                    for a, z in f.items() if a in g)

    def left_multiply(a, b):
        return [[csum(scale(v, b[k][j]) for k, v in enumerate(row))
                 for j in range(len(b[0]))] for row in a]

    layers, counts = [0, 0, 1, 1, 1, 2, 2], [2, 3, 2]
    slots = list(range(1, 8))
    t, recovery = hasse(slots, 1), hasse(slots, -1)
    xd, xe = star([8, 9, 5], layers), star([2, 27, 25], layers)
    ud, ue = multiply(t, xd), multiply(t, xe)
    z, zp, h, r = (Q(3), Q(4)), (Q(5), Q(-2)), 7, 2

    for alpha in ((0,), (7, 3), (12, 5, 2)):
        fac = prod(factorial(e) for e in alpha)
        for s in (Q(1), Q(3, 2), Q(5, 3)):
            def jet(value, amplitude):
                return {alpha: scale(s * amplitude / fac, value)}

            derivative = {alpha: (1 / s, Q(0))}
            price = h * s * s * (z[0] ** 2 + z[1] ** 2) / fac
            paired_price = scale(h * s * s / fac, cmul(z, (zp[0], -zp[1])))
            gr = []
            for u, x, depth in ((ud, xd, [8, 9, 5]), (ue, xe, [2, 27, 25])):
                actual = [[fock_pair(jet(z, a), derivative) for a in row] for row in u]
                assert actual == [[scale(a, z) for a in row] for row in u]
                recovered = left_multiply(recovery, actual)
                assert recovered == [[scale(a, z) for a in row] for row in x]
                decoded = left_multiply(crt_decoder(depth, layers), recovered)
                assert decoded == [[scale(a, z) for a in row] for row in identity(r)]
                checks["literal_nominal_derivative_and_integral_recovery"] += 1
                actual_gram = [[csum(scale(h, fock_pair(jet(z, row[i]), jet(z, row[j])))
                                      for row in u) for j in range(r)] for i in range(r)]
                expected = [[scale(price * a, (Q(1), Q(0))) for a in row]
                            for row in gram(u)]
                assert actual_gram == expected
                gr.append([[a[0] for a in row] for row in actual_gram])
                assert determinant(gr[-1]) == price ** r * determinant(gram(u))
                assert [[a / price for a in row] for row in gr[-1]] == gram(u)
                assert gram_bound(x, u, slots[-1] ** 4)
                checks["literal_fock_gram_and_common_gamma_cancellation"] += 1
            assert determinant(gr[0]) / determinant(gr[1]) == (
                determinant(gram(ud)) / determinant(gram(ue)))
            checks["equal_rank_nominal_factor_cancels"] += 1

            for pivot in range(3):
                test = multiply(transpose(recovery), sparse_dual([2, 27, 25], counts, layers, pivot))
                actual_cross = [[csum(scale(h, fock_pair(jet(z, u[i]), jet(zp, v[j])))
                                      for u, v in zip(ud, test))
                                 for j in range(r)] for i in range(r)]
                cross = multiply(transpose(ud), test)
                assert actual_cross == [[scale(a, paired_price) for a in row] for row in cross]
                checks["literal_native_paired_coefficient_cross_table"] += 1

    # Actual compression onto the retained physical range is additional
    # to the componentwise nominal projection. All sparse pivots have the
    # same compressed dual and exactly the inverse retained Gram.
    gd = gram(ud)
    gd_inv = inverse(gd)
    projector = multiply(multiply(ud, gd_inv), transpose(ud))
    assert multiply(projector, projector) == projector == transpose(projector)
    integral_dual = transpose(multiply(crt_decoder([8, 9, 5], layers), recovery))
    assert integral(integral_dual)
    assert multiply(transpose(ud), integral_dual) == identity(r)
    assert gram(multiply(projector, integral_dual)) == gd_inv
    checks["integral_crt_dual_has_same_compression"] += 1
    for pivot in range(3):
        yd = multiply(transpose(recovery), sparse_dual([8, 9, 5], counts, layers, pivot))
        assert multiply(transpose(ud), yd) == identity(r)
        compressed = multiply(projector, yd)
        assert compressed == multiply(ud, gd_inv)
        assert gram(compressed) == gd_inv
        assert determinant(gd) * determinant(gram(compressed)) == 1
        checks["actual_compressed_dual_and_common_table_identity"] += 1
    assert gd == [[Q(464), Q(-51)], [Q(-51), Q(120)]]
    assert factorization(int(determinant(gd))) == {3: 1, 13: 1, 1361: 1}
    yd = multiply(transpose(recovery), sparse_dual([8, 9, 5], counts, layers, 0))
    for p in (13, 1361):
        assert all(not a or valuation(a, p) >= 0 for row in yd for a in row)
        assert min(valuation(a, p) for row in gd_inv for a in row if a) == -1
        checks["integral_dual_does_not_make_compressed_gram_integral"] += 1

    # Orthogonal remainder changes no tested alpha coefficient, but can
    # make the full norm arbitrarily larger. This rejects a false equality
    # between a projected block and an unspecified complete arithmetic germ.
    a, other = (2, 1), (3, 1)
    f, probe = {a: (Q(1), Q(0))}, {a: (Q(1), Q(0))}
    augmented = {**f, other: (Q(100), Q(0))}
    assert fock_pair(f, probe) == fock_pair(augmented, probe)
    assert fock_pair(augmented, augmented)[0] > fock_pair(f, f)[0]
    checks["projection_does_not_bound_unmeasured_remainder"] += 1

    # The scalar's finite valuation shifts every invariant factor.  A
    # common correction for qI and qB uses the intersection of their
    # integral preimages.  Removing the shared scalar leaves depth costs.
    for pivot in range(3):
        kept = [i for i in range(3) if i != pivot]
        change = transpose(submatrix(star([1, 1, 1], list(range(3))), kept, range(r)))
        change_inv = inverse(change)
        cross = multiply(transpose(xd), sparse_dual([2, 27, 25], counts, layers, pivot))
        ratios = [Q(4), Q(1, 3), Q(1, 5)]
        for p in (2, 3, 5, 7):
            orders = [valuation(ratios[i], p) for i in kept]
            for nu in (-2, -1, 0, 1, 2):
                scalar = Q(p) ** nu
                table = [[scalar * a for a in row] for row in cross]
                shifted = sorted(nu + v for v in orders)
                assert all(minor_order(table, p, k) == sum(shifted[:k]) for k in range(1, r + 1))
                exponents = [max(0, -nu, -nu - v) for v in orders]
                correction = multiply(multiply(change, diagonal([p ** e for e in exponents])), change_inv)
                for corrected in ([[scalar * a for a in row] for row in correction],
                                  multiply(table, correction)):
                    assert all(not a or valuation(a, p) >= 0 for row in corrected for a in row)
                assert valuation(determinant(correction), p) == sum(exponents)
                if nu <= 0:
                    assert sum(exponents) == -r * nu + sum(max(0, -v) for v in orders)
                checks["scalar_shifted_joint_integral_index"] += 1


def main():
    checks, rng = Counter(), Random(121620261129)
    prime_pool = [2, 3, 5, 7]
    # Include a nontrivial lower endpoint and nonuniform repeated layers.
    check_case(0, [2, 3, 2], [2, 3, 5], [3, 2, 1], [1, 3, 2], checks)
    check_case(3, [2, 1, 2], [3, 5, 7], [0, 2, 1], [2, 0, 3], checks)
    for _ in range(30):
        d = rng.randint(2, 4)
        check_case(rng.randint(0, 4), [rng.randint(1, 2) for _ in range(d)],
                   rng.sample(prime_pool, d), [rng.randint(0, 3) for _ in range(d)],
                   [rng.randint(0, 3) for _ in range(d)], checks)
    counterchecks(checks)
    coefficient_attachment_checks(checks)
    for key in sorted(checks):
        print(f"{key}: {checks[key]}")
    print("All exact finite diagnostics passed. Native signed estimate: OPEN.")


if __name__ == "__main__":
    main()
