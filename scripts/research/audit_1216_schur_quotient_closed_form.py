#!/usr/bin/env python3
"""Independent exact audit of the #1216 saturated-quotient construction.

Exact integer / rational arithmetic only (fractions.Fraction, int); no SymPy,
no floating point.  Finite model checks, not an asymptotic proof.

Setting (research/NATIVE_NNS_SATURATED_QUOTIENT_COMPARISON.md at #1216 head
544c217): d nonempty layers with distinct prime labels p_i, physical counts
n_i >= 1, depth profiles D_i = p_i^beta_i, E_i = p_i^alpha_i, metric
<z,w> = sum_i n_i z_i w_i, K = {u in Z^d : sum u = 0},
L_D = diag(D) K, L_E = diag(E) K, W = L_D cap L_E.

Unlike the #1216 regression (which tests a cleared rational nullspace basis in
gcd coordinates), every check below is made on the ACTUAL lattices with
absolute exponents and random physical counts, and saturation is tested on a
full integer kernel basis, not on sample vectors.

  closed_form_covolume   detGram(L_D) = (prod n_i D_i^2) * sum_i 1/(n_i D_i^2)
  w_formula_in_both      the integer-kernel lattice diag(H) ker_Z[a;b] lies in
                         L_D and L_E (H = lcm(D,E))
  saturation_full_kernel every integer x in K with sum r_i x_i = 0 has
                         a_i | x_i (checked on a Z-basis of that kernel)
  basis_extension_D/E    W-basis + one vector f_D (resp. f_E) has the same Gram
                         determinant as L_D (resp. L_E): an actual basis
  schur_quotient_formula q_D^2 = t_D^2 / (|N_E|^2 sin^2 theta), same for E
  quotient_ratio_closed  q_D^2/q_E^2 = (B/A)^2 |N_D|^2/|N_E|^2
                                     = detGram(L_D)/detGram(L_E)
  sum_index_and_cyclic   Smith form of L_D+L_E inside diag(G)Z^d is
                         (1,...,1,g), g = gcd_{i<j}|b_i a_j - b_j a_i|
  sum_basis_determinant  |det(HNF basis of L_D+L_E)| = g * prod G_i
  joint_volume_identity  detGram(L_D) detGram(L_E) sin^2 theta
                           = detGram(W) * covol(L_D+L_E)^2
  gluing_log_bound       g <= exp(2 max|log r_i|), i.e. g <= max_{i,j} a_i b_j
  sympy_smith_crosscheck (only if SymPy is importable) Smith invariants agree

The point of the audit is the line `quotient_ratio_closed`: the ratio of the
two complementary quotient lengths is an explicit closed form in the two
exponent vectors and the counts n_i.  See
research/NATIVE_NNS_1216_SCHUR_QUOTIENT_REFEREE_AUDIT_20261129.md.
"""
from fractions import Fraction as Q
from functools import reduce
from math import gcd, lcm, prod
from random import Random
import sys


def ext_gcd(x, y):
    """Return (g, s, t) with s*x + t*y = g = gcd(x, y) >= 0."""
    s0, s1, t0, t1 = 1, 0, 0, 1
    a, b = x, y
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    if a < 0:
        a, s0, t0 = -a, -s0, -t0
    return a, s0, t0


def column_echelon(M):
    """Unimodular column reduction.

    M: list of r rows of length d (ints).  Returns (MU, U, rank) with U
    unimodular d x d, MU = M*U whose last d-rank columns vanish.
    The last d-rank columns of U are a Z-basis of ker_Z(M); the first
    `rank` columns of MU are a Z-basis of the column lattice of M.
    """
    r, d = len(M), len(M[0])
    A = [row[:] for row in M]
    U = [[int(i == j) for j in range(d)] for i in range(d)]
    piv = 0
    for i in range(r):
        if piv >= d:
            break
        for k in range(piv + 1, d):
            x, y = A[i][piv], A[i][k]
            if y == 0:
                continue
            g, s, t = ext_gcd(x, y)
            # [col_piv, col_k] <- [col_piv, col_k] @ [[s, -y/g], [t, x/g]]
            yg, xg = y // g, x // g
            for Mat in (A, U):
                for row in Mat:
                    cp, ck = row[piv], row[k]
                    row[piv] = s * cp + t * ck
                    row[k] = -yg * cp + xg * ck
        if A[i][piv] != 0:
            piv += 1
    return A, U, piv


def int_kernel_basis(M):
    _, U, rank = column_echelon(M)
    d = len(U)
    return [[U[i][j] for i in range(d)] for j in range(rank, d)]


def column_lattice_basis(M):
    MU, _, rank = column_echelon(M)
    return [[MU[i][j] for i in range(len(MU))] for j in range(rank)]


def det_int(M):
    """Bareiss fraction-free determinant of a square integer matrix."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def gram_det(vectors, n):
    """Exact Gram determinant of integer vectors in the metric diag(n)."""
    G = [[sum(ni * u * v for ni, u, v in zip(n, x, y)) for y in vectors]
         for x in vectors]
    return det_int(G)


def smith_invariants(M):
    """Smith invariants (nonzero diagonal) of an integer matrix."""
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    out = []
    t = 0
    while t < min(m, n):
        cand = [(abs(A[i][j]), i, j) for i in range(t, m) for j in range(t, n)
                if A[i][j] != 0]
        if not cand:
            break
        _, i0, j0 = min(cand)
        A[t], A[i0] = A[i0], A[t]
        for row in A:
            row[t], row[j0] = row[j0], row[t]
        while True:
            p = A[t][t]
            for i in range(t + 1, m):
                q = A[i][t] // p
                if q:
                    A[i] = [u - q * v for u, v in zip(A[i], A[t])]
            for j in range(t + 1, n):
                q = A[t][j] // p
                if q:
                    for row in A:
                        row[j] -= q * row[t]
            rest = [(abs(A[i][t]), i, t) for i in range(t + 1, m) if A[i][t]]
            rest += [(abs(A[t][j]), t, j) for j in range(t + 1, n) if A[t][j]]
            if rest:
                _, i0, j0 = min(rest)
                A[t], A[i0] = A[i0], A[t]
                for row in A:
                    row[t], row[j0] = row[j0], row[t]
                continue
            bad = next(((i, j) for i in range(t + 1, m)
                        for j in range(t + 1, n) if A[i][j] % p), None)
            if bad is None:
                break
            A[t] = [u + v for u, v in zip(A[t], A[bad[0]])]
        out.append(abs(A[t][t]))
        t += 1
    return out


def star_basis(diagv):
    """Columns diag(v)(e_j - e_0), j = 1..d-1, as vectors."""
    d = len(diagv)
    return [[(-diagv[0] if i == 0 else diagv[i] if i == j else 0)
             for i in range(d)] for j in range(1, d)]


def ext_gcd_list(zs):
    """Coefficients c with sum c_j z_j = gcd(zs) >= 0."""
    g, coeffs = 0, []
    for z in zs:
        g2, s, t = ext_gcd(g, z)
        coeffs = [s * c for c in coeffs] + [t]
        g = g2
    return g, coeffs


def audit(trials=1500, seed=20261129):
    rng = Random(seed)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    checks = dict.fromkeys([
        "closed_form_covolume", "w_formula_in_both", "saturation_full_kernel",
        "basis_extension_D", "basis_extension_E", "schur_quotient_formula",
        "quotient_ratio_closed", "sum_index_and_cyclic",
        "sum_basis_determinant", "joint_volume_identity", "gluing_log_bound",
        "sympy_smith_crosscheck"], 0)
    try:
        from sympy import Matrix, ZZ
        from sympy.matrices.normalforms import smith_normal_form
    except Exception:  # pragma: no cover - optional
        smith_normal_form = None
    instances = 0
    while instances < trials:
        d = rng.randint(2, 6)
        ps = rng.sample(primes, d)
        beta = [rng.randint(0, 5) for _ in ps]
        alpha = [rng.randint(0, 5) for _ in ps]
        if beta == alpha:
            continue                      # constant ratio <=> identical
        n = [rng.randint(1, 9) for _ in ps]
        D = [p ** e for p, e in zip(ps, beta)]
        E = [p ** e for p, e in zip(ps, alpha)]
        G = [gcd(x, y) for x, y in zip(D, E)]
        H = [lcm(x, y) for x, y in zip(D, E)]
        a = [e // g for e, g in zip(E, G)]
        b = [x // g for x, g in zip(D, G)]
        r = [Q(x, y) for x, y in zip(D, E)]
        A, B = prod(a), prod(b)
        instances += 1

        LD, LE = star_basis(D), star_basis(E)
        gD, gE = gram_det(LD, n), gram_det(LE, n)

        # closed-form covolume (Cauchy-Binet; star minors are +-1)
        for V, gV in ((D, gD), (E, gE)):
            cf = prod(ni * v * v for ni, v in zip(n, V)) * \
                sum(Q(1, ni * v * v) for ni, v in zip(n, V))
            assert cf == gV, (V, n)
        checks["closed_form_covolume"] += 2

        # W = diag(H) ker_Z [a; b]
        kerT = int_kernel_basis([a, b])
        assert len(kerT) == d - 2
        Wb = [[h * t for h, t in zip(H, tv)] for tv in kerT]
        for w in Wb:
            xD = [Q(wi, Di) for wi, Di in zip(w, D)]
            xE = [Q(wi, Ei) for wi, Ei in zip(w, E)]
            assert all(q.denominator == 1 for q in xD + xE)
            assert sum(xD) == 0 and sum(xE) == 0
        checks["w_formula_in_both"] += 1

        # full-kernel saturation: Z-basis of {x : sum x = 0, sum r x = 0}
        rowr = [A * ri for ri in r]
        assert all(q.denominator == 1 for q in rowr)
        kerK = int_kernel_basis([[1] * d, [int(q) for q in rowr]])
        assert len(kerK) == d - 2
        for xv in kerK:
            assert all(xi % ai == 0 for xi, ai in zip(xv, a))
        rowrE = [B / ri for ri in r]
        kerKE = int_kernel_basis([[1] * d, [int(q) for q in rowrE]])
        for yv in kerKE:
            assert all(yi % bi == 0 for yi, bi in zip(yv, b))
        checks["saturation_full_kernel"] += 2

        # normals in the counting metric: N_V = (1/(n_i V_i)); |N_V|^2 etc.
        nD = sum(Q(1, ni * x * x) for ni, x in zip(n, D))
        nE = sum(Q(1, ni * x * x) for ni, x in zip(n, E))
        nDE = sum(Q(1, ni * x * y) for ni, x, y in zip(n, D, E))
        sin2 = 1 - nDE * nDE / (nD * nE)
        assert 0 < sin2 <= 1

        gW = gram_det(Wb, n)

        # quotient generators: f_E maps L_D onto t_D Z with kernel W
        zD = [int(A * (r[j] - r[0])) for j in range(1, d)]
        g_D, cD = ext_gcd_list(zD)
        xD = [0] * d
        for j, cj in enumerate(cD, start=1):
            xD[j] += cj
            xD[0] -= cj
        fD = [Di * xi for Di, xi in zip(D, xD)]
        tD = Q(g_D, A)
        assert sum(Q(v, Ei) for v, Ei in zip(fD, E)) == tD
        assert gram_det(Wb + [fD], n) == gD
        checks["basis_extension_D"] += 1

        rinv = [1 / q for q in r]
        zE = [int(B * (rinv[j] - rinv[0])) for j in range(1, d)]
        g_E, cE = ext_gcd_list(zE)
        xE = [0] * d
        for j, cj in enumerate(cE, start=1):
            xE[j] += cj
            xE[0] -= cj
        fE = [Ei * xi for Ei, xi in zip(E, xE)]
        tE = Q(g_E, B)
        assert sum(Q(v, Di) for v, Di in zip(fE, D)) == tE
        assert gram_det(Wb + [fE], n) == gE
        checks["basis_extension_E"] += 1

        # Schur quotient lengths
        qD2, qE2 = Q(gD, gW), Q(gE, gW)
        assert qD2 == tD * tD / (nE * sin2)
        assert qE2 == tE * tE / (nD * sin2)
        checks["schur_quotient_formula"] += 2

        # the closed form of the "remaining signed comparison"
        assert qD2 / qE2 == Q(B, A) ** 2 * nD / nE == Q(gD, gE)
        checks["quotient_ratio_closed"] += 1

        # gluing index g of L_D+L_E in diag(G) Z^d
        g = reduce(gcd, (abs(b[i] * a[j] - b[j] * a[i])
                         for i in range(d) for j in range(i)), 0)
        assert g == g_D == g_E and gcd(g, A * B) == 1
        gens_gcd = [list(c) for c in zip(*(star_basis(b) + star_basis(a)))]
        inv = smith_invariants(gens_gcd)
        assert inv[:-1] == [1] * (d - 1) and inv[-1] == g and len(inv) == d
        checks["sum_index_and_cyclic"] += 1
        if smith_normal_form is not None and instances % 5 == 0:
            S = smith_normal_form(Matrix(gens_gcd), domain=ZZ)
            assert [abs(int(S[i, i])) for i in range(d)] == inv
            checks["sympy_smith_crosscheck"] += 1

        gens = [list(c) for c in zip(*(LD + LE))]
        basis = column_lattice_basis(gens)
        assert len(basis) == d
        detB = abs(det_int([list(c) for c in zip(*basis)]))
        assert detB == g * prod(G)
        checks["sum_basis_determinant"] += 1

        covol2_sum = detB * detB * prod(n)
        assert gD * gE * sin2 == gW * covol2_sum
        checks["joint_volume_identity"] += 1

        assert g <= max(a[i] * b[j] for i in range(d) for j in range(d))
        checks["gluing_log_bound"] += 1

    return instances, checks


if __name__ == "__main__":
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    inst, checks = audit(trials)
    print("instances", inst)
    for k, v in checks.items():
        print(f"  {k:24s} {v}")
    print("total", sum(checks.values()))
