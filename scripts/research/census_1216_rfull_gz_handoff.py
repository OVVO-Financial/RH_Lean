#!/usr/bin/env python3
"""Numerical census of the #1216 "signed quotient comparison" on the actual
calibrated split-factorial certificate.  Requires NumPy and mpmath.

This is a finite numerical diagnostic (float64 for the address weights and
log sums, mpmath for the calibration integrals), NOT a proof and NOT an
asymptotic statement.

Objects, exactly as in research/SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md
sections 2-5 and research/NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md
section 5 (both at #1216 head 544c217):

  m = 4 floor(x/4), n = m/2, c = floor(sqrt x),
  T_m(k) = A(k/m) + 1_{2|k} B(k/m) + 1_{4|k} C(k/m),  C = C_0 + eta D,
  b_k = floor(c T_m(k)) (n < k < m),
  J = n^c prod_{n<k<m} k^{b_k} (m-k)^{2c-b_k},
  P* = {p prime : p^2 >= x, p + 1 <= x},
  d_p = floor(c x / p) - c,  h_p = v_p(J),
  beta_p - alpha_p = floor((h_p - 6)_+ / 6) - floor(d_p / 6),
  log R_full(x) = sum_{p in P*} (beta_p - alpha_p) log p,
  G_z(x) = sum_{n<=x} Lambda(n)(x/n - 1) - x log x + (1+gamma) x.

By #1216 section 3 the summed rank-one Schur quotient comparison over the
physical population equals (6/c) log R (served part) up to the complementary
normal price; with the unserved labels restored it is (6/c) log R_full.
The paper handoff claims  G_z(x) = -(6/c) log R_full(x) + O(sqrt(x) log x).

Printed per x:
  Gz/sqrt(x)            the target quantity at RH scale
  Q6/sqrt(x)            Q6 := (6/c) log R_full(x)   (summed signed quotient)
  sumE/sqrt(x)          unrounded reading sum_{p in P*} E(p/m) log p
  (Gz+Q6)/sqrt(x)log x  normalized handoff residual
  6 theta*/(c sqrt x)   the fixed "-6" removal: theta* = sum_{p in P*} log p
  (Gz+Q6+6theta*/c)/sqrt(x)   residual after that deterministic offset
  (Gz+sumE)/sqrt(x)     unrounded identity residual (paper: O(sqrt x))
  mass+/x, mass-/x      the two signed masses (6/c) sum (beta-alpha)_{+/-} log p
  E+/x, E-/x            unrounded masses sum_{p in P*} E_{+/-}(p/m) log p
                        (paper: each is kappa m + o(m), kappa = int_0^{1/6} E_+)
  adv/x                 the half-capacity profile of the sparse-anchor note
                        on (x/3, x/2): beta=d-floor(d/2), alpha=d, which
                        satisfies every lemma of #1216 sections 1-3.
Also: max_p |(6/c)(beta_p-alpha_p) - E(p/m)| / (m/(cp) + 1/c + 1/p),
and the odd-divisor identity sum_r T_m(r d) = m/d - 1 on m/6 <= d <= m.
"""
import math
import sys

import mpmath as mp
import numpy as np

MU = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1, 8: 0, 9: 0, 10: 1,
      11: -1, 12: 0}


# ---------- scalar (mpmath) versions, for the calibration integrals ----------
def s_L(y):
    return max(1 / y - 1, 0) if y > 0 else mp.inf


def s_U(y):
    assert y >= mp.mpf(1) / 12
    return sum(MU[j] * s_L(j * y) for j in range(1, 13) if j * y < 1)


def s_A(t):
    return 1 / t - 1 if t >= 0.5 else 3 - 1 / (1 - t)


def s_Bu(t):
    return s_U(t / 2) - s_A(t / 2)


def s_B(t):
    return s_Bu(t) if t >= 0.5 else -s_Bu(1 - t)


def s_C0u(t):
    return 0 if t <= mp.mpf(2) / 3 else s_U(t / 4) - s_A(t / 4) - s_B(t / 2)


def s_Du(t):
    return max(1 - abs(12 * t - 7), 0)


def calibrate(dps=30):
    mp.mp.dps = dps
    br = [mp.mpf(1) / 2, mp.mpf(7) / 12, mp.mpf(2) / 3, mp.mpf(4) / 5, 1]

    def I(f):
        return mp.quad(lambda t: f(t) * mp.log(t / (1 - t)), br)

    IA, IB, IC0, ID = I(s_A), I(s_Bu), I(s_C0u), I(s_Du)
    eta = 4 * (mp.log(2) - mp.euler - IA - IB / 2 - IC0 / 4) / ID
    return eta, (IA, IB, IC0, ID)


# ---------- vectorized (NumPy) versions ----------
def v_L(y):
    with np.errstate(divide="ignore"):
        return np.maximum(1.0 / y - 1.0, 0.0)


def v_U(y):
    out = np.zeros_like(y)
    for j, mu in MU.items():
        if mu:
            out += mu * v_L(j * y)
    return out


def v_A(t):
    return np.where(t >= 0.5, 1.0 / np.maximum(t, 1e-300) - 1.0,
                    3.0 - 1.0 / np.maximum(1.0 - t, 1e-300))


def v_Bu(t):
    return v_U(t / 2) - v_A(t / 2)


def v_B(t):
    return np.where(t >= 0.5, v_Bu(np.maximum(t, 0.5)),
                    -v_Bu(np.maximum(1.0 - t, 0.5)))


def v_C0u(t):
    tt = np.maximum(t, 2.0 / 3.0)
    val = v_U(tt / 4) - v_A(tt / 4) - v_B(tt / 2)
    return np.where(t <= 2.0 / 3.0, 0.0, val)


def v_C0(t):
    return np.where(t >= 0.5, v_C0u(np.maximum(t, 0.5)),
                    -v_C0u(np.maximum(1.0 - t, 0.5)))


def v_Du(t):
    return np.maximum(1.0 - np.abs(12.0 * t - 7.0), 0.0)


def v_D(t):
    return np.where(t >= 0.5, v_Du(t), -v_Du(1.0 - t))


def v_T(k, m, eta):
    t = k / m
    return (v_A(t) + (k % 2 == 0) * v_B(t)
            + (k % 4 == 0) * (v_C0(t) + eta * v_D(t)))


def v_V(y, eta):
    """V(y) = A(y) + B(2y) + C(4y), each component zero outside [0,1]."""
    out = np.where(y <= 1, v_A(np.minimum(y, 1.0)), 0.0)
    y2, y4 = 2 * y, 4 * y
    out += np.where(y2 <= 1, v_B(np.minimum(y2, 1.0)), 0.0)
    out += np.where(y4 <= 1, v_C0(np.minimum(y4, 1.0))
                    + eta * v_D(np.minimum(y4, 1.0)), 0.0)
    return out


def v_E(p, m, eta):
    """E(p/m) = sum_r V(r p/m) - (m/p - 1) for p <= m, and 0 for p > m.

    p must be sorted ascending; the primes with r p <= m form a prefix."""
    pf = p.astype(np.float64)
    acc = np.zeros_like(pf)
    r = 1
    while True:
        top = int(np.searchsorted(p, m // r, side="right"))
        if top == 0:
            break
        acc[:top] += v_V(r * pf[:top] / m, eta)
        r += 1
    return np.where(pf <= m, acc - (m / pf - 1.0), 0.0)


# ---------- arithmetic tables ----------
def tables(N):
    is_p = np.ones(N + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, math.isqrt(N) + 1):
        if is_p[i]:
            is_p[i * i::i] = False
    primes = np.nonzero(is_p)[0]
    lpf = np.zeros(N + 1, dtype=np.int64)       # largest prime factor
    for p in primes:
        lpf[p::p] = p
    lam = np.zeros(N + 1)
    for p in primes:
        lp, q = math.log(p), int(p)
        while q <= N:
            lam[q] = lp
            q *= p
    return primes, lpf, lam


def one_x(x, eta, primes, lpf, lam, check_identity=False):
    m = 4 * (x // 4)
    n = m // 2
    c = math.isqrt(x)
    k = np.arange(n + 1, m, dtype=np.int64)
    Tk = v_T(k.astype(np.float64), float(m), eta)
    bk = np.floor(c * Tk).astype(np.int64)
    assert bk.min() >= 0 and bk.max() <= 2 * c

    # h_p = v_p(J) for p^2 >= x: at most one such prime divides an address
    h = np.zeros(x + 1)
    for idx, wts in ((lpf[k], bk), (lpf[m - k], 2 * c - bk)):
        sel = idx * idx >= x
        h += np.bincount(idx[sel], weights=wts[sel].astype(np.float64),
                         minlength=x + 1)
    if lpf[n] * lpf[n] >= x:
        h[lpf[n]] += c

    P = primes[(primes * primes >= x) & (primes + 1 <= x)]
    hp = h[P].astype(np.int64)
    dp = (c * x) // P - c
    diff = np.maximum(hp - 6, 0) // 6 - dp // 6          # beta_p - alpha_p
    logp = np.log(P.astype(np.float64))
    Q6 = 6.0 / c * math.fsum(diff * logp)
    theta_star = math.fsum(logp)
    mass_p = 6.0 / c * math.fsum(np.maximum(diff, 0) * logp)
    mass_m = 6.0 / c * math.fsum(np.maximum(-diff, 0) * logp)

    Ep = v_E(P, m, eta)
    sumE = math.fsum(Ep * logp)
    Ep_p = math.fsum(np.maximum(Ep, 0) * logp)
    Ep_m = math.fsum(np.maximum(-Ep, 0) * logp)
    dev = np.abs(6.0 / c * diff - Ep) / (m / (c * P) + 1.0 / c + 1.0 / P)

    nn = np.arange(1, x + 1, dtype=np.float64)
    S = math.fsum(lam[1:x + 1] * (x / nn - 1.0))
    Gz = S - x * math.log(x) + (1.0 + float(mp.euler)) * x

    adv_P = P[(3 * P > x) & (2 * P < x)]
    adv = 6.0 / c * math.fsum(-(((c * x) // adv_P - c) // 2)
                              * np.log(adv_P.astype(np.float64)))

    ident = None
    if check_identity:
        dd = np.arange(1, m + 1, dtype=np.int64)
        dd = dd[(dd % 2 == 1) & (6 * dd >= m)]
        tot = np.zeros(dd.size)
        rr = 1
        while True:
            mask = rr * dd < m
            if not mask.any():
                break
            kk = (rr * dd[mask]).astype(np.float64)
            tot[mask] += v_T(kk, float(m), eta)
            rr += 1
        ident = float(np.max(np.abs(tot - (m / dd - 1.0))))
    return dict(x=x, c=c, Gz=Gz, Q6=Q6, sumE=sumE, theta=theta_star,
                Ep_p=Ep_p, Ep_m=Ep_m,
                mass_p=mass_p,
                mass_m=mass_m, adv=adv, dev=float(dev.max()), ident=ident,
                nP=int(P.size))


def main(xs):
    eta, Is = calibrate()
    print("calibration integrals I(A), I(B), I(C0), I(D) =",
          ", ".join(mp.nstr(v, 12) for v in Is))
    print("eta =", mp.nstr(eta, 15),
          "(paper enclosure 0.04057 < eta < 0.04149)")
    eta = float(eta)
    primes, lpf, lam = tables(max(xs))
    hdr = ("x", "c", "Gz/sqx", "Q6/sqx", "sumE/sqx", "(Gz+Q6)/sqxlogx",
           "6theta*/(c sqx)", "(Gz+Q6+6th/c)/sqx", "(Gz+sumE)/sqx",
           "mass+/x", "mass-/x", "E+/x", "E-/x", "adv/x", "maxdev", "ident")
    print(" ".join(f"{h:>15s}" for h in hdr))
    for x in xs:
        R = one_x(x, eta, primes, lpf, lam, check_identity=(x <= 2_000_000))
        sq, lg = math.sqrt(x), math.log(x)
        row = (x, R["c"], R["Gz"] / sq, R["Q6"] / sq, R["sumE"] / sq,
               (R["Gz"] + R["Q6"]) / (sq * lg),
               6 * R["theta"] / (R["c"] * sq),
               (R["Gz"] + R["Q6"] + 6 * R["theta"] / R["c"]) / sq,
               (R["Gz"] + R["sumE"]) / sq,
               R["mass_p"] / x, R["mass_m"] / x, R["Ep_p"] / x, R["Ep_m"] / x,
               R["adv"] / x, R["dev"],
               R["ident"] if R["ident"] is not None else float("nan"))
        print(" ".join(f"{v:>15d}" if isinstance(v, int) else f"{v:>15.6g}"
                       for v in row))
        sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) > 1:
        xs = [int(float(a)) for a in sys.argv[1:]]
    else:
        xs = [10_000, 30_011, 100_003, 300_007, 1_000_003, 3_000_017,
              10_000_019]
    main(xs)
