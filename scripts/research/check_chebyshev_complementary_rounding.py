#!/usr/bin/env python3
"""Exact rational cycle rounding on complementary Chebyshev profiles.

The calibrated sample uses eta=41/1000, not the exact integral calibration.
Cycle direction is chosen by exact rational products; the final log check
is only a floating-point diagnostic.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, floor, isqrt, log, prod


def largest_prime_factors(n):
    a = [0] * (n + 1)
    for i in range(2, n + 1):
        if not a[i]:
            for j in range(i, n + 1, i):
                a[j] = i
    return a


def mobius_list(n):
    mu = [1] * (n + 1)
    for p in range(2, n + 1):
        if all(p % q for q in range(2, isqrt(p) + 1)):
            for j in range(p, n + 1, p):
                mu[j] *= -1
            for j in range(p*p, n + 1, p*p):
                mu[j] = 0
    return mu


MU = mobius_list(20)


def U(y):
    return sum(F(MU[j]) * (1/(j*y)-1) for j in range(1, int(1/y)+1))


def A(t):
    return 1/t-1 if t >= F(1, 2) else 2-A(1-t)


def B(t):
    return U(t/2)-A(t/2) if t >= F(1, 2) else -B(1-t)


def C(t):
    if t < F(1, 2):
        return -C(1-t)
    return ((U(t/4)-A(t/4)-B(t/2) if t >= F(2, 3) else F(0))
            + F(41, 1000)*max(F(0), 1-abs(12*t-7)))


def calibrated(k, m):
    t = F(k, m)
    return A(t)+(B(t) if k % 2 == 0 else 0)+(C(t) if k % 4 == 0 else 0)


def uniform(k, m):
    return 2*(1-F(k, m))


def round_graph(m, c, profile):
    fac = largest_prime_factors(m)

    def lab(a):
        return fac[a] if fac[a]**2 > m else 0

    ks = list(range(m//2+1, m))
    orig = [c*profile(k, m) for k in ks]
    floors = [floor(w) for w in orig]
    f = [w-a for w, a in zip(orig, floors)]
    edges = [(lab(m-k), lab(k), F(k, m-k)) for k in ks]
    div = defaultdict(F)
    for (u, v, _), z in zip(edges, f):
        div[u] -= z
        div[v] += z
    for p, v in list(div.items()):
        if p != 0 and v != floor(v):
            edges.append((p, 0, F(1)))
            f.append(v-floor(v))

    def cycle():
        adj = defaultdict(list)
        parent = {}

        def root(a):
            if a not in parent:
                parent[a] = a
            while a != parent[a]:
                a = parent[a]
            return a

        for j, ((u, v, _), z) in enumerate(zip(edges, f)):
            if z == 0 or z == 1:
                continue
            if u == v:
                return [(j, 1)]
            a, b = root(u), root(v)
            if a != b:
                parent[b] = a
                adj[u].append((v, j, 1))
                adj[v].append((u, j, -1))
            else:
                stack = [(v, [])]
                seen = {v}
                while stack:
                    s, path = stack.pop()
                    if s == u:
                        return [(j, 1)]+path
                    for t, i, sgn in adj[s]:
                        if t not in seen:
                            seen.add(t)
                            stack.append((t, path+[(i, sgn)]))
                raise AssertionError("missing spanning forest path")
        return None

    loops = 0
    while (cyc := cycle()) is not None:
        q = prod((edges[i][2]**sgn for i, sgn in cyc), start=F(1))
        if q > 1:
            cyc = [(i, -sgn) for i, sgn in cyc]
            q = 1/q
        assert q <= 1
        step = min(1-f[i] if s == 1 else f[i] for i, s in cyc)
        assert step > 0
        for i, s in cyc:
            f[i] += s*step
        loops += 1
    assert all(z in (0, 1) for z in f)
    b = [a+int(z) for a, z in zip(floors, f)]
    hv = defaultdict(F)
    hv2 = defaultdict(int)
    hv[lab(m//2)] += c
    hv2[lab(m//2)] += c
    for k, v, w in zip(ks, orig, b):
        assert 0 <= w <= 2*c and floor(v) <= w <= ceil(v)
        hv[lab(k)] += v
        hv[lab(m-k)] += 2*c-v
        hv2[lab(k)] += w
        hv2[lab(m-k)] += 2*c-w
    assert all(floor(v) <= hv2[p] <= ceil(v) for p, v in hv.items() if p)
    err = sum(float(w-v)*log(k/(m-k)) for k, v, w in zip(ks, orig, b))
    assert err < 1e-8
    if profile is uniform:
        for p in hv:
            if p:
                assert hv2[p] >= floor(c*(F(m, p)-1))
    return len(ks), len(hv)-1, loops


if __name__ == "__main__":
    counts = [0, 0, 0, 0]
    for m in range(40, 401, 4):
        for profile in (calibrated, uniform):
            c = isqrt(m)
            a, b, l = round_graph(m, c, profile)
            counts[0] += 1
            counts[1] += a
            counts[2] += b
            counts[3] += l
    print("profiles, complementary allocations, high-prime valuations, cycle steps:", counts)
    assert counts == [182, 19838, 7552, 19221]
