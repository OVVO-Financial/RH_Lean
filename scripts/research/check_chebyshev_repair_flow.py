#!/usr/bin/env python3
"""Exact finite checks of the complete complementary repair-flow cuts.

The real-target experiment uses integer capacities after multiplication by
the product of all high primes. No floating-point LP or logarithmic decision
is used. Its success is finite evidence, not a proof of the universal cut
inequality. The large prime-pair example is an exact cut obstruction.
"""

from collections import deque
from fractions import Fraction as F
from math import ceil, isqrt, prod

from check_chebyshev_complementary_rounding import largest_prime_factors, round_graph


class Dinic:
    def __init__(self, n):
        self.g = [[] for _ in range(n)]

    def edge(self, u, v, capacity):
        assert capacity >= 0
        forward = [v, len(self.g[v]), capacity, capacity]
        backward = [u, len(self.g[u]), 0, 0]
        self.g[u].append(forward)
        self.g[v].append(backward)
        return forward

    def run(self, source, sink, total):
        result = 0
        while result < total:
            level = [-1] * len(self.g)
            level[source] = 0
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v, _, cap, _ in self.g[u]:
                    if cap and level[v] < 0:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[sink] < 0:
                break
            pointer = [0] * len(self.g)

            def send(u, amount):
                if u == sink:
                    return amount
                while pointer[u] < len(self.g[u]):
                    e = self.g[u][pointer[u]]
                    v, rev, cap, _ = e
                    if cap and level[v] == level[u] + 1:
                        sent = send(v, min(amount, cap))
                        if sent:
                            e[2] -= sent
                            self.g[v][rev][2] += sent
                            return sent
                    pointer[u] += 1
                return 0

            while result < total:
                sent = send(source, total - result)
                if not sent:
                    break
                result += sent
        return result


def population(m):
    assert m >= 8 and m % 4 == 0
    factors = largest_prime_factors(m)
    primes = [p for p in range(isqrt(m) + 1, m) if factors[p] == p]

    def label(a):
        return factors[a] if factors[a] ** 2 > m else 0

    pairs = [(k, label(m - k), label(k)) for k in range(m // 2 + 1, m)]
    return primes, label, pairs


def solve(m, scale, targets):
    """Use integer capacities; return all original upper-address allocations."""
    primes, label, pairs = population(m)
    demand = {p: targets[p] for p in primes}
    demand[0] = scale * (m - 1) - sum(demand.values())
    demand[label(m // 2)] -= scale
    active = []
    allocation = {}
    for k, u, v in pairs:
        if u == v:
            demand[u] -= 2 * scale
            allocation[k] = scale
        else:
            active.append((k, u, v))
    if any(b < 0 for b in demand.values()):
        return None
    vertices = {p: 2 + len(active) + i for i, p in enumerate([0] + primes)}
    net = Dinic(2 + len(active) + len(vertices))
    total = 2 * scale * len(active)
    assert sum(demand.values()) == total
    readings = []
    for i, (k, u, v) in enumerate(active):
        node = 2 + i
        net.edge(0, node, 2 * scale)
        net.edge(node, vertices[u], total + 1)
        readings.append((k, net.edge(node, vertices[v], total + 1)))
    for v, b in demand.items():
        net.edge(vertices[v], 1, b)
    if net.run(0, 1, total) != total:
        return None
    for k, edge in readings:
        allocation[k] = edge[3] - edge[2]
    assert all(0 <= b <= 2 * scale for b in allocation.values())
    actual = {p: 0 for p in [0] + primes}
    actual[label(m // 2)] += scale
    for k, u, v in pairs:
        actual[u] += 2 * scale - allocation[k]
        actual[v] += allocation[k]
    assert all(actual[p] == targets[p] for p in primes)
    return allocation


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_pair_obstruction(p, q):
    assert is_prime(p) and is_prime(q) and p < q
    m = p + q
    c = isqrt(m)
    assert m % 4 == 0 and p * p > m and q + 1 <= m
    assert 0 < c * (q - p) < p
    dp = c * m // p - c
    dq = c * m // q - c
    assert (dp, dq) == (c, c - 1)
    assert dp + dq < 2 * c
    return m, c, dp, dq


def main():
    assert prime_pair_obstruction(49_999, 50_021) == (100_020, 316, 316, 315)
    assert prime_pair_obstruction(49_999_991, 50_000_017) == (
        100_000_008, 10_000, 10_000, 9_999
    )
    ps, _, _ = population(100)
    assert solve(100, 10, {p: 1000 // p - 10 for p in ps}) is None
    _, label, pairs = population(100)
    subset = {11, 67, 89}
    deficit = sum((F(ceil(F(100, p))) - F(100, p) for p in subset), F(0))
    boundary = sum((u in subset) != (v in subset) for _, u, v in pairs)
    forest_exits = sum(label(100 - ((100 - 1) // p) * p) not in subset for p in subset)
    assert deficit > 2 and boundary == 7 and forest_exits == 1

    counts = [0, 0, 0, 0]
    floor_failures = 0
    for m in range(40, 401, 4):
        ps, _, _ = population(m)
        denominator = prod(ps)
        targets = {p: denominator * (m - p) // p for p in ps}
        raw = solve(m, denominator, targets)
        assert raw is not None
        profile = {k: F(b, denominator) for k, b in raw.items()}
        c = isqrt(m)
        a, v, steps = round_graph(m, c, lambda k, _: profile[k])
        counts[0] += 1
        counts[1] += a
        counts[2] += v
        counts[3] += steps
        # Universal ceiling targets follow from the real cut inequality on
        # this finite instance. Their existence does not bound their norm.
        ceiling = {p: ceil(F(c * (m - p), p)) for p in ps}
        assert solve(m, c, ceiling) is not None
        floor_targets = {p: c * m // p - c for p in ps}
        floor_failures += solve(m, c, floor_targets) is None
    print("exact real-target flows, original pairs, high readings, rounding steps:", counts)
    print("floor-target infeasibilities in the same 91 finite populations:", floor_failures)
    print("large exact floor-target cut obstructions: 2")
    print("Universal real-target cuts: sine-weight proof in the companion note.")
    print("Economical real norm for an exact-target flow: NOT PROVED")


if __name__ == "__main__":
    main()
