# Exact cuts for the original complementary Chebyshev repair

Date: 2026-11-30. Scope: the existing #1216 native arithmetic frontier.

This note proves an exact finite characterization of repair inside the
original complementary allocations and gives an obstruction to an exact
floor-target repair, even at a large original real-clock scale. It also
shows precisely when incidence rounding would make a repaired flow cheap
at both the large-prime and small-prime coordinates. It proves no new
square-root bound for the signed arithmetic source and adds no conditional
RH endpoint. The source-derived Chebyshev/Li return keeps its separate
[existing verification receipt](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md).

## 1. Keep the literal addresses and capacities

Let `m >= 8` be divisible by four, let `n=m/2`, and let `c` be a positive
integer. On the original upper addresses `n<k<m`, take integers
`0 <= b_k <= 2c` and the actual integer

\[
 J_b=n^c\prod_{n<k<m}k^{b_k}(m-k)^{2c-b_k}.
 \tag{1.1}
\]

Let `P={p prime: sqrt(m)<p<m}`. Every address `1<=a<m` has at most one
prime divisor in `P`, and that divisor occurs to its first power. Label
the address by that prime, or by `0` when it has none. Each original pair
`{k,m-k}` is an edge between its two labels. Keep parallel edges and loops;
the midpoint is a separate contribution of `c` to its own label.

For a set of vertices `S`, write `I(S)` for the number of original edges
with both ends in `S`, and `B(S)` for the number with exactly one end in
`S`. A loop contributes one to `I(S)` and zero to `B(S)`. There is no
deletion of low-label edges or of unserved high primes.

## 2. Complete cut characterization

Prescribe nonnegative integer high-prime valuations `t_p`. Set

\[
 t_0=c(m-1)-\sum_{p\in P}t_p,\qquad
 d_v=t_v-c\mathbf1_{v=\operatorname{label}(n)}.
\]

The artificial label `0` counts allocation multiplicity, not a prime
valuation or a logarithmic norm. The formula simply keeps the total
address multiplicity, which is always `c(m-1)` in (1.1).

**Finite flow theorem.** A realization of all the prescribed valuations
by (1.1) exists if and only if, for every vertex set `S`,

\[
 \sum_{v\in S}d_v\ \ge\ 2c I(S).                  \tag{2.1}
\]

The same statement holds over the reals for real allocations and real
demands. In particular (2.1) includes singleton nonnegativity and loop
requirements; they must not be omitted.

Necessity follows because an internal edge contributes its full `2c`
to `S`. For sufficiency, form a bipartite network: a source supplies
`2c` to each original edge, that edge sends its supply to either of its
endpoint vertices, and each vertex sends its demand `d_v` to the sink.
Total demand is `c(m-2)`, exactly the total edge supply. The max-flow
cut conditions are

\[
 \sum_{v\in S}d_v\le 2c\bigl(I(S)+B(S)\bigr).
\]

These are (2.1) applied to the complement of `S`, using the total mass.
Integral capacities give an integral maximum flow. Reading the amount
sent to the upper address gives `b_k`. A loop has a fixed contribution
and may be removed after subtracting `2c` from its vertex demand.

This is a condition on **all subsets of the original labels**. Testing
only individual primes, the whole population, or prime-pair cuts is not
sufficient in a general network.

## 3. The actual ramp gives an explicit weighted boundary condition

For `p in P`, define

\[
 n_p=\left\lfloor\frac{m-1}{p}\right\rfloor,
 \qquad
 a_p=n_p-\left(\frac mp-1\right)
     =\left\lceil\frac mp\right\rceil-\frac mp.
\]

Thus `0<=a_p<1`, including `a_p=0` when `p` divides `m`. For every
`S subset P`, disjointness of the high-prime address populations gives
the exact incidence identity

\[
 \sum_{p\in S}n_p=2I(S)+B(S)
              +\mathbf1_{\operatorname{label}(n)\in S}.
 \tag{3.1}
\]

Consequently, the real targets

\[
 t_p^{\mathbb R}=c(m/p-1)
\]

are simultaneously realizable if and only if

\[
 \boxed{B(S)\ge\sum_{p\in S}a_p\quad\text{for every }S\subseteq P.}
 \tag{3.2}
\]

Indeed, substituting (3.1) into (2.1) gives (3.2). The other cuts follow
from the automatic upper inequalities: `t_p^R<=c n_p`, so a high-label
set receives at most `c` times its number of incidences, which is at most
the full amount available from its internal and boundary edges. Cuts
containing `0` are equivalent to those upper inequalities.

For the **literal floor targets** of the native repair,

\[
 t_p^- = \lfloor cm/p\rfloor-c
       =c n_p-\lceil c a_p\rceil,
\]

the exact condition is instead

\[
 \boxed{cB(S)\ge\sum_{p\in S}\lceil ca_p\rceil
        \quad\text{for every }S\subseteq P.}       \tag{3.3}
\]

For ceiling targets `t_p^+=ceil(c(m/p-1))`, replace `ceil(ca_p)` in
(3.3) by `floor(ca_p)`. Thus a proof of (3.2) would give integral
realizability of all ceiling targets. It would not, by itself, price
the real logarithm of that chosen realization.

No proof of the universal arithmetic inequality (3.2) is asserted here.
It is now an explicit finite arithmetic statement; it is not supplied
by total unimodularity alone.

## 4. An exact floor-target flow is sometimes impossible

Suppose two high primes satisfy `p<q`, `p+q=m`. Their original
complementary pair contributes

\[
 p^{2c-b_q}q^{b_q}
\]

to every (1.1), so necessarily `v_p(J_b)+v_q(J_b)>=2c`. Other addresses
can only increase this sum. If additionally

\[
 0<c(q-p)<p,
\]

then

\[
 \lfloor cm/p\rfloor-c=c,
 \qquad
 \lfloor cm/q\rfloor-c=c-1.
\]

The demanded sum is `2c-1`, contradicting the internal-edge cut.

For a large exact example take

\[
 p=49{,}999{,}991,\quad q=50{,}000{,}017,\quad
 x=m=100{,}000{,}008,\quad c=10{,}000.
\]

Both numbers are prime, `4|m`, `m=4 floor(x/4)`, `c=floor(sqrt(x))`,
and both labels belong to the complete original high set
`P*={p prime: p^2>=x, p+1<=x}`. The desired valuations are `10,000`
and `9,999`; their common original pair requires a total at least
`20,000`. This is an arithmetic allocation example on the original
scale and full address population. It makes no assertion about a
separately selected PageN host or its served prime subset.

The [signed integer repair](NATIVE_CHEBYSHEV_SIGNED_REPAIR_SOURCE_ECONOMY_20261129.md)
`J^sharp=(J_new/B_rep)A_rep` still exists and has its stated valuations.
What fails in this example is an additional demand that this exact
integer be realized by changing only the original complementary
allocations. The existing signed determinant comparison does not need
that additional demand. The smallest repair of this particular cut
is one valuation unit; it is not evidence that all simultaneous cuts
can be repaired for free.

## 5. What simultaneous rounding would prove, with both costs retained

Suppose a real feasible allocation `B_k` for the real ramp targets has
actually been constructed. Apply the already proved
[cycle rounding](NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129.md#1-exact-network-rounding)
on this same full graph. It produces integer allocations with

\[
 b_k\in\{\lfloor B_k\rfloor,\lceil B_k\rceil\},\qquad
 v_p(J_b)\in\{\lfloor t_p^{\mathbb R}\rfloor,
                  \lceil t_p^{\mathbb R}\rceil\},
\]

\[
 0\le L(B)-\log J_b\le\log\binom{m-1}{m/2}\le m\log2.
 \tag{5.1}
\]

There is no price depending on the denominators of `B`, the number of
cycle steps, the degree of a prime vertex, or the total number of its
address readings. Each high prime has error at most one, hence

\[
 \left|\sum_{p>\sqrt m}
       \bigl(v_p(J_b)-t_p^{\mathbb R}\bigr)\log p\right|
       \le\vartheta(m).
 \tag{5.2}
\]

Subtract (5.2) from the full factorization of (5.1). This gives, for
the actual signed low-prime rounding coordinate,

\[
 \left|\sum_{p\le\sqrt m}
     \bigl(v_p(J_b)-H_p(B)\bigr)\log p\right|
 \le m\log2+\vartheta(m).
 \tag{5.3}
\]

At the original square-root choice of `c`, all three prices divided
by `c` are `O(sqrt(m))`, using elementary Chebyshev bounds. In
particular the correction from `v_p(J_b)` to the literal floor target
also costs at most `theta(m)/c`. This last correction is the existing
signed multiplication/division operation; the resulting exact-target
integer need not be a complementary allocation, as section 4 proves.

Equations (5.1)--(5.3) control **rounding of the constructed real
allocation**. They give no bound on `L(B)-c M(m)`. A proof of feasibility
without an economical real norm would leave that signed estimate open.
Conversely, the calibrated allocation already has an independently
priced real norm, but its prime response is the ramp plus the surviving
signed residual. Conflating these two allocations would assume the
missing arithmetic comparison.

## 6. The descending-prime forest does not prove the cut bound

At a nondivisor high prime `p`, the last multiple `n_p p` has a positive
complement smaller than `p`. Its high label is therefore a smaller
prime, or `0`. These edges give paths to `0`; primes dividing `m` have
`a_p=0` and form their own loop components. This proves accessibility.
It does not prove the weighted expansion (3.2).

For example at `m=100`, the last-multiple forest on `{11,67,89}` has
edges `67 -> 11`, `89 -> 11`, `11 -> 0`. Its deficit sum is

\[
 \frac{10}{11}+\frac{34}{67}+\frac{78}{89}>2,
\]

while that forest has only one edge leaving the set. The **full**
original graph has seven boundary edges, including exits from `11` to
`13`, `17`, `23`, and further original low-label addresses. The forest
does not retain this capacity. A proof using only accessibility,
or charging every ancestor to the last edge with unit capacity, fails
on this small exact instance.

## 7. Exact regression and remaining scope

[check_chebyshev_repair_flow.py](../scripts/research/check_chebyshev_repair_flow.py)
uses standard-library integer maximum flow. For the real-target finite
experiment it first multiplies every capacity and demand by the product
of the high primes, so feasibility and all resulting valuations are
checked exactly. It then invokes the existing rational cycle rounding.
At `m=40,44,...,400` it checked:

| Quantity | Exact finite count |
| --- | ---: |
| Feasible real-target populations | 91 |
| Original complementary pairs retained | 9,919 |
| High-prime readings retained | 3,776 |
| Cycle-rounding steps | 3,911 |
| Populations whose literal floor targets are infeasible | 56 |
| Large prime-pair cut obstructions checked by integer arithmetic | 2 |

Every ceiling-target population in this same finite experiment was
also feasible. The large examples additionally verify primality by
trial division. The imported rounding routine's final floating-point
logarithm diagnostic is only a numerical diagnostic; all choices of
cycle direction and all feasibility and valuation checks are exact.

The experiment does not prove (3.2) for arbitrary `m`, does not prove
an economical real norm for a target flow, and does not replace the
qualified gain-bearing operator or the existing complete-window
acceptance requirement. No Lean execution or new kernel receipt is
claimed for this paper continuation.
