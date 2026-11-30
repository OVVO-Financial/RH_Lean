# Chebyshev integer: simultaneous complementary valuation rounding

Paper deduction on the same complete split-factorial population as
[SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127](SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md).
No new Lean verification, no change to the terminal acceptance contract,
and no signed square-root bound claimed.

## 1. Exact network rounding

Take m divisible by 4, m sufficiently large, n=m/2, c a positive integer.
Write a real complementary allocation B_k in [0,2c] for n<k<m,
with the midpoint exponent c. Define its real log reading

\[
 L(B)=c\log n+\sum_{n<k<m}
 [B_k\log k+(2c-B_k)\log(m-k)].
\]

For every prime p define the fractional valuation H_p(B) by replacing
the logarithms in this sum by the corresponding v_p values. Then
L(B)=sum_p H_p(B) log p by finite factorization.

For each address a<m label it by its unique prime p>sqrt(m) dividing a,
if one exists; otherwise label it 0. Such a prime occurs exactly to
the first power. Orient the edge for k from the label of m-k to the
label of k. Loops and parallel edges are allowed. Changing B_k has
large-prime valuation vector equal to that edge's incidence vector.
The real cost of increasing B_k by one is log(k/(m-k)).

**Lemma.** There is an integer allocation b_k such that
\[
\begin{gathered}
 b_k\in\{\lfloor B_k\rfloor,\lceil B_k\rceil\},\\
 v_p(J_b)\in\{\lfloor H_p(B)\rfloor,\lceil H_p(B)\rceil\}
 \quad(p>\sqrt m),\\
 0\le L(B)-\log J_b\le \log\binom{m-1}{n}\le m\log2,
 \qquad
 J_b=n^c\prod_{n<k<m}k^{b_k}(m-k)^{2c-b_k}.
\end{gathered}
\]

Proof: subtract the coordinate floors and let f_k be the fractional
parts. Use divergence = incoming minus outgoing. At each nonzero
vertex p with nonintegral fractional divergence d_p add an auxiliary
edge p -> 0 with flow d_p-floor(d_p), capacity interval [0,1],
and cost zero. Now the divergence of the augmented flow at every
vertex is an integer: this is true at 0 too since all divergences
sum to zero.

Keep edges already at 0 or 1 fixed. A nonempty subgraph of fractional
edges contains an undirected cycle (possibly a loop or two parallel
edges): otherwise a leaf has exactly one incident fractional edge,
contradicting integer divergence. Around a cycle choose the signed
circulation direction whose real cost is nonpositive and move by
the largest step allowed by [0,1] on its edges. Divergence is unchanged,
the cost does not increase, and at least one fractional edge becomes
integral. Repeat finitely many times. On deleting the auxiliary
edges, each original prime's divergence is either its original
floor or ceiling. The fixed integer contributions from coordinate
floors, complementary baselines and the midpoint give the asserted
valuation conclusion. Every allocation remains in [0,2c]. The cost
difference is bounded by the sum of the positive edge costs
log(k/(m-k)), which is the stated binomial logarithm. This proof
works with real, not just rational, starting allocations.

For a rational starting profile the sign of each cycle cost is
decidable exactly by comparing the product of its rational edge
ratios (inverted for reverse edges) to one. No evaluation of logarithms
is needed for the rounding decisions.

## 2. A Chebyshev majorant with no extra large-prime LCM factor

Use the uniform complementary profile B_k=2c(1-k/m). Its fractional
weight on every address is 2c(1-a/m), including the midpoint.
For d<=m let z=m/d, a=floor(z), f=z-a. The exact divisor reading is

\[
 \sum_{j=1}^{a}2(1-j/z)
 =2a-\frac{a(a+1)}{z}
 =z-1+\frac{f(1-f)}{z}.
\]

The endpoint j*d=m, when present, has weight zero. Therefore
for every p>sqrt(m) the new rounded integer J_unif satisfies

\[
 v_p(J_{\rm unif})\ge \lfloor c(m/p-1)\rfloor.
\]

Equivalently the full high-prime target integer
product_{sqrt(m)<p<=m} p^{floor(c(m/p-1))} divides J_unif.
This includes unserved primes. No LCM correction is needed for this
statement at m. The logarithmic size is at most
c[m log m-(3/2)m+O(log m)], by summation of log k and k log k.

This is the desired form of elementary Chebyshev divisibility but
has a linear excess (gamma-1/2)m after normalization relative to
M(m)=m log m-(1+gamma)m. It is not the desired Li-fan bound.

There is also a signed small-prime estimate, useful for subsequent
optimization. For any profile in section 1, subtract the large-prime
factorization error from the total rounding error. This gives

\[
 \left|\sum_{p\le\sqrt m}(v_p(J_b)-H_p(B))\log p\right|
 \le m\log2+\vartheta(m)=O(m).
\]

For the uniform profile, the displayed fractional divisor error
is O(d/m). Summing first powers p<=sqrt(m) against log p costs
O(1) by Chebyshev; proper powers contribute O(sqrt(m)). Hence the
normalized small-prime contribution agrees with the integrated
Chebyshev target over small primes to O(sqrt(m)) when c is of
square-root size. No assumption of small pointwise error at
every small prime is used.

## 3. Apply the same rounding to the calibrated integer

Use the existing functions A,B,C and calibrated eta in the signed
split-factorial note. Set B_k=c T_m(k) on the upper half, so that
the fractional whole-population size is c L_m with

\[
 L_m=M(m)+O(\log m).
\]

Denote the newly rounded integer by J_new, and h_p=v_p(J_new).
It uses the identical addresses, complementary capacity and midpoint
but the integer exponents are not necessarily the old coordinatewise
floors. The source gives its actual divisor response
L(y)+E(y), L(y)=(1/y-1)_+, for odd d, with E=0 on [1/6,1],
E=O(y) as y approaches zero, and E=0 beyond 1. In particular for
p>sqrt(m), which are odd for m sufficiently large,

\[
 \left|h_p-c(L(p/m)+E(p/m))\right|\le1,
 \qquad
 \log J_{\rm new}/c=M(m)+O(\sqrt m)
\]

when c=floor(sqrt(x)), m=4 floor(x/4). The upper rounding error is
nonpositive, and the absolute error follows from section 1.
At p>=m/6 the high-prime valuation is the floor or ceiling of
c(m/p-1) exactly. Thus for x=m the entire high band dominates its
integer floor target without an additional LCM multiplier.
For general x, keep the original x-m endpoint correction.

The small-prime signed rounding bound of section 2 applies unchanged.
The original uniform O(y) fractional divisor error for all three
parity profiles and the proper-power bound likewise give the
normalized small-prime signed target error O(sqrt(x)).

## 4. Native capacity and the improved complete signed certificate

Use exactly the original complete high set
P*={p prime: p^2>=x, p+1<=x}; all served and unserved factors are kept.
For x sufficiently large its members have p>sqrt(m). Keep the
original d_p=floor(cx/p)-c and u_p=floor(d_p/6). Use

\[
 v_p^*=\lfloor (h_p-1)_+/6\rfloor,\quad
 \beta_p=d_p-u_p,\quad \alpha_p=d_p-v_p^*,\quad
 R_{\rm new}=\prod_{p\in P^*}p^{\beta_p-\alpha_p}.
\]

Both removals fit the original half-capacity. For p>=m/6,
h_p<=d_p+1 (also when p>m, as h_p=0). Thus 2v_p^*<=d_p.
For p<m/6, every address exponent is at most 2c, and p^2>=x,
so h_p<=2cm/p. Since m/p>6,
2cm/(3p)<=c(m/p-1)-1<=d_p. This gives 2v_p^*<=d_p also in this
range. The original u_p clearly fits. These estimates hold for
all sufficiently large x, not just a prime-dependent subsequence.

Let d_p^m=floor(cm/p)-c for p<=m; its difference from the original
d_p is at most 4c/p+1. More directly, h_p differs from
c L(p/m)+c E(p/m) by at most one, d_p differs from c(x/p-1)
by less than one, and the truncation of L for p>m only improves
the bound. Also 0<=d_p-6u_p<=5 and 0<=h_p-6v_p^*<=6,
including h_p=0. Consequently

\[
 \left|\frac6c(\beta_p-\alpha_p)-E(p/m)\right|
 \le\frac8c+\frac4p.
\]

Chebyshev's elementary estimates
vartheta(x)=O(x), sum_{p<=x} log(p)/p=O(log x) now give

\[
 \frac6c\log R_{\rm new}
 =\sum_{p\in P^*}E(p/m)\log p+O(\sqrt x).
\]

This eliminates the old m/(cp) per-prime rounding loss.
The original fractional divisor argument says
L_m-S(m)=sum_{p<=m} E(p/m)log p+O(sqrt(m)); the excluded first
powers below sqrt(x) cost O(1) using E=O(y), the top endpoint
has E=0, and S(x)-S(m), M(x)-M(m) are O(log x). It follows that

\[
 \boxed{S(x)-M(x)=-\frac6c\log R_{\rm new}+O(\sqrt x).}
\]

Here S and M are the same integrated Chebyshev target and main term
as in the prior note. This is an improved handoff for a new,
simultaneously rounded instance of the existing certificate,
not a claim that the old R_full at its old exponents satisfies the
improved error. The star Gram calculation applies to these same
depth profiles on the served sites; the same normal bound costs
O((|W|/|tops|)log x) in the physical normalized sum. All unserved
factors remain in R_new, including the separate scalar factors
of rank-zero blocks.

## 5. The actual signed repair, as opposed to rounding

For any additional integral reallocation r_k of the original
complementary pairs within capacity, write k=label'(k)s(k),
where label'(k)=p if k has a high prime p, and 1 otherwise.
The factor s(k) contains only small primes. Exact factorization
gives two separate cost coordinates

\[
 \log(J_{\rm repaired}/J_{\rm new})=
 \sum_k r_k\log\frac{\mathrm{label}'(k)}
                       {\mathrm{label}'(m-k)}
 +\sum_k r_k\log\frac{s(k)}{s(m-k)}.
\]

The first coordinate is exactly the signed high-prime transfer,
the second the signed small-prime transfer. The same network with
integer capacities represents every such repair on high valuations.
The uniform majorant proves feasibility of the floor lower
bounds at m. The small-prime budget must remain controlled too:
minimizing only the total real cost with high-prime constraints
does not establish that. In particular adding missing prime factors
without using the complementary flow pays the entire negative
part of the surviving residual, which in the calibrated note has
linear leading mass, not a square-root bound.

This new construction controls the integrality and discretization
part of the native comparison. It supplies neither an independent
square-root estimate of the signed residual E nor the genuine
forward/reciprocal comparison on the fitted arithmetic family.
The remaining lower bound on log R_new has the same complete-window
quantifiers and scale as the old certificate. Since the rounded
error is O(sqrt(x)), the nonzero Mellin reading of the calibrated
residual at each zeta zero has not been removed by rounding.
The direct opportunity is to use actual prime-dependent flows
with the two cost coordinates above, rather than another fixed
alternating divisor kernel.

## 6. Exact finite regression

[check_chebyshev_complementary_rounding.py](../scripts/research/check_chebyshev_complementary_rounding.py)
implements the cycle proof with Fraction arithmetic. The regression
uses the uniform and calibrated sample eta=41/1000 at m=40,44,...,400,
with c=floor(sqrt(m)). The rational sample tests rounding and the
divisor readings, not the exact real integral calibration.
182 profiles, 19,838 original complementary allocations, 7,552
simultaneous high-prime valuations, and 19,221 cycle steps passed.
The proof of the nonpositive cost direction uses exact ratio products.
The final numerical logarithm check is only a floating-point diagnostic.
