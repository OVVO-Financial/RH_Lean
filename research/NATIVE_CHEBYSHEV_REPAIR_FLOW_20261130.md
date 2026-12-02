# Exact cuts for the original complementary Chebyshev repair

Date: 2026-11-30. Scope: the existing #1216 native arithmetic frontier.

This note proves an exact finite characterization of repair inside the
original complementary allocations, then proves all the real-target cuts
by one elementary sine-weight certificate on the complete address set.
Thus the exact real ramp and all its ceiling targets are realizable.
It also gives an obstruction to exact floor targets, even at a large
original real-clock scale, prices incidence rounding at both the
large-prime and small-prime coordinates, and constructs a target flow
with a strict improvement in the existing linear real-size allowance.
The required square-root real-norm comparison remains unproved. No new
square-root bound for the signed arithmetic source or conditional RH
endpoint is asserted.
The source-derived Chebyshev/Li return keeps its separate
[existing verification receipt](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md).

**Routing correction:** the original calibrated low-prime contribution is
already paid, and the existing signed high-prime integer repair preserves
it exactly. The unresolved independent estimate is the high component,
with the signed cancellation retained in the original `S=A-T` work. A new
complementary allocation may change low-prime valuations; controlling that
change is a condition on this optional replacement construction, not a new
gap in the original arithmetic source. Section 5.3 records the high-prime
target and its one-sided sign explicitly.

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
(3.3) by `floor(ca_p)`. The proof of (3.2) below therefore gives integral
realizability of all ceiling targets. This does not, by itself, price
the real logarithm of that chosen realization.

The universal inequality (3.2) has the following unconditional elementary
proof. The exact floor-target condition (3.3) is stronger and can fail,
as section 4 shows.

### 3.1. One sine-weight certificate proves every real-target cut

Define, for `0<=t<=1`,

\[
 \omega(t)=2-2t+\frac{\sin(2\pi t)}{\pi}.
\]

Then

\[
 0\le\omega(t)\le2,\qquad
 \omega(t)+\omega(1-t)=2,\qquad\omega(1/2)=1.       \tag{3.4}
\]

The first statement follows from `omega(0)=2`, `omega(1)=0` and
`omega'(t)=-2+2 cos(2 pi t)<=0`. The other two follow directly from
the sine addition identities.

The substantive scalar inequality is, for **every real `u>1`**,

\[
 \boxed{\ \sum_{j=1}^{\lceil u\rceil-1}\omega(j/u)
                   \le u-1.\ }                    \tag{3.5}
\]

When `u` is an integer, complementary terms `j,u-j` in (3.4)
give equality, with the midpoint contributing one when present.
For nonintegral `u`, put `n=floor(u)` and `f=u-n`, so `0<f<1`.
The linear part sums to

\[
 \sum_{j=1}^{n}(2-2j/u)
       =u-1+\frac{f(1-f)}{u}.
\]

The finite sine sum is exact:

\[
 \sum_{j=1}^{n}\sin(2\pi j/u)
 =-\frac{\sin(\pi f/u)\sin(\pi(1-f)/u)}{\sin(\pi/u)}.
\]

Write `a=pi f/u`, `b=pi(1-f)/u`. These satisfy `a,b>0` and
`a+b=pi/u<pi`. For any `0<s<pi`,

\[
 \sin s-s\cos s=\int_0^s t\sin t\,dt>0,
 \qquad\text{hence}\qquad\cot s<1/s.
\]

Since `cot(a)+cot(b)=sin(a+b)/(sin(a)sin(b))>0`, taking
reciprocals gives

\[
 \frac{\sin a\sin b}{\sin(a+b)}
 \ge\frac{ab}{a+b}.
\]

After division by `pi`, its right side is `f(1-f)/u`.
The sine correction therefore cancels at least the positive linear
excess, proving (3.5). The inequality is strict for nonintegral `u`.
The integer case above avoids division by a zero endpoint sine.

Now assign the **same** weight `omega(a/m)` to every original address
`1<=a<m`. For a high prime `p`, take `u=m/p` in (3.5). Its complete
address population is exactly `p,2p,...,n_p p`, so

\[
 \sum_{j=1}^{n_p}\omega(jp/m)\le m/p-1.             \tag{3.6}
\]

For an arbitrary `S subset P`, the high-prime address populations
are disjoint: two distinct primes exceeding `sqrt(m)` cannot divide
the same positive address below `m`. On every internal complementary
edge, including a loop, (3.4) contributes exactly two. If the midpoint
label belongs to `S`, its contribution is exactly one. All boundary
contributions are nonnegative. Consequently

\[
 \begin{aligned}
 2I(S)+\mathbf1_{\operatorname{label}(m/2)\in S}
 &\le \sum_{p\in S}\sum_{j=1}^{n_p}\omega(jp/m)\\
 &\le \sum_{p\in S}(m/p-1).
 \end{aligned}                                      \tag{3.7}
\]

Substituting the exact incidence identity (3.1) into (3.7) proves
`B(S)>=sum_(p in S) a_p` for **every** subset of the original high
prime labels. This supplies (3.2) uniformly for every original
`m>=8` divisible by four. It uses no prime-distribution estimate,
selected subset, hypothetical height, spectral comparison, or finite
experiment. Primes dividing `m` give equality in (3.6), so their
loops and possible midpoint are already included.

There is an explicit nonnegative decomposition of the cut slack.
Put `delta(u)=(u-1)-sum_(1<=j< u) omega(j/u)`. For each original
boundary edge, let `a` denote its unique address whose label belongs
to `S`. The same calculation gives

\[
 B(S)-\sum_{p\in S}a_p
 =\sum_{p\in S}\delta(m/p)
       +\sum_{\text{boundary addresses }a\text{ in }S}\omega(a/m).
                                                               \tag{3.8}
\]

Every summand is nonnegative. Moreover `delta(u)>0` for nonintegral
`u`, while it is zero for integral `u`. This certifies the cuts on
their actual complete populations; it does not assign a norm to the
flow that the cuts subsequently produce.

### 3.2. Exact real and ceiling targets are therefore feasible

Apply the finite flow theorem of section 2 to the now proved cuts.
There exists a real allocation on the original pairs satisfying

\[
 0\le B_k\le2c,\qquad H_p(B)=c(m/p-1)
                 \quad\text{for every }p\in P.       \tag{3.9}
\]

These demands are rational. Scaling by the product of the finitely
many high primes makes all capacities and demands integral, so the
same theorem constructs a rational allocation. No transcendental
coefficient is required in the resulting exact-target flow.

For the ceiling targets, the proved inequality gives

\[
 cB(S)\ge c\sum_{p\in S}a_p
                \ge\sum_{p\in S}\lfloor ca_p\rfloor.
\]

Their upper cuts remain automatic because each ceiling target is
at most the integer `c n_p`. Thus there is an **integer** original
complementary allocation realizing all `ceil(c(m/p-1))` at once.
The exact floor targets still have the different condition (3.3).

The sine weights are a simultaneous cut certificate; they usually
underfill the high-prime targets and are not the exact-target flow
(3.9). The finite flow theorem alone gives no real-size estimate.
Section 5.1 constructs a particular exact-target flow with an explicit
linear real-size improvement. Neither argument proves
`L(B)-c M(m)=O(c sqrt(m))` or identifies `B` with the independently
norm-controlled calibrated allocation.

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

Take a real feasible allocation `B_k` for the real ramp targets supplied
by section 3.2. Apply the already proved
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

Equations (5.1)--(5.3) now give unconditional control of **rounding a
feasible exact-ramp allocation**. They give no bound on `L(B)-c M(m)`.
The newly established feasibility leaves that signed real-norm estimate open;
the following construction supplies a quantified linear upper allowance.
Conversely, the calibrated allocation already has an independently
priced real norm, but its prime response is the ramp plus the surviving
signed residual. Conflating these two allocations would assume the
missing arithmetic comparison.

### 5.1. An exact-ramp flow with a strict linear real-size improvement

Keep the original orientation from the label of `m-k` to the label of
`k` on every upper address `m/2<k<m`. Consider the two complete profiles

\[
 B_k^{\rm lin}=2c(1-k/m),\qquad
 B_k^{\sin}=c\omega(k/m),\qquad
 F_k=B_k^{\rm lin}-B_k^{\sin}\ge0.
\]

Both have the same midpoint coefficient `c`. For `u>1`, write

\[
 \epsilon(u)=\frac{\{u\}(1-\{u\})}{u},\qquad
 \delta(u)=(u-1)-\sum_{1\le j<u}\omega(j/u),\qquad
 \sigma(u)=\epsilon(u)+\delta(u).
\]

At integral `u`, all three quantities are zero. For every original
high prime, the complete fractional divisor readings proved above give

\[
 H_p(B^{\rm lin})=c(m/p-1+\epsilon(m/p)),\qquad
 H_p(B^{\sin})=c(m/p-1-\delta(m/p)).                  \tag{5.4}
\]

Thus `F` is a nonnegative directed flow with incoming-minus-outgoing
divergence `c sigma(m/p)>=0` at every high-prime vertex. Its only possible
source is the original label `0`; its divergence is the negative sum of
those high-prime divergences. Loops contribute zero divergence and may
be discarded in the flow decomposition.

There is a uniform elementary estimate

\[
 0\le\delta(u)\le\frac23\sigma(u).                  \tag{5.5}
\]

It suffices to prove `sigma(u)<=3 epsilon(u)`. At nonintegral `u`,
the finite sine sum in section 3 gives

\[
 \sigma(u)=\frac{\sin a\sin b}{\pi\sin(a+b)},\qquad
 \epsilon(u)=\frac{ab}{\pi(a+b)},
\]

with the same positive `a,b` and `a+b=pi/u`. If `u>=2`, use
`sin(a)<=a`, `sin(b)<=b`, and
`sin(a+b)>=2(a+b)/pi` to obtain
`sigma/epsilon<=pi/2<3`. If `1<u<2`, put `v=1-1/u`, so
`0<v<1/2`. The formulas reduce to

\[
 \sigma(u)=\frac{\sin(2\pi v)}\pi,\qquad
 \epsilon(u)=\frac{v(1-2v)}{1-v}.
\]

For `v<=1/4`, the estimate `sin(2 pi v)<=2 pi v` gives
`sigma/epsilon<=2(1-v)/(1-2v)<=3`. For `v>=1/4`, use
`sin(2 pi v)=sin(pi(1-2v))<=pi(1-2v)` to obtain
`sigma/epsilon<=(1-v)/v<=3`. This proves (5.5), including the
zero integral cases.

Decompose the nonnegative flow `(2/3)F` into directed paths from `0`
to its high-prime sinks and directed cycles. Such a decomposition
exists for any finite real flow with only one source: repeatedly
remove a directed cycle, or a positive-flow path from that source
to a vertex with positive remaining divergence. Discard the cycles.
The paths ending at `p` have total mass `(2/3)c sigma(m/p)`. Retain
the fraction `3 delta(m/p)/(2 sigma(m/p))` of each such path, taking
zero when `sigma=0`. Equation (5.5) puts these fractions in `[0,1]`.
The resulting flow `f` has

\[
 0\le f_k\le\tfrac23F_k,\qquad
 \operatorname{div}_p f=c\delta(m/p).
\]

Consequently the actual complementary allocation
`B=B^sin+f` realizes **every exact high-prime ramp target** and obeys
the coordinatewise bounds

\[
 \boxed{\ B^{\sin}\le B\le
                 \frac{B^{\sin}+2B^{\rm lin}}3.\ }    \tag{5.6}
\]

This uses all original edges and their capacities. It does not rely
on the smaller descending-prime forest. Since the coefficient of
`B_k` in the real log size is the positive number `log(k/(m-k))`,

\[
 L(B^{\sin})\le L(B)\le
 L(B^{\rm lin})-\frac13\bigl(L(B^{\rm lin})-L(B^{\sin})\bigr).
                                                               \tag{5.7}
\]

The improvement has an independently evaluated coefficient. Define

\[
 K=-\frac1\pi\int_{1/2}^1
       \sin(2\pi t)\log\frac{t}{1-t}\,dt
   =\frac1{2\pi^2}\int_0^1\frac{1-\cos(2\pi t)}t\,dt>0.
\]

The second identity follows by reflection and integration by parts;
the endpoint terms vanish because `1-cos(2 pi t)` vanishes quadratically.
The original finite sums give

\[
 \frac{L(B^{\rm lin})-L(B^{\sin})}{c}=mK+O(1).
\]

The integrand in the first expression for `K`, continuously extended
at the endpoints, has bounded variation, so this Riemann-sum error
is uniform. Combining it with the already established linear-profile
size yields an exact-target allocation with

\[
 \boxed{\ \frac{L(B)}c\le
   m\log m-\left(\frac32+\frac K3\right)m+O(\log m).\ } \tag{5.8}
\]

Relative to the original `M(m)=m log m-(1+gamma)m`, this is the explicit
upper allowance `(gamma-1/2-K/3)m+O(log m)`. It improves the previous
linear-profile coefficient by the fixed positive amount `K/3`.
This argument supplies no square-root remainder. It also gives no
small signed change at the low primes: the complete low-label
contribution is present in `L`, and cannot be discarded when using
a real-size comparison to constrain the calibrated signed source.
The simultaneous rounding bounds above apply to this constructed
flow, with their original `O(m/c)` normalized prices.

Those rounding bounds compare the rounded integer with **this same
profile `B`**. If this optional profile replaces the calibrated one,
its induced low-prime change must be justified before its total size
can constrain the original high-prime residual. The original calibrated
low-prime contribution itself is already controlled, and the existing
signed repair preserves it exactly. The exact optimization identity
below describes the additional cost of the proposed replacement.

### 5.2. Exact minimum-size dual and the additional cost of a complementary repair

Let `B*` be the original calibrated real complementary profile, and
write `H_p(B*)` for its complete fractional valuation. For an upper
address `k`, put `a=m-k` and retain the orientation from `label(a)`
to `label(k)`. Define the high-prime incidence matrix, edge cost and
required change by

\[
 A_{p,k}=\mathbf1_{\operatorname{label}(k)=p}
          -\mathbf1_{\operatorname{label}(a)=p},\quad
 \ell_k=\log(k/a)>0,\quad
 d_p=c(m/p-1)-H_p(B^*).
\]

The midpoint is unchanged. Changing the complementary profile by
`u_k=B_k-B_k*` gives exactly the constraint `Au=d` and the cost
`L(B)-L(B*)=sum_k ell_k u_k`. The now nonempty bounded feasible set
therefore defines the actual minimum additional logarithmic size

\[
 \mathcal C_{\min}=
 \min_{\substack{Au=d\\-B^*\le u\le2c-B^*}}
                 \sum_k\ell_k u_k.                 \tag{5.9}
\]

For real vertex potentials `lambda_p`, set `lambda_0=0` and
`Delta_k lambda=lambda_label(k)-lambda_label(a)`.
Finite-dimensional linear-programming duality gives the exact formula

\[
 \boxed{\ \mathcal C_{\min}=
 \max_\lambda\left\{
 \sum_{p\in P}\lambda_p d_p
 -\sum_k\left[
    B_k^*(\ell_k-\Delta_k\lambda)_+
   +(2c-B_k^*)(\Delta_k\lambda-\ell_k)_+
                \right]\right\}.\ }               \tag{5.10}
\]

For the sign check, add `sum_p lambda_p(d_p-(Au)_p)` to the primal
cost. The coefficient of `u_k` becomes `ell_k-Delta_k lambda`.
Its minimum on `[-B_k*,2c-B_k*]` is precisely the negative bracket
in (5.10). Strong duality applies because (5.9) is a feasible bounded
finite linear program. Loops have zero incidence and remain in the
cost sum; label `0` fixes the potential gauge and is not a zero-cost
prime substitute.

To expose that last point, define actual integer cofactors

\[
 P(a)=\begin{cases}\operatorname{label}(a),&
                        \operatorname{label}(a)\ne0,\\
                       1,&\operatorname{label}(a)=0,
       \end{cases}
 \qquad s(a)=a/P(a).
\]

Every prime factor of `s(a)` is at most `sqrt(m)`. In particular,
an address labeled `0` retains its entire value `s(a)=a`.
Put `kappa_k=log(s(k)/s(m-k))`. Substitution
`lambda_p=log p+eta_p` into (5.10) changes each reduced cost to
`kappa_k-Delta_k eta` and extracts the fixed term
`sum_p d_p log p`. Equivalently, direct finite factorization gives

\[
 \boxed{\ \mathcal C_{\min}
   =\sum_{p\in P}d_p\log p
      +\min_{\substack{Au=d\\-B^*\le u\le2c-B^*}}
                          \sum_k\kappa_k u_k.\ }    \tag{5.11}
\]

The second term is exactly the optimized **signed low-prime change
introduced by this additional complementary reallocation**. It is not
an unpaid term in the original calibrated certificate. The calibrated
divisor response and simultaneous rounding already control the normalized
low-prime contribution by `O(sqrt(x))`. Moreover, the existing
[signed repair](NATIVE_CHEBYSHEV_SIGNED_REPAIR_SOURCE_ECONOMY_20261129.md#1-the-signed-integer-repair-exists-without-a-flow-assumption)
`J^sharp=(J_new/B_rep) A_rep` has repair factors supported on the complete
high-prime set `P*`. It preserves `v_q(J_new)` exactly at every prime
`q` outside `P*`. A separate estimate for the second term in (5.11) is
needed only if this new complementary flow is used to replace that repair.

For the original sufficiently large calibrated `m`, the complete divisor
identity in
[the calibrated split-factorial construction](SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md)
and its
[simultaneous rounding continuation](NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129.md)
is `H_p(B*)=c(m/p-1+E(p/m))` on these high primes. Thus the first
term in (5.11) is the unchanged signed arithmetic reading

\[
 -c\sum_{p\in P}E(p/m)\log p.
\]

The sine certificate proves feasibility, and section 5.1 controls
the total real cost with an improved linear allowance. These results
do not yet bound the original high-prime signed reading. A small total
cost of a replacement flow could include a compensating low-prime change;
that is a limitation of this proposed strategy, not a reason to reopen
the original low-prime estimate. Equations (5.9)--(5.11) are identities
for this finite optimization problem, not a new assumed closure interface.

### 5.3. The original outstanding high-prime comparison

The [existing complete certificate](NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129.md#4-native-capacity-and-the-improved-complete-signed-certificate)
already gives, on the original real clock and complete high set `P*`,

\[
 \frac6c\log R_{\rm new}
   =\sum_{p\in P^*}E(p/m)\log p+O(\sqrt{x}),\qquad
 G_z(x)=S(x)-M(x)=-\frac6c\log R_{\rm new}+O(\sqrt{x}).
 \tag{5.12}
\]

The low-prime divisor response, proper powers and rounding errors entering
this reduction are already paid. The independent estimate still required
is a **lower bound on this signed high component**:

\[
 \frac6c\log R_{\rm new}
     \ge -C_\varepsilon x^{1/2+K\varepsilon}
 \tag{5.13}
\]

on the original complete windows, with the coefficient fixed before their
locations. Every served and unserved factor, including the original
rank-zero scalar factors, remains in `R_new`. Absorbing the existing
`O(sqrt(x))` remainder then supplies the one-sided upper bound on `G_z`
consumed by #1205. No separate absolute-value estimate is required by
that consumer.

This keeps the high-component comparison central, as in the original
signed `S=A-T` source. In that square-prefix formulation,
[`squarePrefixMertens_eq_squareRootSmooth_sub_transport`](../RHLean/Analysis/TwoABScaleTransfer.lean)
preserves the signed smooth-minus-transport difference; the
[prime-first realization](../RHLean/Analysis/SquareRootMatchedTransport.lean)
retains its actual high-prime/cofactor transform. These source identities
must retain their own cutoffs and meanings; the integrated-Chebyshev
`S(x)` in (5.12) is not a renaming of the Mertens prefix. Neither taking
absolute values of the two sides separately nor introducing a new
low-prime repair substitutes for the high-component estimate.

The existing
[degree-one recovery](../RHLean/Analysis/SquareRootMatchedDegreeOneRecovery.lean)
already reconnects the frozen high residual to the original signed prefix:
`squareRootRecoveredMatchedTransport_eq_smooth_sub_transport` preserves
`A_R-T_R`, and
`norm_squareRootRecoveredMatchedTransport_add_frozenTopFar_le_ten_root`
gives `|S_R+FrozenTopFarResidual_R|<=10R` for `R>=56`.
Its conditional epsilon consumer keeps this complete signed difference.
The open estimate concerns that high residual's cancellation; the exact
source reconnection is already present. This does not assert that `A_R`,
`T_R`, or the positive-orientation prime-Mertens transform is individually
small, and it does not identify that Mertens residual termwise with the
different calibrated Chebyshev sum in (5.12).

The flow construction is an optional method for attacking (5.13). An
independent direct proof of the same original window bound can use #1205
without completing the separate forward-height attachment.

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

The universal assertion (3.2) is proved by the sine-weight argument in
section 3.1, independently of this experiment. The finite checks verify
the concrete flow and rounding implementation. The remaining original
quantitative task is (5.13), with the complete-window acceptance requirement.
This optional construction has not yet proved that high-prime bound; it
does not create an additional low-prime gap in the calibrated source.
No Lean execution or new kernel receipt is claimed for this paper
continuation.
