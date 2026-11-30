# Chebyshev integers, the actual Li fan, and the von Koch estimate

## Status and mathematical input

This continues the existing #1216 frontier. The source-derived forward
producer and original native return were verified at
`b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`; the exact receipt is in
[SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129](SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129.md).
The new direct Chebyshev and Li-fan Lean attachment is being checked
separately. No new verification success is asserted by this initial note.

The useful quantitative input already occurs before the smoothed principal
return: the explicit formula and the zero exclusion obtained from the
constructed forward producer give one constant C_psi >= 0 such that

\[
 |\psi(x)-x|\le C_\psi\sqrt x(1+\log x)^2\qquad(x\ge2),
 \quad \psi(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n).
                                                               \tag{1}
\]

`NativePrincipalSpectralReturn` proves this on the actual inclusive
principal-character prime-power sum. The new attachment exposes that
existing proof and identifies its integer reading with `nativePNTError`.
The terminal RH theorem is not an input. The arithmetic producer remains
the pinned source construction; an independent proof of its replacement
on the physical Hasse family is a separate obligation.

In particular, this route does not attempt to differentiate the previously
obtained bound on G_z. A finite-difference recovery of an unsmoothed
prime sum from only an O(sqrt(x)) smoothed estimate would generally lose
the needed scale. The existing direct psi estimate avoids that step.

## 1. Two actual integers with different roles

The canonical positive Chebyshev integer is

\[
 \mathcal C_N=\prod_{p\le N}p^{\lfloor\log_pN\rfloor}.
\]

It is the least common multiple of 1,...,N. Its exact logarithm is

\[
 \log\mathcal C_N
 =\sum_{p\le N}\lfloor\log_pN\rfloor\log p
 =\psi(N).
                                                               \tag{2}
\]

The native proof of the last equality is
`nativePsi_eq_sum_mul_log_prime`. The new integer definition uses this
literal finite product; its definition contains no desired error estimate.
Equation (1) therefore proves

\[
 e^{N-C_\psi\sqrt N(1+\log N)^2}
 \le\mathcal C_N\le
 e^{N+C_\psi\sqrt N(1+\log N)^2}\qquad(N\ge2).
                                                               \tag{3}
\]

The calibrated complementary integer J_new has a different purpose. Its
independently computed real size is cM(x)+O(c sqrt(x)), and its valuations
read the calibrated native ramp. Its signed repair J^sharp reads the
target high-prime valuations. The exact constructions are in
[complementary rounding](NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129.md)
and [signed repair](NATIVE_CHEBYSHEV_SIGNED_REPAIR_SOURCE_ECONOMY_20261129.md).
Neither of those integers is being identified with C_N.

## 2. Proper powers and the sharp theta scale

The existing native elementary statements give

\[
 0\le\psi(N)-\theta(N)\le\lfloor\sqrt N\rfloor\log N.
                                                               \tag{4}
\]

These are `nativeTheta_le_psi` and
`nativePsi_le_theta_add_sqrt_log`; their proofs keep all proper powers.
For real x use N=floor(x), whose prime-power and prime populations agree
with those at x. Consequently (1) implies

\[
 |\theta(x)-x|
 \le (C_\psi+1)\sqrt x(1+\log x)^2\qquad(x\ge2).
                                                               \tag{5}
\]

If starting only from the new integer wrapper of (1), first increase
C_psi by one to absorb x-floor(x). No constant depends on the endpoint.

For the square-endpoint consumer, a convenient version is

\[
 |\theta(R^2)-R^2|
 \le (9C_\psi+2)R(\log R)^2\qquad(R\ge3).
                                                               \tag{6}
\]

Here 1+2log R <= 3log R, and the proper-power term is at most
2R log R. This is the exact scale required by the existing direct Abel
consumer. It does not require a new density statement.

## 3. One constant for the whole Abel history

For Li_2(x)=integral_2^x dt/log t, the exact finite partial-summation
identity is

\[
 \pi(x)-\operatorname{Li}_2(x)
 =\frac{\theta(x)-x}{\log x}
 +\int_2^x\frac{\theta(t)-t}{t\log^2t}\,dt
 +\frac2{\log2}.
                                                               \tag{7}
\]

The final constant is retained because the reference is Li_2. Put
q=log 2, K=(1+1/q)^2, and C_theta=C_psi+1. Equation (5) gives

\[
 |\pi(x)-\operatorname{Li}_2(x)|
 \le C_\theta K\sqrt x(\log x+2)+2/q.
\]

Thus one explicit constant valid for every real x>=2 is

\[
 C_\pi=C_\theta K(1+2/q)+\frac{\sqrt2}{q^2},\qquad
 |\pi(x)-\operatorname{Li}_2(x)|\le C_\pi\sqrt x\log x.
                                                               \tag{8}
\]

The formal attachment instead reuses the original discrete square-block
proof in `VF_MID_DIRECT_DISCREPANCY_ABEL`. If
E_theta(r)=theta(r^2)-r^2 and w_r is the reciprocal logarithm of the
original block midpoint, its exact telescope is

\[
 T_R=E_\theta(R)w_{R-1}-E_\theta(2)w_2
       +\sum_{3\le r<R}E_\theta(r)(w_{r-1}-w_r).
\]

Under (6), the terminal atom costs at most C R log R and the entire
historical sum at most 4 C R. The existing discrepancy comparison
adds its explicit linear term and a fixed base atom. Choose C once,
before R, absorb these terms into R log R, and handle R=2 separately.
The existing square-endpoint-to-prime-Li theorem then gives its original
all-real von Koch proposition. The separate `ClassicalVonKochRHCriterion`
is not needed to prove this estimate.

## 4. Literal Li backlog and canonical fan

Keep exactly the original quantities

\[
 Q_R=\lfloor\operatorname{Li}_2(R^2)\rfloor,\quad
 E_R=\pi(R^2)-Q_R,\quad
 E_{R+1}=E_R+P_R-F_R.
\]

The floor error lies in [0,1). Equation (8) gives, for every integer R>=2,

\[
 |E_R|\le2C_\pi R\log R+1.
                                                               \tag{9}
\]

This bounds the actual cumulative prime/Li displacement. The pure
discrete-Li reference is not substituted for it. The square-root-two
normalization of canonical VF changes a fixed base constant only; (8)
and (9) retain the literal Li_2 reference.

Here is the paper consequence for the actual outer fan. Let L_R(t) be
the Li_2 chord from R^2 to (R+1)^2, 0<=t<=1. Since
Li_2''(x)=-1/(x log^2x),

\[
 0\le\operatorname{Li}_2(x)-L_R(t)
 \le\frac9{32\log^2R},\qquad
 |\pi(x)-L_R(t)|\le8C_\pi R\log R+\frac9{32\log^22}.
                                                               \tag{10}
\]

Retain the original offset
k_R=min(floor(R/2),floor(C_fan log^2R)). For 0<=k<=R/2 the upper
and lower Li corner margins are at least, respectively,

\[
 \frac{Rk}{\log(2R)},\qquad \frac{3Rk}{4\log(2R)}.
\]

For all sufficiently large R the cap is inactive, and both margins are
at least (3 C_fan/16) R log R. For example,
C_fan=64(C_pi+1) suffices after increasing the starting threshold to
absorb the fixed VF/Li quadrature error. At the right endpoint use its
own k_(R+1); convex combination preserves the two margins. Therefore
the prime staircase lies in this fixed-width canonical outer fan on
every sufficiently late complete square block. This is an eventual
paper conclusion, not a claim about every prescribed narrower fan or
the finitely many initial blocks of the capped channel.

## 5. Global tensor compensation on the actual unmatched population

Let eta(n) be the prime-arrival increment minus the floor-Li increment
at the same integer site, starting from the original endpoint 4. It is
in {-1,0,1}. On the complete population through X=R^2 put

\[
 H_R(z)=(1+z)^{N_+(R)}(1-z)^{N_-(R)},\quad
 A_R=N_+-N_-=E_R-E_2,\quad D_R=N_++N_-.
\]

Equation (9) gives |A_R|<=C_A R log R with one constant C_A. To
deduce a compensation order, a lower bound on D_R is also needed;
an upper bound alone would not suffice.

That lower bound follows from the parity of a definite fraction of
the actual Li arrivals. Let f=Li_2^(-1). For large X choose an odd
integer j with [j,j+1/4] contained in [log X-4,log X]. On the Li-level
interval whose inverse images lie in [exp j,exp(j+1/4)], f'=log f,
so consecutive real arrival gaps lie in [j,j+1/4]. Their integer
arrival positions are ceil(f(k)), and their gaps are j or j+1.

There are J >> X/log X consecutive transitions in this interval.
Telescoping the ceiling errors shows that at most J/4+1 gaps are
j+1. At least 3J/4-1 gaps are odd, and each has an even endpoint.
Each endpoint belongs to at most two transitions. These even arrivals
occur beyond 2 and therefore are actual unmatched negative sites.
Cutting off initial and final endpoints changes only a fixed number.
For all sufficiently large X one may take

\[
 D_R\ge\kappa\frac{R^2}{\log(R^2)},\qquad
 \kappa=\frac{(e^{1/4}-1)e^{-4}}{32}>0.
                                                               \tag{11}
\]

No independence between prime events and Li events is assumed. In
particular the tensor has not been replaced by the larger separately
labeled arrival tensor, which would change higher coefficients.

For a=|A_R|>0, eventually a<=D_R/2. The exact Krawtchouk recurrence
for the orientation with positive first coefficient is

\[
 (k+1)e_{k+1}=a e_k-(D_R-k+1)e_{k-1}.
\]

The first nonpositive coefficient satisfies
k_*<=ceil(2a^2/D_R)+1. Indeed positivity of consecutive coefficients
forces e_j/e_(j-1)<=a/j and then a^2>j(D_R-j+1); choose
j=ceil(2a^2/D_R)<=D_R/2+1 to contradict this. The opposite
orientation has a nonpositive first coefficient already. Thus

\[
 k_*^\pm(R)\le\frac{4C_A^2}{\kappa}\log^3R+2
                                                               \tag{12}
\]

for every sufficiently large R, including the a=0 case. This is a
global consequence on the original cumulative population, not an
inference from separate blockwise compensation. The tensor deductions
are paper results; the new formal attachment targets the original
integer, prime-Li and floor-backlog bounds.

## 6. The same direct psi estimate pays the calibrated signed repair

The original exact tail identity `QH.g_integral` is

\[
 G_z(x)=-x\int_x^\infty\frac{\psi(t)-t}{t^2}\,dt.
\]

Integrating (1) in this direction gives

\[
 |G_z(x)|\le2C_\psi\sqrt x\bigl(\log^2x+6\log x+13\bigr),
                                                               \tag{13}
\]

because the integral of t^(-3/2)(1+log t)^2 from x to infinity is
2 x^(-1/2)[(1+log x)^2+4(1+log x)+8].

For the simultaneously rounded J_new, keep the complete original P*,
h_p=v_p(J_new), and d_p=floor(cx/p)-c. Define the actual coprime
repair integers

\[
 A_{\rm rep}=\prod_{p\in P^*}p^{(d_p-h_p)_+},\quad
 B_{\rm rep}=\prod_{p\in P^*}p^{(h_p-d_p)_+},\quad
 J^\sharp=(J_{\rm new}/B_{\rm rep})A_{\rm rep}.
\]

B_rep divides J_new and J^sharp is a positive integer with exactly
the desired valuations d_p on P*, leaving all other valuations
unchanged. The existing complete comparison gives

\[
 \frac{\log(A_{\rm rep}/B_{\rm rep})}{c}
   =G_z(x)+O(\sqrt x),\qquad
 G_z(x)=-\frac6c\log R_{\rm new}(x)+O(\sqrt x).
\]

Consequently, with constants chosen before x,

\[
 \frac{|\log(A_{\rm rep}/B_{\rm rep})|}{c}
 \le2C_\psi\sqrt x(\log^2x+6\log x+13)+C_{\rm round}\sqrt x,
 \qquad
 \left|\frac6c\log R_{\rm new}(x)\right|
       =O(\sqrt x\log^2x).
                                                               \tag{14}
\]

This is a bound on the signed quotient, not on either unsigned part.
The original R_full obeys the same scale using its older
O(sqrt(x) log x) calibration error. All unserved primes, restored
pivots, rank-zero scalar factors and incidence multiplicities remain
in their original ledgers. No new complementary-flow realization of
J^sharp is asserted. For every fixed epsilon>0 the displayed bound
has the required O_epsilon(x^(1/2+epsilon)) scale on the original
complete [Y,Y^(3/2)] windows.

## 7. The remaining independent native estimate

The positive integer and the exact factorization by themselves do
not prove (1) or the signed norm bound in (14). The uniform elementary
complementary majorant still has a linear surplus. The quantitative
input in this note comes from the already constructed nonterminal
source producer, its derived zero exclusion, and the explicit formula.

An independent native replacement must prove the small signed repair
cost or its equivalent native quantitative estimate from the actual
gain-bearing arithmetic operation. It cannot pay A_rep by merely
adjoining its prime factors: that pays the whole negative part rather
than the signed difference. Nor does A_rep | B_rep X give cheap
signed cancellation when A_rep and B_rep are coprime.

The value of this route is that its arithmetic output is explicit:
the size of C_N, the actual Li backlog, and the signed cost of the
complete calibrated integer. The physical lattice inclusion of
section 22 of the theta recovery note has not been silently asserted,
and the production native acceptance contract is unchanged.
