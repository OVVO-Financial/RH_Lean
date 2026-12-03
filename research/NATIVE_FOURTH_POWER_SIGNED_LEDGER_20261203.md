# Attack on the literal native fourth-power average

Date: 2026-12-03. This is a paper derivation, not a new Lean verification.
No local Lean was run. The analytic and asymptotic results in this note have not been formalized in Lean.

Repository pin read for this derivation:
`OVVO-Financial/RH_Lean@87469c27b9819d7e914c805605823213ecd8c890`.
Relevant files are `RHLean/Analysis/AlpogeNativeBoundHandoff.lean`,
`RHLean/Analysis/AlpogeNativeWindowMellin.lean`,
`RHLean/Analysis/AlpogeNativeWindowLandau.lean`,
`RHLean/Analysis/AlpogeWindowLandauCriterion.lean`,
`research/NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md` sections 19 and 22,
`research/NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md` section 5, and
`research/SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md` sections 2--5.
The uploaded Holtz paper is `2612.03144.pdf`, especially sections 2--3 and 5.

## Results

1. The fourth-power sum has an exact finite all-prime-power kernel. Its
   natural mass-matched endpoint is **X_T = T^2(T+1)^2**, not T^4.
2. At this endpoint the average equals a continuous Riesz mean with an
   unconditional O(T^2) error. A semiconvexity inequality interpolates
   adjacent endpoints with another O(T^2) error. Thus the average criterion
   can use the existing native Landau machinery after one integration of
   its `PoleData`; no quadratic twist interface is necessary.
3. For the **actual calibrated complete native profiles**, combine the
   weighted exponents at each prime across every scale before taking any
   positive part. Both the remaining numerator bill and the remaining
   denominator bill are still asymptotic to a strictly positive constant
   times T^4. The desired signed difference has size T^(2+epsilon).
4. The scale aggregation genuinely lowers the leading constant, but does
   not lower its exponent. This is a proved limitation of the proposed
   scalar/denominator route on these actual coefficients. It is not an
   impossibility theorem for a richer source/subspace arithmetic argument.

The already supplied source-backed scalar bound is unchanged. None of the
results below calls it missing or assumes a terminal RH theorem.

## 1. Exact finite kernel and its correct endpoint

Write c_0 = 1 + gamma and use the literal native source

    G(x) = sum_{1 <= n <= floor x} Lambda(n)(x/n - 1)
           - x log x + c_0 x.

This is exactly `statementOCGz`, identified with the native arithmetic
source by `statementOCGz_eq_native`.

For positive integer T define

    A(T) = sum_{j=1}^T (4/j) G(j^4),
    X_T = T^2(T+1)^2,
    H_T = sum_{j=1}^T 1/j.

For 1 <= n <= T^4 let q = floor(n^(1/4)). Define X_q=q^2(q+1)^2 and

    W_T(n) = (X_T - X_q)/n - 4(H_T-H_q).

Then the exact finite identity is

    A(T) = sum_{n <= T^4} Lambda(n) W_T(n)
           - 16 sum_{j=1}^T j^3 log j + c_0 X_T.          (1.1)

Proof: interchange the finite n,j sums and use
`sum_{j=1}^T 4j^3 = X_T`. The n-th prime-power term is present for
j^4 >= n. If n=q^4, its j=q contribution is zero; it can be omitted.
Consequently its weight is precisely

    sum_{j=q+1}^T 4/j (j^4/n - 1),

which is W_T(n). In particular W_T(n) >= 0. All prime powers remain.

For K(t)=t-1-log t, t>0, and delta_q=log X_q-4H_q, the following
identity is also exact:

    W_T(n)-K(X_T/n) = -K(X_q/n) + delta_T-delta_q.          (1.2)

Here q>=1. The increments of delta satisfy

    delta_{q+1}-delta_q
      = 2 log((q+2)/q) - 4/(q+1)
      = 4(artanh(1/(q+1))-1/(q+1)) >= 0.

They are O(q^-3), hence delta_T-delta_q=O(q^-2), uniformly q<=T.
Also q^4<=n<(q+1)^4 gives |log(X_q/n)|<=2/q, so
K(X_q/n)=O(q^-2). Therefore

    |W_T(n)-K(X_T/n)| <= C n^-1/2.                         (1.3)

Chebyshev's bound sums the error against Lambda to O(T^2). The use of
X_T rather than T^4 is material: using T^4 leaves a potentially much
larger first-order endpoint term.

## 2. The continuous mean and an unconditional O(T^2) quadrature

Put

    R(x)=G(x)/x,
    B(X)=integral_1^X R(y) dy,       X>=1.

Integrating each finite ramp gives the exact formula

    B(X)=sum_{n<=X} Lambda(n)(X/n-1-log(X/n))
           - X log X + (2+gamma)(X-1).                    (2.1)

At n=X the term and its first derivative vanish. There is no boundary
atom. At X=1 the formula is zero, as required.

**Proposition.** There is a fixed C such that for every integer T>=2,

    |A(T)-B(X_T)| <= C T^2.                               (2.2)

This needs elementary Chebyshev and bounded Mertens-reciprocal estimates,
not RH or cancellation at square-root scale.

Proof. Elementary Mertens and Chebyshev estimates give R(y)=O(1). Its
right derivative is

    R'(y)=psi(y)/y^2 - 1/y.

On Y<=y<=16Y its supremum and total variation are O(Y^-1).
For variation use monotonicity and total increment O(Y) of psi, together
with the supremum and variation O(Y^-2) of y^-2. Thus R has variation
O(1) on such an interval.

Set f(t)=4t^3 R(t^4). Almost everywhere

    f'(t)=12t^2 R(t^4)+16t^6 R'(t^4).

The preceding estimates give `Var_[U,2U] f' = O(U^2)`. A midpoint rule
on each unit cell [j-1/2,j+1/2] has error at most a fixed multiple of
the variation of f' on that cell. This follows by subtracting an affine
function, or by the bounded Peano kernel for a function whose derivative
has bounded variation. Summing dyadic intervals gives total error O(T^2).
The fixed lower endpoint contributes only a constant. Consequently

    A(T)=B((T+1/2)^4)+O(T^2).

Finally

    (T+1/2)^4-X_T = T^2/2+T/2+1/16,

and R=O(1) changes the last B-value by only O(T^2). This proves (2.2).

For formal reuse, `nativeLambdaRecip_sub_log_bounds` and
`nativePsi_le_const_mul` already supply the elementary growth ingredients.
The existing native Mellin theorem does not need to be reconstructed.

## 3. Endpoint interpolation at exactly the required scale

It would be incorrect to interpolate B using only |B'|=O(1): adjacent
X_T are separated by order T^3. The correct bound is its one-sided
curvature.

Since psi>=0,

    B''(x)=R'(x)=psi(x)/x^2-1/x >= -1/x                    (3.1)

almost everywhere. B is continuously differentiable and B' is locally
absolutely continuous. For 1<=a<=x<=b, the function
B(x)+x^2/(2a) is convex. Hence

    B(x) <= (b-x)/(b-a) B(a) + (x-a)/(b-a) B(b)
               + (x-a)(b-x)/(2a).                        (3.2)

For a=X_T, b=X_{T+1}, exactly

    b-a=4(T+1)^3,
    (b-a)^2/(8a)=2(T+1)^4/T^2 <=16 sqrt(x)                (3.3)

for T>=1 and x in [a,b]. If 0<theta<1 and B(a)<=C a^theta,
B(b)<=C b^theta with C>=0, concavity of x^theta gives

    B(x) <= C x^theta+16 sqrt(x).

Thus a bound at every sufficiently large integer T for A(T), with
exponent 2+epsilon, implies an eventual all-real bound

    B(x) <= C' x^(1/2+epsilon/4),                         (3.4)

provided epsilon<2. The constant and threshold are chosen before x.
This explains why no uncontrolled gap between fourth powers remains.

## 4. A minimal native analytic consumer

The repository already has:

* `alpogeNativeGzArithmetic_mellin` in `AlpogeNativeWindowMellin.lean`;
* `alpogeNativeGzTransform_laplace`,
  `alpogeNativeGzTransform_analyticAt`,
  `alpogeNativeGzTransform_at_zero`, and
  `alpogeNativeGzArithmetic_poleData` in
  `AlpogeNativeWindowLandau.lean`;
* the abstract `WindowLandau.PoleData` and `landau_window` in
  `AlpogeWindowLandauCriterion.lean`.

The transform of G is

    M(s)= -(zeta'/zeta)(s)/(s(s-1)) - 1/(s-1)^2
                                      +(1+gamma)/(s-1).

It is regular at one. At a zero rho of multiplicity m its residue is

    c_rho=-m/[rho(rho-1)].

The required new analytic operation is only a primitive. In logarithmic
coordinates let g(u)=G(exp u), and

    g_1(u)=integral_0^u g(v) dv = B(exp u),   u>=0.

Its Laplace transform is M(s)/s. A general `PoleData` primitive lemma
needs the additional premise that every rho in the designated pole set
has positive real part. This is true for the native pole set
`{s : C | 0 < s.re and riemannZeta s = 0}`.

The analytic local calculation is exact:

    [c/(s-rho)+h(s)]/s
      = (c/rho)/(s-rho) + h(s)/s - c/(rho*s).              (4.1)

The last two terms are analytic at rho. The residue c/rho is nonzero;
at a real rho>0 it stays positive. The remaining `PoleData` fields
follow by elementary integration: measurability, the same exp(2u)
growth class, and Laplace integration by parts or Fubini for Re(s)>2.
For a generic statement one may define the primitive as zero for u<0;
the native application only uses u>=0.

Apply existing `landau_window` to g_1 and the eventual bound (3.4).
For each proposed zero with beta>1/2 choose epsilon>0 with
1/2+epsilon/4<beta. Then that zero is excluded. The already implemented
functional-equation step completes the conditional RH conclusion.

This proves at paper level:

    [for every epsilon>0, A(T)<=C_epsilon T^(2+epsilon)
      for every sufficiently large T]  implies RH.       (4.2)

There is no quadratic twist, character projection, or different prime
source in this formulation. The supplied old complete-window consumer
remains unchanged. This new hypothesis requires **every sufficiently
large cumulative endpoint**, not merely an unbounded subsequence.

Minimal suggested formal units, with no claim they have been compiled:

1. Exact definition and finite reordering of `fourthPowerAverage`.
2. Definition and finite-kernel identity for `integratedNativeGz`.
3. A general midpoint bound for derivatives of bounded variation, then (2.2).
4. Semiconvex chord bound (3.2), and exact endpoint arithmetic (3.3).
5. A generic primitive-of-`PoleData` lemma with positive-real-part poles.
6. Apply the existing Landau and functional-equation consumers.

## 5. The exact complete certificate and its arithmetic residual

At x=j^4 the original c(x)=floor(sqrt x) is exactly j^2. Use every
prime in the actual complete population

    P_j={p prime: j^2<=p and p+1<=j^4},

and retain the actual profiles from recovery section 19:

    d_{p,j}=floor(j^6/p)-j^2,
    h_{p,j}=v_p(J_j),
    beta_{p,j}=d_{p,j}-floor(d_{p,j}/6),
    alpha_{p,j}=d_{p,j}-floor((h_{p,j}-6)_+/6),
    delta_{p,j}=beta_{p,j}-alpha_{p,j}.

Let delta_{p,j}=0 off P_j, as bookkeeping for the same product, and

    R_full(j^4)=product_p p^delta_{p,j}.

This includes the original restored pivot factors, rank-zero scalar
factors, and unserved prime labels. It does not add incidences.

The calibrated fixed residual from the split-factorial construction is

    E(y)=sum_{r>=1} V(ry) - (1/y-1),   0<y<=1,
    E(y)=0,                         y>1,

where V=A+B(2.)+C(4.) is the actual fixed function in that construction.
The source note proves:

* E(y)=0 for y>=1/6;
* E(y)=O(y) as y decreases to zero;
* integral_0^(1/6) E(y)dy=0;
* E(1/7)=-1/18+6 eta/7<0 and E(1/10)=17/252-4 eta/5>0;
* V is the actual continuous, finitely piecewise smooth function on
  [0,1], is zero after 1, is Lipschitz and locally absolutely continuous
  on the positive half-line, and its weak derivative has bounded
  variation (including the possible jump at 1).

The absolute-continuity qualification is material: this argument is not
being asserted for an arbitrary continuous function merely having an
a.e. classical derivative of bounded variation. The actual explicit
piecewise rational/linear V satisfies the stronger condition.

E itself is continuous on (0,infinity): the changes in the finite r-sum
occur at a zero endpoint V(1)=0. Derivatives may jump. E extends
continuously to zero with E(0)=0. In particular there is a fixed C_E
with |E(y)|<=C_E y throughout y>0.

The original uniform rounding statement, also valid at unserved labels,
is

    (6/j^2) delta_{p,j}
      = E(p/m_j) + O(j^2/p + j^-2 + p^-1),
    m_j=4 floor(j^4/4).                                  (5.1)

It remains legitimate to replace m_j by j^4 here. Indeed V is Lipschitz,
and away from the finitely many breakpoints on a positive compact set,

    |E'(y)| <= C/y^2.

This follows by differentiating the finite r-sum and summing r<=1/y.
Absolute continuity on positive compact sets then gives

    |E(p/m_j)-E(p/j^4)| <= C |m_j-j^4|/p <=4C/p.          (5.2)

Thus no unjustified global bound on E' is needed near zero.

## 6. Retain all same-prime credits across all scales

Fix the original sufficiently large starting scale j_0 once. Set

    a_p(T)=sum_{j=j_0}^T delta_{p,j}/j^3,
    L(T)=sum_{j=j_0}^T log R_full(j^4)/j^3
        =sum_p a_p(T) log p.                             (6.1)

This order combines all signed exponents at a fixed prime before any
absolute value or positive part.

From (5.1)--(5.2), dividing by j^3, the local error is

    O(j/p + j^-3 + 1/(jp)).

Chebyshev and partial summation give

    sum_{p in P_j} (log p)/p=O(log j),
    sum_{p in P_j} log p=O(j^4).

Hence the total absolute log-prime error at scale j is O(j log j),
and summed through T it is O(T^2 log T).

The support restriction can also be removed from the unrounded E-sum
at a small measured cost. If p+1>j^4 then E(p/j^4)=0. For j>sqrt p,

    sum_{j>sqrt p} |E(p/j^4)|/j
        <= C_E p sum_{j>sqrt p} j^-5 <=C/p.

Its total log-prime cost is O(log T). The fixed omitted starting scales
contribute only a constant. Therefore, for

    K_p(T)=sum_{j=1}^T E(p/j^4)/j,

we have the weighted l1 estimate

    sum_p |a_p(T)-(1/6)K_p(T)| log p = O(T^2 log T).        (6.2)

All sums over p are finite. This estimate is strong enough to survive
taking positive or negative parts, since both operations are
1-Lipschitz.

## 7. The averaged kernel, including a strong rounding bound

Define the fixed averaged residual

    F(t)=integral_t^(1/6) E(u)/u du,  0<t<1/6,
    F(t)=0,                          t>=1/6,
    F(0)=integral_0^(1/6) E(u)/u du.                      (7.1)

Because E(u)=O(u), F is continuous and Lipschitz on [0,infinity).
Its derivative is -E(t)/t for t>0, except at harmless differentiability
breakpoints.

The following weighted l1 estimate is available:

    sum_p |K_p(T)-(1/4)F(p/X_T)| log p = O(T^2 log T).     (7.2)

Proof. For fixed p, put f_p(t)=E(p/t^4)/t. On [U,2U] use the globally
valid decomposition

    f_p(t)=sum_{r>=1} t^-1 V(rp/t^4) - (t^3/p-1/t)_+.

Only r<=16U^4/p can be active. On this interval the derivative of each
active r-term has total variation O(U^-2), uniformly in r,p,U.
To see the uniformity, set t=Us and z=rp/U^4 in (0,16]. Its derivative
is U^-2 times

    -s^-2 V(zs^-4) - 4z s^-6 V'(zs^-4),  1<=s<=2.

V and V' are bounded; V' has bounded variation; its argument is monotone.
Product variation therefore has a uniform bound. The truncated ramp
has derivative variation O(U^2/p) too, including its one possible
derivative jump at t=p^(1/4). If p>16U^4 the entire interval is zero.
Thus

    Var_[U,2U] f_p' <= C U^2/p.

Composite midpoint quadrature and dyadic summation now give, uniformly p,

    K_p(T)=(1/4) F(p/(T+1/2)^4)+O(T^2/p).                 (7.3)

The lower integration endpoint 1/2 is below the support for every
prime p>=2. Sum the absolute errors against log p up to the support
cutoff O(T^4); partial summation gives O(T^2 log T).

Changing Y_T=(T+1/2)^4 to X_T costs only O(T^2) in this same weighted
l1 norm. Indeed F is globally Lipschitz, |Y_T-X_T|=O(T^2), and

    |F(p/Y_T)-F(p/X_T)| <= C p |Y_T-X_T|/(X_T Y_T).

Chebyshev bounds the sum of p log p for p<=O(T^4) by O(T^8).
This proves (7.2).

Combining with (6.2), the exact native exponents satisfy

    sum_p |a_p(T)-(1/24)F(p/X_T)| log p = O(T^2 log T),    (7.4)

and in particular

    L(T)=(1/24)sum_p F(p/X_T) log p+O(T^2 log T).          (7.5)

For a simpler independent check on compact intervals, write u=p/T^4
and s=j/T. Then K_p(T) is the Riemann sum for

    integral_0^1 E(u/s^4)/s ds = (1/4)F(u).

For u in [delta,1/6], the integrand is zero for s<(6delta)^(1/4)
and is uniformly Lipschitz thereafter. The bound |E'|<=C/u^2 gives
a uniform error O_delta(1/T). Near u=0, |E(y)|<=C_E y gives
|K_p(T)|<=C and |F(u)|<=C; Chebyshev bounds the total contribution
of p<delta T^4 by O(delta T^4). This also independently verifies
the limit used below, without an unproved interchange at zero.

## 8. What cancellation averaging actually achieves

Fubini is justified by E(u)=O(u), and yields

    integral_0^(1/6) F(t)dt
        =integral_0^(1/6) E(u)du=0.                      (8.1)

F is not identically zero: otherwise F'=-E/t would give E=0,
contrary to the two explicit values above. Since F is continuous,
zero mean and nonzero, it has both positive and negative intervals.
Put

    kappa_F=integral F_+ = integral F_- >0,
    kappa_E=integral E_+ = integral E_- >0.               (8.2)

Ordinary PNT for the fixed continuous weights F_+ and F_- gives

    sum_p F_+(p/X)log p = kappa_F X+o(X),
    sum_p F_-(p/X)log p = kappa_F X+o(X).                (8.3)

One elementary proof is step-function approximation on a compact
interval, using theta(Xv)/X -> v. Continuity at zero makes this safe;
Chebyshev controls the initial interval uniformly. No RH-sized PNT
error is used or inferred.

By the 1-Lipschitz property of positive parts, (7.4) therefore proves
the actual-profile asymptotics

    sum_p (a_p(T))_+ log p
         = (kappa_F/24) T^4+o(T^4),
    sum_p (-a_p(T))_+ log p
         = (kappa_F/24) T^4+o(T^4).                     (8.4)

These sums already allow every same-prime cancellation between all
the scales. In particular the denominator cost does not become
O(T^(2+epsilon)) merely by combining the scales.

There is nevertheless a genuine improvement in the leading constant:

    0 < kappa_F < kappa_E.                               (8.5)

Indeed

    integral |F(t)|dt
      <= integral integral_t^(1/6) |E(u)|/u du dt
      = integral |E(u)|du.

The inequality is strict: for every sufficiently small positive t,
the inner integral sees both a positive interval and a negative
interval of E, so the triangle inequality is strict on a set of
positive t-measure. Before combining scales, the separate positive
and negative bills are asymptotic to kappa_E T^4/24, by the same
rounding estimates and ordinary PNT followed by summation of j^3.
Thus the scale operation improves a constant, while keeping the
same fourth-power order.

This is not a new obstacle attributed to arbitrary possible profiles.
It is calculated from the original calibrated E and exact original
alpha,beta profiles. It is compatible with the supplied source-backed
bound for their signed difference.

## 9. One global rational product realizes all of this bookkeeping

Let D_T be the positive least common multiple of the integers j^3,
j_0<=j<=T. Set

    Q_T=product_{j=j_0}^T R_full(j^4)^(D_T/j^3) in Q_{>0}.

Then every place uses this **same** rational number, and

    v_p(Q_T)=D_T a_p(T),
    log num(Q_T)/D_T=sum_p (a_p(T))_+ log p,
    log den(Q_T)/D_T=sum_p (-a_p(T))_+ log p.              (9.1)

Equivalently the positive algebraic D_T-th root of Q_T has valuation
a_p(T) at every extension of the p-adic place; all its conjugates
have the same absolute value. Thus there are no incompatible
prime-by-prime choices hidden in (9.1).

For a local budget required to hold on **every finite subset** of
primes, the sharp nonnegative allowance for this single combined
scalar is exactly log den(Q_T)/D_T. Necessity follows by choosing
the negative-exponent prime support; sufficiency follows by using
the positive local parts. By (8.4), its cost is

    (kappa_F/24) T^4+o(T^4).                             (9.2)

Consequently a proposal that changes only the order of multiplication,
takes this tensor/product aggregate, and then invokes nonnegativity of
its numerator cannot prove the target error of order T^(2+epsilon).
The exact conclusion from numerator positivity would allow a negative
error of order T^4.

The product above is a bookkeeping identity and a test of that proposed
argument. It is not a change to the physical population, a new family
of actual NNS incidences, or a claim that the source's signed adelic
contract equals the old finite-subset allowance.

## 10. The Mellin reason the arithmetic survives

For Re(s)>0, Fubini gives

    Mellin(F)(s)=Mellin(E)(s)/s.                          (10.1)

The existing split-factorial identity is

    Mellin(E)(s)=zeta(s) Mellin(V)(s)-1/[s(s-1)].

At any nontrivial zeta zero rho it therefore gives

    Mellin(F)(rho)=1/[rho^2(1-rho)] != 0.                 (10.2)

Averaging has divided the arithmetic mode by rho; it has not
annihilated it. Finite combinations of the already paid alternating
split-factorial exchanges have Mellin factor zeta(s), and cannot
remove this reading either. This is an exact statement about the
specified class of exchanges, not an impossibility statement for
other constructions.

## 11. Exact remaining signed target and what was actually learned

The existing paper calibration keeps the complete certificate:

    G(j^4)=-(6/j^2)log R_full(j^4)+O(j^2 log j).

After multiplication by 4/j and summation,

    A(T)=-24 L(T)+O(T^2 log T).                          (11.1)

Thus a lower bound L(T)>=-C_eta T^(2+eta), for every eta>0 and
all sufficiently large cumulative endpoints, supplies the new
conditional RH criterion. Equations (7.4)--(9.2) identify exactly
what a native averaging attack would need to control: a difference
of two quantities of genuine order T^4, on one common rational
product, with an allowed remainder of order T^(2+eta).

This task has proved the averaging/rounding/interpolation mechanism
and quantified a particular proposed denominator strategy's actual
failure to close the budget. It has not proved the new independent
native signed estimate. A richer source-derived signed subspace
comparison could still couple the two large quantities. The supplied
source-backed scalar estimate already does so by its established
route; identifying that mechanism within the original native
arithmetic construction remains the outstanding construction task.


## 12. Independent derivation of the regularity and error bounds

The following review supplies an independent proof of the strongest prime-weighted absolute-error estimate, including the sharper integer-cutoff error. It has the same paper-level verification scope.

### 12.1. Actual hypotheses and definitions

The calibrated V is the fixed three-scale profile in the existing
SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md. It is continuous on [0,1],
piecewise smooth with finitely many pieces, V(0)=2, V(1)=0, and integral
one. Its extension by zero to t>1 has derivative of bounded variation
on the positive half-line. Thus V is absolutely continuous on compact
intervals and its weak derivative has a BV representative. The latter
condition is the precise regularity used below; continuity plus existence
of a classical derivative almost everywhere alone would not suffice.

For y>0, define

    E(y) = sum_{r>=1} V(r y) - 1/y + 1     (y<=1),

and E(y)=0 for y>1. The actual calibration gives E(y)=O(y) at zero,
E=0 on [1/6,infinity), integral E=0, and E is not identically zero.
It is continuous and absolutely continuous away from zero.

Let a=1/6 and

    F(t) = integral_t^a E(u) du/u  (0<t<a),
    F(t) = 0                      (t>=a).

F extends continuously to zero since E(u)/u is bounded there.

For x=j^4 with j>=2, c=j^2 and m_j=4 floor(j^4/4), so
m_j-j^4 is either zero or -1. Keep the actual native exponent
delta_pj=beta_pj-alpha_pj and original population

    P*(j^4)={p prime: j^2<=p, p+1<=j^4}.

Set

    a_p(T)=sum_{j<=T, p in P*(j^4)} delta_pj/j^3,
    X_T=T^2(T+1)^2.

Changing a fixed finite initial j range only contributes a fixed
finite-support error, harmless in every estimate below.

### 12.2. Actual local exponent rounding

The existing uniform formula is

    6 delta_pj/j^2 = E(p/m_j)
                    + O(m_j/(j^2 p)+1/j^2+1/p).

Consequently

    delta_pj/j^3 = E(p/m_j)/(6j)
                  + O(j/p+j^(-3)+1/(jp)).

Chebyshev and partial summation give

    sum_{j^2<=p<=j^4} (log p)/p = O(log j),
    sum_{p<=j^4} log p = O(j^4).

The prime-weighted absolute rounding error at scale j is therefore
O(j log j). Summing to T costs O(T^2 log T).

### 12.3. Removing the integer m_j perturbation and the lower prime cutoff

Put phi(t)=t V'(t), extended by zero after one. It has bounded variation
and integral phi=-integral V=-1. The rectangular BV quadrature bound
gives

    y sum_r phi(ry) = -1+O(y).

At almost every y in (0,1),

    E'(y)=sum_r r V'(ry)+1/y^2 = O(1/y).

Hence

    |E(p/m_j)-E(p/j^4)| <= C |log(j^4/m_j)| = O(j^(-4)).

After multiplication by 1/j and summing log p for p<=j^4, this costs
O(1/j). This estimate also covers crossing the endpoint 1/6 because E
is continuous and absolutely continuous on the intervening interval.

For primes p<j^2, E(p/j^4)=O(p/j^4). Thus their omitted weighted sum
is bounded by

    C j^(-5) sum_{p<j^2} p log p = O(1/j).

The upper population condition causes no new error in the unrounded
E-sum: E(p/j^4) vanishes whenever p>=j^4/6, well before p+1>j^4.
Altogether these two steps cost O(log T), in addition to the rounding
error already paid above. We have reduced the ledger to

    a_p(T) approximately (1/6) sum_{j<=T} E(p/j^4)/j

in prime-weighted l1 with error O(T^2 log T).

### 12.4. Midpoint quadrature and the actual endpoint

Let f_p(t)=E(p/t^4)/t for t>0. It vanishes for t<(6p)^(1/4).
The derivative, with y=p/t^4, is

    f_p'(t) = -(E(y)+4y E'(y))/t^2.

For eta>0 in the relevant range,

    Var_[eta,16eta] E' = O(eta^(-2)).

Indeed, use E'=sum_r r V'(r y)+y^(-2). Only r<=1/eta can
contribute; summing r Var(V') gives O(eta^(-2)), and the rational
term has the same bound. With E'=O(1/y), product variation gives

    Var_[eta,16eta](E(y)+4yE'(y)) = O(1/eta),
    sup_[eta,16eta]|E(y)+4yE'(y)| = O(1).

Thus on a dyadic t-block [U,2U],

    Var f_p' = O(U^2/p).

If p is outside the support relevant to that block, the variation is
zero; otherwise p=O(U^4), which also absorbs the O(U^(-2)) term
arising from variation of the prefactor t^(-2).

The midpoint quadrature error over the unit cells
[j-1/2,j+1/2] is bounded by a constant times the summed variation
of f_p'. Grouping them into dyadic blocks gives

    |sum_{j<=T} f_p(j) - integral_0^(T+1/2) f_p(t)dt|
        <= C T^2/p.

For p>=2 the initial interval [0,1/2] is outside the support, so it
introduces no omitted endpoint term. The change of variable u=p/t^4
gives

    integral_0^(T+1/2) f_p(t)dt = F(p/(T+1/2)^4)/4.

Only primes p=O(T^4) can contribute. Summing the quadrature errors
against log p costs

    C T^2 sum_{p=O(T^4)} (log p)/p = O(T^2 log T).

The midpoint endpoint is initially X'_T=(T+1/2)^4, not X_T.
Write b=sqrt(T(T+1)) and b'=T+1/2. Then

    b'-b = (1/4)/(b'+b) = O(1/T).

Since f_p=O(1/T) on this short interval, and its possible prime
support is p=O(T^4), Chebyshev gives a total weighted endpoint
change O(T^2). Therefore the claimed endpoint is valid after this
explicit correction:

    sum_p |a_p(T)-F(p/X_T)/24| log p = O(T^2 log T).

All constants depend only on the fixed calibrated profile and the
already uniform local rounding constants, not on T or p.

### 12.5. Both aggregated signs remain macroscopic

Fubini is legitimate because

    integral_0^a integral_t^a |E(u)| du/u dt
        = integral_0^a |E(u)|du < infinity.

It gives integral F=integral E=0. Also F'=-E/t on (0,a), so F is
not identically zero. Continuity therefore gives

    kappa_F = integral F_+ = integral F_- > 0.

The ordinary PNT applies to the continuous compactly supported
weights F_+ and F_-, including their continuous value at zero.
The small-prime tail is controlled by boundedness and Chebyshev;
no zero-free error exponent is needed. Thus

    sum_p F_+(p/X_T) log p = kappa_F X_T+o(X_T),
    sum_p F_-(p/X_T) log p = kappa_F X_T+o(X_T).

Positive and negative parts are 1-Lipschitz functions. The l1
approximation therefore yields

    sum_p (a_p(T))_+ log p = kappa_F X_T/24+o(X_T),
    sum_p (a_p(T))_- log p = kappa_F X_T/24+o(X_T).

This establishes that both pieces of the actual prime ledger stay
of order T^4 even after all available cancellation across scales at
each prime has been performed. Their signed difference at order
T^(2+epsilon) is not established by these estimates. Ordinary PNT
only cancels their leading T^4 terms with an o(T^4) remainder.

### 12.6. Review conclusion

The proposed actual arithmetic estimate and both-sign asymptotics
are valid with the regularity and endpoint details above. They do
not prove the target signed averaged bound, but they rigorously
exclude a strategy that first aggregates scales and then hopes the
positive-part denominator allowance has become square-root size.
