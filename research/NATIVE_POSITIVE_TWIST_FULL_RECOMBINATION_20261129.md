# Integral positive fits and full determinant recombination

Status: the polynomial integral fit and its selected-place reading in
`NativePairedPositiveProfile.lean` passed the hosted research Lean check
with warnings fatal at commit
`2371fa23c6c7d782e39d4cacbba5df3382e681c8`:
[run 46340901989, job 141592249536](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46340901989/job/141592249536).
The checked file has blob `695a1054701078f82d13428f3e5409876f15d4aa`.
The determinant and height calculations below are paper proofs on the
existing physical profiles; they are not a closed native forward-height
supplier or a proof of the complete signed estimate.

**The original physical forward determinant construction is obtained.**
For the positive-capacity fit (2), retain the original D star rows, their
baseline squared-covolume allowance V_D, and their concrete native
retained index delta_Q. Add one existing sparse-anchor direction. The
all-embedding recombination and the genuine scalar height give

    forward HeightLe allowance
      <= V_D+2 delta_Q+4 log U+log n_j.            (0)

The family in (0) is the ratio of squared covolumes
det Gram(Phi U_t^sp)/det Gram(Phi U_D^sp), where U_D^sp and U_t^sp
are the original and fitted stars with the same fixed sparse anchor,
and Phi is their same actual nominal coefficient map. Only the root
choice of the fit varies with the selected finite embedding.

The actual complementary exponent is one. The restored-product anchor
adds its measured 2 log D_0, whose complete original-population price
is also paid below. The fit has the same retained integral preimage as
the original frame and no new opposite-sign correction. Formula (0)
is proved by the constructions in sections 1--3 and the original-V_D
calculation (19a). It is a physical forward theorem, not an assertion
that delta_Q is `Data.IndexLe` or that this fit is the source's
`IsFitFamily`. The precise remaining distinction is that this fit's
reciprocal reading is (12); the stronger positive main in (17) comes
from a different fit and has the explicit extra retained price (18).

This note establishes a favorable all-embedding construction. A large
algebraic normalizer can have zero selected-place height, and a full
recombination can use one complementary determinant factor even when it
mixes retained and anchor coordinates. Neither phenomenon should be
rejected as an unavoidable positive scalar cost. The note also computes
what happens when the same construction is required to supply the
positive reciprocal main amount on the original retained rows.

## 1. An integral fit of the original positive profiles

Use the actual complete set P* and the calibrated definitions from
[the sparse-anchor handoff](NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md):

    c = floor(sqrt(x)),  m = 4 floor(x/4),
    d_p = floor(c x/p)-c,  h_p = v_p(J_cal),
    beta_p = d_p-floor(d_p/6),
    alpha_p = d_p-floor((h_p-6)_+/6),
    delta_p = beta_p-alpha_p,
    R_full = product_(p in P*) p^delta_p.

The existing capacity bounds give

    d_p/2 <= alpha_p,beta_p <= d_p,
    alpha_p <= 2 beta_p,  beta_p <= 2 alpha_p.       (1)

For each base prime p use the two positive roots u,u' of

    X^2-(2p+1)X+p^2 = 0.

These are `upper p` and `lower p` in
[NativePositiveTwist.lean](NativePositiveTwist.lean). They are algebraic
integers, u u'=p^2, and at each embedding above p one of them is a unit.
At every embedding above a different prime both are units. Choose u to
be the unit root at the selected embedding, and use this SAME u for the
two original profiles. Define

    t_D = p^alpha u^(beta-alpha),
    t_E = p^beta  u^(alpha-beta).                  (2)

These expressions are integral without any additional rational clearing.
For example, if beta<alpha, the first expression is exactly

    t_D = p^(2 beta-alpha) (u')^(alpha-beta),       (3)

whose exponents are nonnegative by (1). If alpha<=beta its displayed
expression in (2) already has nonnegative exponents. Interchange alpha
and beta for t_E. In particular

    t_D t_E = p^(alpha+beta),
    v_j(t_D) in {alpha, 2 beta-alpha},
    v_j(t_E) in {beta, 2 alpha-beta}.              (4)

Here valuations are normalized by v_j(p)=1. At the selected unit root
they read alpha and beta respectively. Integrality holds at EVERY
embedding j, not just at the selected embedding or its complex
conjugate. The roots and the chosen fitted depths are positive real
numbers, so complex conjugation fixes them.

The hosted-checked declarations `pairedDepth_reading`, `paired_capacity`,
`pairedDepth_integral`, `pairedDepth_norm_le_one` and
`pairedDepth_selected_norm` in
[NativePairedPositiveProfile.lean](NativePairedPositiveProfile.lean)
formalize the polynomial construction and these local readings. The
polynomial integrality statement alone needs no capacity assumption;
the capacity assumption is retained in the statements identifying it
with the intended signed expression.

## 2. All-conjugate physical norms and the complete population

Write

    u^+ = p exp(epsilon_p),  u^- = p exp(-epsilon_p).

The quadratic equation gives

    cosh(epsilon_p)=1+1/(2p),  0<=epsilon_p<=1/sqrt(p).

Every complex embedding sends a chosen quadratic root to one of these
two positive roots. Thus, for the ORIGINAL depths D=p^beta and E=p^alpha,

    |log(sigma(t_D)/D)| <= |delta_p|/sqrt(p),
    |log(sigma(t_E)/E)| <= |delta_p|/sqrt(p).        (5)

In an existing physical block put E_rep for layer repetition, T for the
integral Hasse translation, J_phys=T E_rep, H=J_phys^T J_phys, and
Delta=det H. All original addresses and all retained star columns are
kept. For A_D=[1,diag(D) star], the fitted matrix is the literal

    U_t = J_phys [1,diag(t_D) star].

It has full anchored rank d at every conjugate: its oriented amplitude
determinant is a sum of positive products. If

    E_block = sum_i |delta_(p_i)|/sqrt(p_i),

then the positive summands in a_D=sum_i product_(j!=i)D_j give

    exp(-2 E_block) <=
      det(sigma(U_t)^* sigma(U_t))/det(U_D^T U_D)
      <= exp(2 E_block).                          (6)

The common Delta cancels exactly. For a restored full-product frame
J_phys diag(D) B with fixed square B, the same conclusion follows
immediately from its determinant, without any positivity assertion
about the entries of H.

For untranslated stars in the original counting metric, (6) also
follows from the positive omit-one Gram formula. It must not be justified
for bare Hasse-translated stars by commuting the depth diagonal past T:
that commutation is generally false. The existing Hasse/anchor transport
prices remain available for that separate reading.

The calibration gives |delta_p|=O(c) uniformly on P*. Therefore

    E_full := sum_(p in P*) |delta_p|/sqrt(p)
      = O(c sqrt(x)),
    (6/c) E_full = O(sqrt(x)).                    (7)

Even the sum over all integers bounds the sum used here; no square-root
prime-cancellation estimate is involved. In the served incidence sum
each prime occurs once per original top and per active row. Its
multiplicity cancels under 6/(c k |tops|). Unserved labels are included
once in the separate complete product, rather than being assigned
invented partner incidences. Pivot and rank-zero scalar factors remain
in R_full.

## 3. The same native scalar and the same retained integral preimage

For a fixed nominal row retain the actual rational price

    Q = rho A_wheel^2/F > 0,
    F = multiFactorial(nominal alpha).             (8)

The full row form has class factor one; a separate line multiplier h
changes its actual price to hQ and must be retained where that line is
used. `nonzero_projector_price` supplies the corresponding exact local
norm for every nonzero pair of actual character readings, including the
conjugate embedding. It does not identify their global scalars with Q.

With one fixed nominal coefficient map Phi, the physical Gram is Q
times the counting Gram. Multiplying both profiles by that SAME Phi
preserves (6), and their common Q cancels in their relative determinant.
If actual readings vary, their extra scalar ratio is retained; its
selected-place norm is one when `nonzero_projector_price` applies to
the same nominal row on both sides. This last finite statement alone
does not assert an archimedean equality of the readings.

All fitted t_D,i are integral and supported only at their own prime
labels. At any finite place, omitting its owner layer leaves a unit
star minor; at a place without an owner, every depth is a unit. The
original and fitted stars are consequently primitive over every local
valuation ring. Repetition and the integral Hasse inverse preserve this
fact. Thus the concrete paired lattice

    Lambda_j = Q^(-1/2) Phi(O_j^Omega)

has exactly the SAME retained coefficient preimage on X_D and on X_t.
If r=d-1 and nu_p=v_p(Q), its logarithmic index contribution is

    e_Q,p = r (-nu_p/2)_+ log p,
    delta_Q = (r/2) log den(Q).                   (9)

Fractional valuations are allowed over the algebraically closed
valuation ring, as in the source determinant argument. Both paired
lattices are used, so the height expression contains 2 delta_Q. Formula
(9) is for this explicitly constructed native lattice. It is not an
identification with the original source `Data.IndexLe`.

Choose the existing sparse anchor e_j0, retaining the original stars.
At a finite place choose its owner i, or any i when there is no owner.
Replacing just the complementary column by Q^(-1/2) J_phys e_i gives
the full recombination determinant

    Q^(-1/2) (N_t,i/N_t,j0) det(M_ret),
    N_t,i = product_(l!=i) t_l.

Its first ratio has local norm at least |Q^(-1/2)| because N_t,i is a
unit and N_t,j0 is integral. This holds for every j and j composed with
conjugation. The actual complement exponent is one, not r. The same
construction works with the existing all-ones anchor, with its actual
amplitude determinant in the denominator. Fixed baseline complement
norms are measured on the original basis, not on a place-dependent
replacement.

## 4. A zero-height algebraic full recombination really exists

The following QUOTIENT-frame construction makes the role of the full
matrix explicit. It is not the original positive D frame.
Let B=[e_0,star] at unit depth, so B is integral unimodular. Put

    F_theta = J_phys diag(u_i^delta_i) B,
    M_theta = B^(-1) diag(u_i^(-delta_i)_+) B,
    gamma_theta = product_i u_i^(-delta_i)_+.

Then

    F_theta M_theta = J_phys diag(u_i^(delta_i)_+) B,
    det M_theta = gamma_theta.                   (10)

The recombined frame is algebraically integral at every embedding, and
M_theta is also integral. At a selected place choose the owner root to
be a unit. All other roots are units there automatically. Hence

    |iota(gamma_theta)|=1,
    HeightLe 0 (|gamma_theta|^(-2)).               (11)

Complex conjugation fixes gamma_theta, so the product of the two
determinant lower bounds is exactly |j(gamma_theta)|^2. At other
embeddings gamma_theta can have large positive valuation; its same
valuation appears on det M_theta. The all-j determinant lower bound
therefore holds with equality, e_p=0 and k=1.

The full matrix mixes the retained and anchor coordinates. This is
permitted by `one_determinant`. It does not give a zero-cost witness
for `IndexLe` on the original retained subfamily. Across several blocks
one may take products of the individual height conclusions, preserving
one complement per block. That physical complement count is not
automatically the original source d-n.

With baseline F_o=J_phys diag(p_i^delta_i) B, its Gram determinant is
Delta R_block^2. The resulting height allowance is
log Delta+2 log R_block; the exact height of the fitted relative squared
determinant is 2 log R_block. Thus (10) is a favorable finite
construction, but its baseline contains the quotient determinant. It
cannot be substituted for the original supplied V without accounting
for that change of baseline. A fixed native Q is handled as in (8)-(9),
rather than deleting its retained scalar correction.

## 5. Lift back to the original baseline: what reciprocal is obtained

For the integral capacity fit (2), use restored product frames

    K_D = J_phys diag(D_i) B,
    K_t = J_phys diag(t_D,i) B.

These have the SAME original star columns as the corresponding sparse
anchored constructions; their complementary column is D_0 e_0 or
t_D,0 e_0. Its scale is exactly the restored pivot factor, not a new
free normalization. The ratio of squared determinants is

    Z_theta = product_i (t_D,i/D_i)^2.

At the selected embedding above p_i,

    |iota(Z_theta)| = |R_block^(-2)|_p,
    HeightLe(2 log R_block, Z_theta),
    HeightLe(-2 log R_block, Z_theta^(-1)).        (12)

These heights are exact: recenter by the stated fixed rational and
apply the product formula for the constant family one. The same
statement holds for the complete product R_full. With a fixed sparse
pivot the omitted reading is retained separately; changing the pivot
place by place and dropping that reading would change (12).

Thus the integral capacity fit successfully returns to the original
positive D profile, its original retained rank and its concrete native
integral preimage. What it supplies on the reciprocal side is the
SIGNED difference in (12), not the independent positive E main amount.
The literal remaining reciprocal expression is

    -2 log R_full
      = 2 sum_(p in P*)
          [floor(d_p/6)-floor((v_p(J_cal)-6)_+/6)] log p.   (13)

The exact-band calibration already pays the p>=m/6 portion by O(x)
in (13). The remaining complete sum over sqrt(x)<=p<m/6 has both signs.
Equation (13) is a computed residual, not an assumed estimate.

## 6. A fit carrying the positive E main, and its exact retained bill

One can attempt the stronger reciprocal directly while preserving an
affordable all-conjugate norm on the ORIGINAL D profile. Choose v_p>0
with v_p^2 one of `upper (p^2)` and `lower (p^2)`. It is integral and
satisfies the monic equation

    X^4-(2p^2+1)X^2+p^4=0.

At embeddings over p its valuations are 0 or 2; choose the unit one
at the selected place. Every complex conjugate has absolute value
p exp(plus or minus epsilon'_p), with epsilon'_p<=1/(2p).
Define

    s_p = p^(beta_p-alpha_p) v_p^alpha_p.          (14)

Every conjugate has log absolute value within alpha_p/(2p) of
log D_p. Since alpha_p<=d_p<=cx/p,

    sum_(p in P*) alpha_p/(2p) = O(c sqrt(x)),     (15)

again by summing over all integers if desired. Thus this more precise
fit has affordable norm transport, including all original labels.
Its selected and companion valuations are respectively

    delta_p,  beta_p+alpha_p.                     (16)

For the restored determinant ratio against D, the reciprocal now has
the genuine positive-profile height

    HeightLe(-2 log P_E, Z_theta^(-1)),
    P_E = product_(p in P*) p^alpha_p.            (17)

But a negative delta_p is now a pole at the SELECTED embedding. A
gamma of selected-place norm one cannot clear that pole at zero
retained cost. The explicit rational correction is

    C_minus = product_(p in P*) p^(-delta_p)_+,
    C_minus,i s_i = p_i^(delta_i)_+ v_i^alpha_i,

so the corrected coefficients are integral at every embedding. In a
single original star block the pole lies in one primitive functional:
one leaf coordinate, or the root sum when the owner is the root.

For the concrete native lattice in section 3 the ORIGINAL retained
index is (9). The gain fit (14) adds exactly

    lambda_p = ((-delta_p)_+-(nu_p/2)_+)_+,
    extra index = sum_p lambda_p log p.          (18)

To verify (18), first divide every retained coordinate by its original
common clearing p^(-nu_p/2)_+. The remaining owner condition is a
single primitive coordinate or sum divisible by the stated additional
power. Other coordinates and the other root embedding add no stronger
condition. The integral inverse of T and the layer selector prove
necessity as well as sufficiency. The other embedding in (16) is
integral, so the selected branch realizes the worst extra requirement.

This yields an explicit determinant computation with k=1. For a fixed
sparse pivot, let P_D,j=product_(i!=j)D_i and P_E,j similarly. The
fixed complementary column is J_phys e_j; use the block recombination
diag(Q^(-1/2),M_ret), rather than replacing it by the pole-owner
coordinate. This keeps its determinant exactly Q^(-1/2) det M_ret.
The
baseline, retained index and complementary scalar terms are

    alpha_arch = d log Q+log Delta+2 log P_D,j,
    2 delta_ret = r log den(Q)+2 sum_p lambda_p log p,
    g = -log Q,  k=1.

Consequently their sum is

    log Delta+2 log P_D,j+r log num(Q)
      +2 sum_p lambda_p log p.                   (19)

This calculation can retain an existing original baseline allowance V_D
instead of substituting the exact full determinant. If V_D bounds the
squared covolume of the ORIGINAL D star rows, adjoining the fixed
sparse anchor and using its measured norm gives

    alpha_arch <= V_D+log Q+4 log U+log n_j,
    forward allowance <= V_D+2 delta_Q
        +2 sum_p lambda_p log p+4 log U+log n_j.   (19a)

The log Q from this ONE complementary row cancels its k g=-log Q.
For the restored anchor D_0 J_phys e_0, add its actual 2 log D_0.
For the integral capacity fit (2), lambda is zero: its original
retained preimage is unchanged, so (19a) has no new opposite-sign
index. Its reciprocal is (12), rather than the stronger (17).
Thus the lift back preserves the original V_D; the unresolved extra
term for the stronger reciprocal gain is specifically (18).

The paired embedding product is always j(conjugate(gamma)*gamma);
here gamma=Q^(-1/2) is positive real, so the displayed simplification
is valid. For a varying character reading, its common native price
adds no omitted local scalar factor.

Combine (19) with the inverse height -2 log P_E,j for this SAME
fitted family. The resulting lower bound pays

    log R_j >= -(1/2)log Delta
                  -(r/2)log num(Q)
                  -sum_p lambda_p log p.         (20)

Positive valuation credit from Q cannot improve this particular route
beyond the opposite-sign bill. For each owner prime and r>=1,

    (r/2)(nu_p)_+ + ((-delta_p)_+-(nu_p/2)_+)_+
      >= (-delta_p)_+.                          (21)

The numerator term in (19) pays for the valuation credit used in (18).
Negative valuations of Q cancel their full nominal factorial through
the original retained scalar correction; they do not cancel (18).
Class multipliers belong in nu_p only where the actual paired form
contains them. Counts and Delta retain their separately measured
geometric prices. Rank-zero blocks retain their scalar R_j restoration
and its exact height; an empty retained matrix pays no such scalar.

For r>=1 the same bound applies directly to the full restored product
frames, with P_D,j and P_E,j replaced by P_D and P_E. At the owner prime
choose a NONOWNER layer l as the complementary replacement. All s_l
are units there at every embedding. Relative to the full restored
basis J_phys diag(s) B, its determinant multiplier is
Q^(-1/2)/s_l, so no further index is lost. The original retained
M_ret is still used on every star. The baseline complementary column
is D_0 J_phys e_0 and its actual squared norm is bounded by
D_0^2 U^4 n_0. For the actual high-prime depths log D_0=O(x log x);
its sum at one such pivot per original block has price
O(x^(1/2+epsilon/8) log x) after 6/(c k |tops|), using the existing
occupied-site density bound. This is within the existing positive-loss
window allowance.
This is an accounted change of complementary column, not a claim that
its unscaled norm equals the all-ones anchor norm.

Restoring every pivot and every unserved label gives the explicit
full-population deficit sum

    L_minus = sum_(p in P*) (alpha_p-beta_p)_+ log p.

Its original normalization is

    (6/c)L_minus
      = sum_(p in P*) (E_res(p/m))_- log p
          +O(sqrt(x) log x).                     (22)

The calibrated note proves the positive and negative parts separately
have positive linear main terms. Thus this specific separate-clearing
route has not obtained the desired small signed allowance. It has
constructed the actual fits and identified the exact correction that
prevents a false cancellation.

One may instead use a signed full determinant normalizer. Its selected
local norm restores R_full^(-1), and its squared inverse has exact
height -2 log R_full. This can be better than charging L_minus, but
its required independent small height bound is again (13). It is not
a zero-height unit-root normalizer: at a selected deficit prime its
valuation is nonzero.

## 7. Scope of the completed construction and the source comparison

The capacity fit (2) is a genuine new positive construction on the
original calibrated profiles: simultaneous all-embedding integrality,
the exact alpha/beta readings, affordable all-conjugate determinant
transport, unchanged physical addresses and retained rank, and no new
opposite-sign index in the concrete native scalar lattice.
In particular it supplies the original-V_D forward inequality (0),
with the actual single-complement exponent and the original concrete
delta_Q, rather than only a forward statement on a quotient frame.

The alternative fit (14) genuinely supplies the stronger positive E
reciprocal on the same D baseline, but its exact retained price is
(18). These conclusions distinguish two different fits; one cannot use
the integrality of (2) and the reciprocal gain of (14) as if they came
from the same maps.

The identity t_D t_E=DE also gives a literal coordinatewise mixed
pairing independent of the fit. Both depths are real positive, however,
and complex conjugation fixes each separately. The conjugate lattice
in `one_determinant` therefore does not turn the D-fit into the E-fit
automatically. Using that mixed pairing requires an actual dual or
comparison-map identification; it is not the same-family Hermitian
Gram merely by its product identity.

The pinned source's independent reciprocal comparison is on the same
actual lift maps as its forward comparison. It is not automatically
the reciprocal in (12) or (17). Its period identities and tested
integral operators must supply any more economical arithmetic
numerators or retained lattice than the concrete scalar construction
priced in (18)-(21). The calculations above do not prohibit such a
construction. They isolate which gain and which local integral
preimage have actually been constructed.

For a complete incidence product one may add the block determinant
height inequalities. This retains the physical sum of complement
counts and every complete-label scalar. It does not identify that
count, the chosen rows, their V and delta, or their determinant family
with the original `ForwardHeightComparison`. No assertion that the
physical one-complement count satisfies the production rank quota is
made here.

No Lean was run locally and no source forward theorem or terminal
RH theorem is imported by this paper argument.
