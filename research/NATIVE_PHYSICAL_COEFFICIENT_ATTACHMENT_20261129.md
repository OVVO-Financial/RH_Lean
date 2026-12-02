# Exact coefficient attachment on the existing physical Hasse rows

Status: concrete native coefficient identities, with Lean proof source in
[NativePhysicalCoefficientAttachment.lean](NativePhysicalCoefficientAttachment.lean).
Hosted verification is recorded below. The literal forward-height cut and
its identification with the qualified arithmetic theta family remain OPEN.

The follow-up [common-range arithmetic attachment](NATIVE_COMMON_RANGE_ARITHMETIC_ATTACHMENT_20261129.md)
proves a stronger relative comparison using the existing anchored frames:
any common nondegenerate coefficient kernel preserves their determinant
ratio, one physical Gram discriminant clears each projected determinant,
and the Hasse map preserves the monotone degree-clearing lattice exactly.
It also gives a local completion retaining one complementary direction
per anchor. These paper derivations narrow the bare-star projection
issue discussed below; they are not additional Lean verification claims.

This note corrects an overbroad obstruction in the previous discussion:
the size of the nominal factorial is not, by itself, an obstruction to
the comparison. A common factor cancels at equal retained rank. It can
also cancel against the actual scalar term of the forward determinant
argument. The correct questions concern the common coefficient block,
the admissible integral test lattice, and the original determinant
reading.

## 1. Objects kept fixed

Fix one original source/site block. Let Omega be its original physical
address set, X_D and X_E its original r-column star matrices, and

    T = translation(profile, 1),   R = translation(profile, -1).

The source theorems in `NativePhysicalJetTransport.lean` give RT=TR=I,
integral T and R, determinant one, and squared operator norms at most
U^4 in the original counting metric. Every original address and layer
is retained. The profile-dependent CRT inverse of X_D is denoted H_D;
H_D R is the existing inverse of TX_D. The common transport R does not
make H_D independent of D.

Fix that block's original nominal multiindex alpha, its positive rational
squared scale rho, class multiplier h, and two actual wheel readings z
and z'. Put s=sqrt(rho) and F=multiFactorial(alpha). These parameters
may vary between original blocks. A cancellation below requires that
the stated scalar be common to the two frames being compared within
one block. If their actual readings differ, their ratio is retained.

The Fock convention in `NativeThetaFock.lean` is linear in the first
argument:

    <P,Q> = sum_beta beta! coeff_beta(P) conjugate(coeff_beta(Q)).

## 2. Construct the compatible coefficient evaluation

For a real physical vector u on Omega, define the vector-valued
polynomial

    Phi_z(u)(a) = measuredTest alpha s (z*u(a))
                = (s*z*u(a)/F) X^alpha.

The address a is the existing external direct-sum index. It is not an
extra polynomial variable, an added retained row, or a replacement of
the nominal degree by the prime-exponent degree of a physical integer.

Let Pi_alpha be the existing derivative projection. On these monomials
it is the identity. The existing `RankOne.projected_test_pair` gives

    h sum_a <Phi_z(u)(a), Pi_alpha Phi_z'(v)(a)>
      = q(z,z') sum_a u(a)v(a),                         (1)

    q(z,z') = WheelFit.tested alpha rho h z z'
            = h*rho*z*conjugate(z')/F.

This is the literal native tested coefficient, not a new scalar defined
from the target height. Substitution of `WheelFit.readAt` for both
readings is the theorem `readAt_pair` in the new file.

For any two real column matrices X,Y on Omega, (1) gives the matrix
identity

    Pair_alpha(X,Y) = q(z,z') (X^T Y).                 (2)

Consequently the original contragredient transport satisfies

    Pair_alpha(TX, R^T Y) = q(z,z') X^T Y.             (3)

Equation (3) preserves both readings, their class multiplier, the actual
nominal factorial, and the entire physical pairing table. A mixed
pairing still must not be substituted for the same-conjugate positive
Gram in an application that requires the latter.

For integral physical amplitudes, the physical dot product in (1) is
an integer. Therefore at every finite place its norm is at most one:

    |rowPair(u,v)|_p <= |tested(alpha,rho,h,z,z')|_p.   (3a)

The new `integer_rowPair_place` and `readAt_integer_pair_place` transfer
the literal existing `exact_projector_price` to those same rows, with
no added local allowance. This is not a proof that the original scalar
allowance is small. `common_native_allowance` bounds it by the logarithm
of an explicit least common denominator and leaves comparison to the
compact budget open. Its multirow determinant theorem has distinct
nominal indices and different class-factor conventions; we use the
literal line theorem and the separately proved matrix identity (2).
Locally integral sparse duals are handled by their explicit table (6),
not by silently treating them as globally integral vectors.

## 3. Common integral recovery on the same rows

The existing derivative vector is d_alpha=X^alpha/s. Its pairing with
each component is

    <Phi_z(u)(a),d_alpha> = z*u(a).                    (4)

Thus componentwise derivative evaluation followed by the existing
integer Hasse inverse gives

    R DerivativeRead(Phi_z(TX_D)) = z X_D,
    H_D R DerivativeRead(Phi_z(TX_D)) = z I_r.         (5)

The first equality is `physical_recovery`; the second follows by the
existing integer CRT inverse. No inverse of z is used. For nonzero z,
(5) proves that the retained columns are still independent. It recovers
z times the identity, and does not assert integral recovery of I_r
when z is a nonunit. That scalar must be kept in the lattice or scalar
normalization used by the application.

The common count correction from
[the paired physical evaluation note](NATIVE_PHYSICAL_PAIRED_EVALUATION_20261129.md)
also survives unchanged. With W_D^j the sparse dual, Z_D^j its
count-cleared version and C_j(n) the original integral count table,

    Pair_alpha(TX_D, R^T Z_D^j) = q C_j(n),
    (R^T W_D^j) C_j(n) = R^T Z_D^j.                  (6)

The same C_j(n) works for D,E and their common maximum on every original
address. Its previously proved local prime-part bill is unchanged.

## 4. The paid physical norm bound transfers exactly

Direct monomial evaluation gives

    sum_a ||Phi_z(u)(a)||_Fock^2
      = Q_z sum_a |u(a)|^2,
    Q_z = rho |z|^2/F.                               (7)

The equality is `onRows_energy`, derived from `measuredTest_norm`.
Multiplying the existing physical energy inequality by Q_z >= 0 proves

    ||Phi_z(Tu)||^2 <= U^4 ||Phi_z(u)||^2,
    ||Phi_z(Ru)||^2 <= U^4 ||Phi_z(u)||^2.             (8)

No new degree, factorial estimate, or norm hypothesis is needed. The
same nominal scalar occurs at every address, so it can be factored
before applying T or R. This is materially different from an arbitrary
nonconstant factorial metric placed after Hasse mixing.

For z nonzero, the positive Gram on r retained columns is

    G_coeff(TX_D) = Q_z (TX_D)^T(TX_D).

Since D and E have the same retained rank,

    det G_coeff(TX_D) / det G_coeff(TX_E)
      = det((TX_D)^T TX_D) / det((TX_E)^T TX_E).       (9)

All r copies of F, rho and |z|^2 cancel exactly. The theorem
`pairMatrix_relative` proves the more general scalar-pairing version.
If the readings or scales actually differ, the right side of (9)
instead has the explicit factor (Q_D/Q_E)^r. An equality of local
norms at one place is not an equality of these global scalars.

The original two-sided Hasse norm bound gives signed log-covolume
distortion at most 4r log U for D versus E. Summing the original
incidences and applying the original normalization bounds it by

    24 |P| log U/c = O_epsilon(x^(1/2+epsilon)).       (10)

Here c=floor(sqrt(x)), |P|<=x and U<=(x+1)exp(x^epsilon), as in the
physical-transport note. No extra log-factorial loss is introduced.
The count correction retains its separate safe allowance
12 |P| log U/c. Neither calculation removes rank-zero scalar blocks,
omitted pivots or unserved factors from the full population.

## 5. Apply the common-scalar part of the forward determinant argument

At the pinned source, `one_determinant` uses the bound

    alpha_arch + 2 delta + k g.

The term g bounds the signed height of |gamma|^(-2); it is not an
ordinary nonnegative logarithmic height. For a common positive rational
Q multiplying an integral physical pairing, take

    gamma = Q^(-1/2),   g = -log Q.

The constant family Q has `HeightLe (-log Q)` using multiplier Q^(-1):
its finite product is one and every complex conjugate of the multiplier
has absolute value Q^(-1). Extend the displayed coefficient map
complex-linearly from physical coordinates. There is an inner-product
convention to preserve here: native `fockInner` is linear in its first
argument, whereas the compact theorem's Lean inner product is linear
in its second. For that theorem use

    inner(Phi(x),Phi(y)) = Fock(Phi(y),Phi(x))
                         = Q sum_a conjugate(x_a) y_a.

This reversal leaves the positive Grams of the real physical frames
unchanged. Define the finite test lattice by

    Lambda_j = gamma Phi(O_j^Omega).

For x in Lambda_(j composed with conjugation) and y in Lambda_j, the
displayed inner product is j-integral: j(conjugate(x_a)) and j(y_a)
are integral, and gamma^2 Q is exactly one. For integral physical columns, the common
recombination gamma I_r has determinant gamma^r; no further scalar
index is hidden. The baseline log-Gram allowance is

    alpha_arch = r log Q + alpha_physical.

Thus the actual determinant expression cancels the common scalar:

    alpha_arch + r g = alpha_physical.               (11)

This full-block example takes k=r because gamma rescales all r columns.
The literal forward cut instead uses k=d-n on the complementary rows.
Equation (11) does not authorize replacing that complement exponent by
r or asserting its db allowance: the retained index and the actual
integral lattices must still be matched. The relative determinant
cancellation (9) is algebraic and does not depend on making that
replacement.

For example, with pairing Q=1/F on d=n+k coordinates, scaling only
the k complementary coordinates by sqrt(F) leaves the n retained
pairings nonintegral. Scaling the retained coordinates as well costs
e_p=(n/2)v_p(F)log p and hence 2 delta=n log F. The three terms
-d log F+n log F+k log F cancel correctly. Dropping the retained
index term would create a false saving. Whether the actual `IndexLe`
already supplies the needed integral retained frame is part of the
remaining source identification.

This shows why charging the full common factorial as an unavoidable
additional loss would be wrong. Ordinary coefficient-integrality and
the paired-integrality hypothesis of `one_determinant` are different
requirements. The displayed normalization satisfies the latter for
this explicitly constructed direct sum.

It also identifies what this instantiation actually proves. For two
fixed integral physical frames its resulting height inequality says
that the target integer Gram determinant is at least one. This is a
valid forward determinant conclusion; it does not independently give
the original signed prime gain. To use the stronger arithmetic
conclusion, Lambda_j and Phi must be identified with the qualified
test lattices and the actual fixed maps of the literal forward cut.

## 6. The exact finite bill when profile arithmetic is retained

For fixed pivot j, the original cross table has integral unimodular
diagonalization

    B_j = A_j^T diag_{i != j}(D_i/E_i) A_j^(-T).

For this rational invariant-factor calculation assume q is a nonzero
rational scalar. Actual nonzero character coefficients have the same
local norm as the rational `payment` by `nonzero_projector_price`, so
the same valuation calculation applies at each specified embedding.
At a prime p put nu=v_p(q), delta_i=v_p(D_i/E_i). The elementary-divisor
valuations of q B_j are nu+delta_i. Hence the minimal full-rank integral
preimage index has exponent

    sum_{i != j} max(0,-nu-delta_i).                 (12)

One common correction making both qI and qB_j integral has exponent

    sum_{i != j} max(0,-nu,-nu-delta_i).             (13)

For nu=-t<=0 this is rt+sum(-delta_i)_+. Removing the shared scalar
removes rt, with the signed profile information still explicit.

For the single counted table q B_j C_j(n), formula (12) replaces
delta_i by delta_i+kappa_i, where kappa_i=v_p(n_i). If the count table
is applied to both qI and qB_j, the two tables are q C_j(n) and
q B_j C_j(n). Their common additional correction has exponent

    sum_{i != j} max(0,-nu-kappa_i,-nu-delta_i-kappa_i),

in addition to the already-paid count exponent sum kappa_i. This
counts each actual correction once.

At the place-dependent owner pivot, every retained D_i/E_i is a p-unit,
so the normalized local cross table has no depth pole. However,

    det B_j = R_block/(D_j/E_j).

Restoring the omitted factor restores its exact arithmetic valuation.
Putting that factor into gamma instead does not erase it: its signed
height belongs in g. No negative-part bill is asserted for the owner-
pivot table alone, and no factor is counted twice.

## 7. What the actual formal-group source already proves

`NativeThetaInvariantPrincipalSymbol.formalColumnJet_principal` is an
existing stronger connection to the actual formal group. For a supplied
germ f vanishing in total degrees below |a|, normalized coordinate
directions, and the actual gauge g_0, it proves

    formalColumnJet(f,a) = a! coeff_a(f) g_0.         (14)

It uses the actual formal-group law; it does not replace it by the
additive law. To substitute (14) into `shortValueOfFormalGerms`, the row
directions must be identified with the normalized coordinate directions
indexed by Fin(1) x Fin(d). For arbitrary source directions the principal
symbol contains their actual coefficient contraction instead. Under
the stated coordinate identification, put

    gamma_0 = constantCoeff(exp(N^2 * lineGauge(actW0,phi))),
    a_(m,b) = columnExponent(m,b).

The full source normalizer then gives

    Short(P) = gamma_0^n /
      (beta * index * |Q| * N^(totalDegree P))
      * sum_q w_q sum_j sum_m coeff_m(P)
          (product_b a_(m,b)!)
          (product_b coeff_(a_(m,b))(f_(q,j,b))).      (15)

Equation (15) applies under that coordinate-direction identification
when each actual germ in that term vanishes below the required column
degree. For arbitrary supplied germs, the corresponding identity is the
associated-graded formula, rather than an equality of the full jets.

That distinction has a concrete reason. For the one-dimensional formal
group F(X,Y)=X+Y+CXY and zero gauge, the invariant derivative is
D=(1+CX)d/dX, so

    D^2 f(0) = 2 coeff_2(f) + C coeff_1(f).

The formal-group axioms alone give no upper bound for C in terms of the
physical cutoff U. Thus a lower-triangular formal-group change cannot
simply be declared to be the already measured binomial Hasse matrix.
The vanishing condition in (14), or a proved bound for the actual lower
terms, is substantive. This example is a limitation of a general
inference, not a counterexample for the calibrated arithmetic data.

## 8. The still-unproved equality is now explicit

The direct sum above is a genuine measured native coefficient family.
To identify it with an existing arithmetic lift K_D, the required
coefficient statement, after its stated normalizers, is

    F coeff_alpha(K_D) = s z T X_D                 (on Omega).  (16)

For tested evaluation, only (16) is needed: other monomials are
orthogonal to the alpha test. For equality of full positive Grams,
the orthogonal remainder must also be accounted for. Projection gives
a positive-semidefinite lower bound automatically; an upper bound for
the full Gram needs control of that remainder in the required
direction. The integer recovery alone supplies neither its vanishing
nor its upper norm bound.

In the pinned compact source, `exists_test_form_inner_kernelForm` proves
an arithmetic evaluation identity using `IsTestForm`, harmonic/Weyl
coefficients, class sums, gauge integrality and orthogonality to false
lifts. The primitive coefficient-pairing calculation is a component
of that proof. The new direct sum has not been proved to satisfy all
of those source conditions on the actual retained family.

There is a more precise formulation in the compact comparison-form
construction. `exists_comparison_forms` supplies a common surjection
A from actual tables to good forms and maps gl_theta with

    u_theta^* gl_theta = gamma_theta A.

Its eligible tested vectors are gl_theta(A^*y), not arbitrary table
coordinates. One sufficient native attachment is therefore a controlled
inclusion of the physical table span in range(A^*), with its original
metric and integral structure. In the actual table metric the projector
is Pi=A^*(AA^*)^(-1)A. For an explicitly identified physical column
matrix U, the metric defect is exactly

    U^*U - U^*Pi U = ((I-Pi)U)^*((I-Pi)U) >= 0.      (17)

Exact preservation is Pi U=U. A lower comparison
U^*Pi U >= (1-eta) U^*U, 0<=eta<1, pays at most
-(r/2)log(1-eta) in log covolume. Neither the existence of ambient
class-coordinate delta forms nor surjectivity of A proves this
restriction estimate.

The source itself has an alternative that should be retained. Its
`det_compressedGramOp` gives

    normDet(u_theta)^2 det(S_theta)
      = H^d |gamma_theta|^(2d) det(AA^*),             (18)

where S_theta is the positive compression of H gl_theta gl_theta^*
to the lift image. Here H is the common positive operator scalar
(`smallHookNumber` in the source application), not an identification
with the native class multiplier h. The same det(AA^*) cancels across twists; it need
not be bounded separately. Thus (17) is a sufficient route, not a
mandatory new requirement imposed on the source proof. A native
identification of the two actual lifts and an independent bound for
their compressed operators is another valid route.

For two injective lifts on that same d-dimensional domain, with the
same positive H and the same surjective A, division of (18) gives the
exact comparison

    normDet(u_D)^2 / normDet(u_E)^2
      = |gamma_D/gamma_E|^(2d) det(S_E)/det(S_D).

Equivalently, the signed log-covolume difference is

    d log|gamma_D/gamma_E|
      + (log det(S_E) - log det(S_D))/2.

This isolates the precise quantity for which an independent arithmetic
estimate is needed. It introduces no error term from the common table
and does not require A to be an isometry. Identifying both physical
frames with those actual lifts, and qualifying their compressed
operators for the source estimates, remain part of the construction.

The finite physical counterpart of (18) is explicit. Put U_D=TX_D,
G_D=U_D^T U_D, Y_(D,j)=R^T W_D^j, and
P_D=U_D G_D^(-1) U_D^T. Since U_D^T Y_(D,j)=I for every pivot,

    P_D Y_(D,j) = U_D G_D^(-1),
    Gram(P_D Y_(D,j)) = G_D^(-1),
    det(G_D) det(Gram(P_D Y_(D,j))) = 1.             (19)

The common table is indeed I, independent of both depth and pivot.
However, local integrality of Y_(D,j) does not imply local integrality
of its positive compression. For the diagnostic physical slots 1--7,
counts (2,3,2), and D=(8,9,5), the measured Hasse Gram is

    G_D = [[464,-51],[-51,120]],
    det G_D = 53079 = 3*13*1361.

At 13 and 1361 the original sparse dual is integral, while G_D^(-1)
has entries of valuation -1. The exact script verifies this. These
same projected vectors are obtained from the globally integral CRT dual
(H_D R)^T: its pairing with U_D is I, and its projected Gram is again
G_D^(-1). Thus the issue is not a denominator introduced solely by a
particular sparse test. These
arbitrary diagnostic depths do not disprove the intended arithmetic
estimate; they show the additional price introduced by the actual
retained-range projection. The nominal componentwise projector in
sections 2--4 and this physical range projector are distinct.

This calculation concerns the unanchored r-column range. The already
constructed anchor-plus-star frames instead have the common range T E,
independent of depth, with projector J(J^T J)^(-1)J^T. The follow-up note
proves its depth-independent determinant bill and preserves the original
anchor correction. Thus (19) is not a general obstruction to a native
common-table comparison.

Tensoring one qualified seed pair does not automatically supply the
missing common map. Explicitly, take a seed u_theta:C->H_theta,
g_theta:T_0->H_theta and a surjection A_0:T_0->C with
u_theta^* g_theta=gamma_theta A_0 and gamma_theta nonzero. Put V=C^Omega,
W=C^r and let B_theta:W->V be the original injective physical frame. The rank-preserving
tensor lift U_theta=(u_theta tensor I_V) B_theta satisfies

    U_theta^* (g_theta tensor I_V)
      = gamma_theta B_theta^* (A_0 tensor I_V).

Surjectivity of A_0 makes this common only when the B_theta^* maps
are common, up to an explicitly absorbed scalar. Choosing dual frames
B_theta^* Y_theta=I restores a common map:

    U_theta^* (g_theta tensor Y_theta)
      = gamma_theta (A_0 tensor I_W).

The source's `tst` condition must now hold relative to the orthogonal
complement of range(U_theta), which includes the extra physical
complement range(u_theta) tensor range(B_theta)^perp. Qualification
relative to the full tensor lift range does not prove this stronger
condition. With G_theta=B_theta^* B_theta, the physical projection is
B_theta G_theta^(-1) B_theta^*, and its projected dual has the Gram in
(19). More explicitly, if t_theta is the scalar of the seed compressed
operator H pr_range(u_theta) g_theta g_theta^* on its one-dimensional
range, the repaired tensor compressed operator is conjugate via U_theta
to t_theta G_theta^(-1). Its determinant is exactly

    det(S_theta) = t_theta^r / det(G_theta),

independently of the chosen dual. For B_theta=TX_D, G_theta is an
integer positive Gram, so det(G_theta)>=1 and every field conjugation
fixes it. Consequently the seed determinant bound does transfer at
every complex embedding, without an added archimedean loss:

    |sigma(det S_theta)| <= |sigma(t_theta)|^r.

At a finite place the exact factor is instead

    |det S_theta|_p = |t_theta|_p^r p^(v_p(det G_theta)).

The actual seed numerator may cancel some or all of that factor; such
cancellation must be proved for the original data. A seed upper bound
alone does not price the new finite denominator. This calculation
concerns the proposed tensor construction and is not a claim of
circularity in the original arithmetic source proof. Thus the tensor
repair returns to a concrete finite compression and qualification
issue; rank alone is not the obstruction.
Likewise, a cheap synthetic tensor `IndexLe` would still
need its actual intertwining with the fixed D.Theta on D.rows and the
original integral-form lattice. No automatic extra index loss is
asserted merely from tensoring an integral frame.

The current Adriazola reconstruction separately records realization
by integral test forms, normalized kernel/period identities and
auxiliary-form spanning/size among its construction inputs. Its
arithmetic local calculations are useful sources for (14)--(16), but
do not by themselves instantiate the missing native map.

## 9. A primitive realization inside the actual Weyl coefficient lattice

As in section 1, this construction is for one original source/site block.
It preserves that block's physical column rank. Independence of different
blocks after the arithmetic map is part of the full family identification.

The pinned coefficient source supplies more than an abstract Fock
analogy. At the original degree B_tau at each embedding, put

    F_0 = product_tau B_tau!,    F_a = alpha_a!,
    q_a = F_0/F_a.

For every admissible monomial alpha_a supported in the original selected
rows, `exists_int_vector_harmonicPoly_eq` constructs an integer Weyl
vector v_a with harmonic polynomial q_a X^(alpha_a). For distinct alpha_a,
the actual Weyl Gram is exactly

    <v_a,v_b>_Weyl = if a=b then q_a else 0.         (20)

Indeed `toPoly_eq_rename_harmonicPoly` identifies their polynomials,
`fockPairing_toPoly_toPoly` identifies the Fock pairing with the hook
number times the Weyl pairing, and `hookNumber_eq_prod_factorial` makes
that hook number F_0. Orthogonality of distinct monomials and
q_a^2 F_a=F_0 q_a prove (20). The huge common nominal factorial cancels
inside this actual metric calculation.

There is a useful conditional construction of a small range of q_a
without changing any prescribed degree. It requires available original
coordinates; that capacity is a proof obligation, not a new parameter
choice. The qualified rank-12 kernel has 12 coordinates per embedding.
Reserve coordinate zero for homogenization. Let K=ceil(log_2(U+1)). If
the original degrees and embeddings permit integers

    0<=d_tau<=min(11,B_tau),    sum_tau d_tau=K,

assign the K bits of each original physical integer address to these
existing coordinates. Set its coordinate-zero exponent at tau to
B_tau-m_tau(a), where m_tau(a) is the number of its nonzero assigned
bits there. These monomials are distinct and keep each degree B_tau.
No address is removed or replicated. Since the tag exponents are 0 or 1,

    q_a = product_tau (B_tau)_(m_tau(a)),
    q_a divides C = product_tau (B_tau)_(d_tau),
    1<=q_a<=C,    log C<=K log(B_max).               (21)

Here (B)_j is the falling factorial and B_max>=1 bounds the original
degrees on the assigned sites. The common multiple C, rather than the largest individual
q_a, controls integral recovery; its price is independent of the number
of physical addresses.

The selected native regime supplies the needed number of coordinates
without enlarging its host. With log b=x^epsilon and U<=(x+1)b,
K=O(x^epsilon+log x). The host-size bound in
`nativeConstructedDyadicGzPayment`, its original density lower bound,
and `alpogeNativeThickPositiveSites_card` give

    #thick = #T2 >= x^(2+7 epsilon-epsilon/100).

This exceeds K for all sufficiently large x. Assign one bit to each
of K distinct existing thick positive sites. At the native prescribed
orders B_tau=ceil(w_tau), their original bounds give
b<=B_tau<=b+h+1. Thus d_tau is only 0 or 1 and

    C = product_(K assigned sites) B_tau,
    log C <= K log(b+h+1).

The allocation is an elementary consequence of the selected scale,
not a claim for arbitrary b>=exp(x^epsilon). An explicit identification
of these native orders with the arithmetic X.jetDeg is still required;
the generic physical transport theorem alone does not supply it.

Let S have the integer coordinate columns v_a and G_W be the actual
integer Weyl Gram. Equation (20) gives S^T G_W S=diag(q_a). Therefore

    R_tag = diag(C/q_a) S^T G_W

is an integer matrix satisfying R_tag S=C I. On the unchanged physical
Hasse frame this gives the explicit recovery

    (H_D R) R_tag S T X_D = C I_r.                 (22)

Thus this coefficient-module construction preserves the original
retained rank. Its one-sided saturation index divides C^r, because
every Smith invariant is killed by the integer decoder in (22).
The logarithmic index price is at most r log C; two separately paid
conjugate corrections still follow the original 2 delta convention.

Its measured energy and determinant are equally explicit:

    ||S u||_Weyl^2 = sum_a q_a |u_a|^2,
    G_Weyl(S T X_D) = (T X_D)^T diag(q_a) (T X_D).

The two-sided physical U^4 bound is preserved with a further factor at
most C in squared operator norm. A sharper direct comparison gives
signed log-covolume-ratio error at most

    4r log U + (r/2) log C
      <= 4r log U + (r/2) K log(B_max).             (23)

For (23), each weighted log-Gram correction is in the SAME interval
[0,r log C], so their difference has absolute value at most r log C.
Under actual bounds log U, log B_max=O(x^epsilon+log x), the extra
normalized term would have the form O(sqrt(x) log U log B_max), which
is within a small-exponent window after the original epsilon rescaling.
Those original degree/capacity bindings must be established before
using this conclusion for the full native family. The binary encoding
also retains T as the original matrix acting on coefficients; it does
not claim that a shear of the new binary monomials is that matrix.

There is no residual factorial obstruction at the coefficient-module
level. But (20) is not the arithmetic projected Gram. The source
`exists_test_form_inner_kernelForm` carries each admissible monomial
to an actual `IsTestForm` through `pointForm` and three `xiSum` maps,
with its full class-sum, vacuum, L-value and modKernel normalizers.
The coefficient-module decoder does not yet descend through this map.
In particular, admissibility does not supply the favorable nonzero
kernel coefficient chosen in the separate `depth_indicator_jet` step.

A rank check makes the distinction precise. `DenominatorLe.rank_one_bound`
projects all its test forms onto the SAME line spanned by `trivialLift`.
For any family Xi_a, the matrix

    h' <Xi_a, pr_(C trivialLift) Xi_b>

is an outer product and has rank at most one. When r>1 it cannot equal
the positive coefficient Gram in (20) or its full-rank r-column physical
restriction, nor dominate that Gram by any positive constant: a
nonzero vector in the projected pairing's kernel contradicts such a
lower bound. Independent actual lift directions and their common
table can supply the larger rank in the full source proof; varying
the monomial alone does not supply those directions. This is why the
coefficient realization, though constructive and economical, does not
by itself discharge the qualified arithmetic attachment.

## 10. Verification and source references

- Lean source: `NativePhysicalCoefficientAttachment.lean`; hosted
  warning-fatal compilation PASSED at commit
  `51168ce6f31bfce05fc8ffc6b5301cb09844cb9d`, source blob
  `18a3bce7a9d9fd90742e7913dba35d6839eec95b`.
  [Targeted job 141436305267](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46291578158/job/141436305267)
  compiled the new file (`compiled=1 cached=19`) and then passed the
  required artifact-reuse check (`compiled=0 cached=20`). Later
  documentation-only changes retain this exact verified Lean source.
- The initial submission at `d5bcdc1` reached the new file after its
  prerequisites compiled, then failed three fatal tactic-linter checks.
  The repair removed two unnecessary tactic combinators and one
  unreachable tactic. No theorem statement or validation gate changed.
- The new Lean file covers the literal native rank-one attachment in
  sections 2--4. The forward normalization, tensor comparison and Weyl
  tag construction above are paper derivations and source identifications,
  not additional claims of native Lean verification.
- Exact diagnostics: `check_native_physical_paired_evaluation.py` now
  evaluates nominal monomials over Gaussian rationals, their literal
  Fock pairings, integer Hasse/CRT recovery, equal-rank determinants,
  unchanged physical energy, and scalar-shifted finite invariant
  factors. It also checks that an orthogonal remainder can preserve
  the tested coefficient while enlarging the full Gram.
- The finite inputs vary depth profiles deliberately. They are
  diagnostics of the proved identities, not a claim that arbitrary
  profiles arise from the original factorial certificate.
- No new RH assumption, arbitrary assigned height, altered degree,
  cropped population, or conditional RH endpoint is introduced.
- The tensor and homogeneous-coefficient calculations were independently
  reviewed as mathematical derivations. Their source hypotheses remain
  explicit. The targeted Lean receipt does not close the full forward
  cut, establish the original retained-rank quota after the arithmetic
  map, or certify the terminal RH declaration.

Primary source pointers:

1. [Pinned one-determinant theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean).
2. [Pinned qualified coefficient evaluation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/HeckeValueHeight.lean).
3. [Adriazola construction register](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/3dd303f7af5190d7cc3cb3c23a2e8b072e6518d8/canonical/sections/register.tex).
4. [Pinned common comparison forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean)
   and [compressed Gram determinant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean).
5. Native source: `NativeThetaFock.lean`, `NativeRankOneEulerRepayment.lean`,
   `NativeWheelFitProjector.lean`, `NativeThetaJetEvaluation.lean` and
   `NativeThetaInvariantPrincipalSymbol.lean`.
6. [Pinned integral monomial vectors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean),
   [actual Weyl/Fock Gram](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/Gram.lean),
   and [hook and polynomial identifications](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/AlgebraicPartDefs.lean).
7. [Pinned arithmetic rank-one projection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/RankOneDenominator.lean).
8. [Native selected host and density hypotheses](../RHLean/Analysis/AlpogeThin/NativeConstructedDyadicGzPayment.lean)
   and [actual thick-site cardinality](../RHLean/Analysis/AlpogeNativeThickFreezing.lean).
