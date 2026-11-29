# Exact coefficient attachment on the existing physical Hasse rows

Status: concrete native coefficient identities, with Lean proof source in
[NativePhysicalCoefficientAttachment.lean](NativePhysicalCoefficientAttachment.lean).
Hosted verification is recorded below. The literal forward-height cut and
its identification with the qualified arithmetic theta family remain OPEN.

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
has absolute value Q^(-1). Define the finite test lattice by

    Lambda_j = gamma Phi(O_j^Omega).

Both conjugate test lattices have integral pairings, because the factor
gamma^2 Q is exactly one. For integral physical columns, the common
recombination gamma I_r has determinant gamma^r; no further scalar
index is hidden. The baseline log-Gram allowance is

    alpha_arch = r log Q + alpha_physical.

Thus the actual determinant expression cancels the common scalar:

    alpha_arch + r g = alpha_physical.               (11)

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

At a prime p put nu=v_p(q), delta_i=v_p(D_i/E_i). The elementary-divisor
valuations of q B_j are nu+delta_i. Hence the minimal full-rank integral
preimage index has exponent

    sum_{i != j} max(0,-nu-delta_i).                 (12)

One common correction making both qI and qB_j integral has exponent

    sum_{i != j} max(0,-nu,-nu-delta_i).             (13)

For nu=-t<=0 this is rt+sum(-delta_i)_+. Removing the shared scalar
removes rt, with the signed profile information still explicit. Count
correction replaces delta_i by delta_i+v_p(n_i) and charges the count
table's own determinant.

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
additive law. Substituting (14) into `shortValueOfFormalGerms` retains
the full source normalizer. Writing a_(m,b)=columnExponent(m,b), it is

    Short(P) = gamma_0^n /
      (beta * index * |Q| * N^(totalDegree P))
      * sum_q w_q sum_j sum_m coeff_m(P)
          (product_b a_(m,b)!)
          (product_b coeff_(a_(m,b))(f_(q,j,b))).      (15)

Equation (15) applies when each actual germ in that term vanishes below
the required column degree. For arbitrary supplied germs, it is the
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

The current Adriazola reconstruction separately records realization
by integral test forms, normalized kernel/period identities and
auxiliary-form spanning/size among its construction inputs. Its
arithmetic local calculations are useful sources for (14)--(16), but
do not by themselves instantiate the missing native map.

## 9. Verification and source references

- Lean source: `NativePhysicalCoefficientAttachment.lean`; exact-head
  hosted verification pending at initial submission.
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

Primary source pointers:

1. [Pinned one-determinant theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean).
2. [Pinned qualified coefficient evaluation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/HeckeValueHeight.lean).
3. [Adriazola construction register](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/3dd303f7af5190d7cc3cb3c23a2e8b072e6518d8/canonical/sections/register.tex).
4. Native source: `NativeThetaFock.lean`, `NativeRankOneEulerRepayment.lean`,
   `NativeWheelFitProjector.lean`, `NativeThetaJetEvaluation.lean` and
   `NativeThetaInvariantPrincipalSymbol.lean`.
