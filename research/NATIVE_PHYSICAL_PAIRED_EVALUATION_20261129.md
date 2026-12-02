# Paired evaluation and common recovery on the physical Hasse rows

Follow-up: [the exact nominal coefficient attachment](NATIVE_PHYSICAL_COEFFICIENT_ATTACHMENT_20261129.md)
constructs the native tested kernel on these same addresses and transfers
the existing physical norm bound. In particular, a common nominal factorial
can cancel at equal retained rank, including through the forward theorem's
common scalar. Section 6 below describes the original identification issue;
it is not a proof that every such controlled attachment is impossible.

Status at the original commit: explicit paper construction and exact finite
diagnostics, without new Lean declarations. The linked follow-up adds Lean
coefficient-attachment proofs. The native forward-height supplier remains
OPEN; no conditional RH interface, population restriction, or change to the
acceptance gate is introduced.

This continues #1216 on its original physical family. Inputs are
[the physical Hasse transport](NATIVE_PHYSICAL_JET_TRANSPORT_20261128.md),
[the sparse dual](NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md), and
[the paired coefficient price](NATIVE_PAIRED_COEFFICIENT_HEIGHT_20261128.md).
The construction pays the physical transport and layer-count denominators.
It does not identify the nominal factorial coefficient kernel with the
physical one by definition.

The forward mechanism being compared is
[`one_determinant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean)
and its application in
[`LongForms`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean).
The coefficient comparisons in section 6 refer to
[`ThetaProducts`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/ThetaProducts.lean)
and
[`KatzDivisibility`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/KatzDivisibility.lean)
at that same fixed pin.

## 1. The fixed physical family

Let the original nonempty layers be S_0,...,S_r, with n_i=|S_i|, and let
Omega be their original address set. The addresses form the same integer
interval (L,U] used by `NativePhysicalJetTransport`. Put d=r+1. For a
depth profile D, the original r-column frame is

    X_D(a,k) = D_i (1_{i=k+1} - 1_{i=0}),  i=layer(a).

In the application D_i, E_i, and M_i are powers of the same distinct
admitted prime p_i; M_i=max(D_i,E_i). Every original address is retained.
Prime factors with no physical incidence remain in the separate original
unserved product. A site with a single nonempty layer has r=0; its empty star determinant
does not remove its arithmetic scalar.

Write T=T_1 and R=T_{-1} for the existing integer Hasse matrices. On the
original interval, RT=TR=I and det T=det R=1. Both squared operator norms
in the original counting metric are at most U^4. These assertions are
the source theorems `physical_mul`, `physical_inverse`, `physical_det`,
and `physical_energy`, not new hypotheses.

## 2. Exact paired evaluation and paid measurement

For any two original physical column matrices X,Y define

    X^+ = T X,      Y^- = R^T Y.

Their counting-metric pairing is exactly

    (Y^-)^T X^+ = Y^T R T X = Y^T X.                 (1)

In particular the mixed pairing (R^T X_D)^T(T X_D) is the original Gram
X_D^T X_D. All of its original determinant factors remain present. The
integral CRT left inverse H_D of X_D becomes H_D R for T X_D, preserving
the original rank and saturation with no new finite index. The common
operator R works for every profile; H_D is still profile dependent.
An identical left inverse for X_D and X_E is not asserted.

Equation (1) is a mixed pairing, not an equality between the two ordinary
Grams X_D^T X_D and (T X_D)^T(T X_D). The latter obeys

    U^(-4) X_D^T X_D <= (T X_D)^T(T X_D) <= U^4 X_D^T X_D.

Thus log covolume changes by at most 2r log U for one profile, and the
D/E difference by at most 4r log U. With the original total incidence
bound and normalization this costs at most 24 |P| log U/c, as in the
existing physical-transport note. These determinant/asymptotic deductions
are paper results, not an additional Lean receipt.

There is also a precise metric description. Set H=R^T R. Then

    (T Y)^T H (T X) = Y^T X,       H T Y = R^T Y.

The covariant and contragredient tests represent the same functional.
H is positive, integral and unimodular. Replacing the counting metric
by H still requires the displayed, independently paid metric comparison.
Furthermore a test in a sparse projected star need not lie in the full
unprojected star. Neither a mixed pairing nor this metric identity
automatically supplies the range/orthogonality qualification of an
upstream test-form theorem.

## 3. An explicit common coefficient table without cropping

For a pivot j define the already available sparse dual and its
count-cleared version by

    W_D^j(a,k) = (1_{i=k+1}-1_{j=k+1})/(n_i D_i),
    Z_D^j(a,k) = (1_{i=k+1}-1_{j=k+1})/D_i,
    i=layer(a).

Both vanish on the pivot layer; no address is deleted. The sparse table
is X_D^T W_D^j=I. Directly summing over all repeated physical slots gives

    X_D^T Z_D^j = C_j(n),
    C_j(n)_{ell,k} = n_{ell+1} 1_{ell=k}
                     +(n_0-n_{ell+1}) 1_{j=k+1}.       (2)

The depth D cancels inside each summand. Consequently the SAME table
C_j(n) is obtained for D,E,M. This is an evaluated table on the original
physical rows, not a prescribed height or determinant.

For a transparent determinant calculation, let A_j be the integer
star-incidence matrix with row j omitted, in the order of the remaining
layers. It is square unimodular. Its inverse transpose has entries
1_{i=k+1}-1_{j=k+1}. Therefore

    C_j(n) = A_j^T diag_{i != j}(n_i) A_j^(-T),
    det C_j(n) = product_{i != j} n_i > 0,
    W_D^j C_j(n) = Z_D^j.                              (3)

This constructs full-rank common recovery from the original sparse
tests. After Hasse transport, on exactly the same rows,

    (T X_D)^T (R^T Z_D^j) = C_j(n),
    (R^T W_D^j) C_j(n) = R^T Z_D^j.                    (4)

At a prime p which owns layer j, all nonpivot D_i,E_i,M_i are p-units.
Every entry of Z_D^j,Z_E^j,Z_M^j, and of their R^T transports, is therefore
p-integral. This remains true when p divides one or several n_i. At a
prime outside the depth labels, any pivot works. Cropping a slot to make
n_i a unit is unnecessary and could destroy the interval needed for T.

Only the p-part of det C_{j(p)}(n) is charged at p. Hence, even with
place-dependent pivots,

    delta_count = sum_p v_p(det C_{j(p)}(n)) log p
                <= sum_i log n_i <= d log U.          (5)

The one-determinant mechanism uses two conjugate recombinations and
therefore charges 2 delta_count in its squared-Gram convention (conversion
to log covolume can halve this bill). Multiplying the entire integer
determinant once at every place would be the wrong cost. Aggregating (5)
over the unchanged incidences gives the safe allowance 12 |P| log U/c
under the original normalization. Here the required layer-incidence
equality is sum_s d_s=|tops||P|, supplied by `primeAt_sum` with f=1 in
`NativeTranslatedSlotFrame`; summing the original k active rows supplies
the additional factor k. A bound on sum_s r_s alone would not justify
this count-denominator allowance.

These tests also have a direct real bound. Since D_i>=1 and every
numerator is 0,1 or -1, each column of Z_D^j has energy at most |Omega|<=U.
Thus its Frobenius norm squared is at most rU, and that of R^T Z_D^j is
at most rU^5. The transpose uses the same entry/cardinality estimate
as `energy_bound`. No new small-norm assumption has been introduced.

## 4. The fixed signed determinant still has to be read

Set r_i=D_i/E_i and R_block=product_i r_i. The cross-profile table is

    B_j(r) = X_D^T W_E^j = (T X_D)^T(R^T W_E^j),
    B_j(r)_{ell,k} = r_{ell+1} 1_{ell=k}
                     +(r_0-r_{ell+1}) 1_{j=k+1}.

The same calculation as (3) gives

    B_j(r) = A_j^T diag_{i != j}(r_i) A_j^(-T),
    det B_j(r) = R_block/r_j,
    B_j(r) B_j(r^(-1)) = I.                            (6)

Every pivot must restore r_j to read R_block. Changing from a fixed
pivot j_0 to the local pivot j has relative determinant r_{j_0}/r_j
between the two depth profiles. At p=p_j != p_{j_0}, its valuation is
-(beta_j-alpha_j). This is separate from the count price (5).

More explicitly, for a fixed pivot j_0 the elementary-divisor valuations
of B_{j_0} at p_i are (beta_i-alpha_i,0,...,0) for i!=j_0. The minimum
full-rank domain restriction making this fixed table integral has index

    p_i^((alpha_i-beta_i)_+).                          (7)

This follows from the unimodular diagonalization (6), so it allows
arbitrary integral changes of basis. It is not a coordinate-only bound.
The pivot's omitted factor and all unserved factors remain additional
literal factors of the full certificate.

## 5. Apply the determinant argument with its actual bill

For a rational fixed table B=B_{j_0}, choose the full-rank local correction
M_p from (7). The recombined paired Gram is

    M_p^T B^T B M_p,
    det(M_p^T B^T B M_p) = det(M_p)^2 det(B)^2.

It is p-integral. The two determinant factors are both present. The
product formula then gives the actual lower comparison

    log |det B| >= -sum_{i != j_0}(alpha_i-beta_i)_+ log p_i.   (8)

For the explicit table this says that its signed sum is at least minus
its negative part; the positive part is nonnegative. It is valid, but
does not bound the negative part at the required square-root scale.
Equation (7) is the exact bill for the uncleared fixed table. Count
recovery replaces its diagonal entries r_i by n_i r_i and can absorb
individual poles: the remaining exponent at p_i is
(-(beta_i-alpha_i)-v_{p_i}(n_i))_+. Those absorbed poles are paid by the
determinant of the count correction itself. This supplies no bound for
the remaining complete signed depth comparison. Hasse measurement has
its separately controlled price. Restoring the pivot restores its signed
reading as well. This is the direct determinant application to this
construction, not an application of the full upstream theorem to an
unidentified lift.

The stronger upstream application requires fixed actual maps u_theta,
integral pairings of BOTH conjugate lattices, and local recombinations
of the SAME completed source basis, with an independently priced common
scalar. Equations (1)-(5) provide real coordinate and recovery data, but
do not identify them with the nominal factorial kernel or with the
upstream composite volume. Choosing local pivots cannot replace that
identification.

## 6. The next coefficient attachment is a concrete obligation

The physical coefficient label is e(k)=(v_q(k))_q. Its degree satisfies
2^|e(k)|<=k<=U. At any prime p>log_2 U, all coordinate factorials e(k)_q!
are p-units. In contrast, `NativeWheelFitProjector` measures nominal
paired entries r_i A_i^2/multiFactorial(alpha_i), with alpha_i near the
nominal weights; their factorials can have large p-valuations.
`common_jet` accepts alpha as an independent input. It does not prove
alpha=e(k) or an isometry between these two coefficient systems.

Under U<=(x+1)exp(x^epsilon), epsilon<1/2, the physical factorials are
eventually units at every p>=sqrt(x). Thus identifying the nominal
paired evaluation with the physical one must explicitly carry its
nonunit factorial weight in the comparison form, scalar, or index.
An integral unimodular Hasse change alone cannot remove it.

Similarly, the upstream unit partner coefficients have degree
p^(2n+1), starting at p, in `ThetaProducts.coeff_sum_frob_ne_zero_iff`.
Those monomials are outside this physical exponent list when
p>log_2 U. The restricted Hasse translation law is valid, but the finite
physical support is not an algebra closed under arbitrary multiplication.
The upstream coefficient-maxima argument uses such an actual addition
algebra. A different coefficient realization may supply it; the
existing U^4 transport theorem is not its norm proof.

These calculations do not rule out a primitive native proof. They
specify the missing matching statement: an actual character/branching
coefficient family, tied to the calibrated arithmetic data, whose
paired evaluation equals the original measured lift and whose common
recovery pays all factorial and pivot transitions without losing rank
or omitting any population factor.

## 7. Verification and precise scope

Run [the exact regression](../scripts/research/check_native_physical_paired_evaluation.py):

    python3 scripts/research/check_native_physical_paired_evaluation.py

It uses standard-library integer and Fraction arithmetic on 32 genuine
interval Hasse models. Independent maximal-minor/Bezout recovery,
principal-minor Gram inequalities, local determinantal valuations,
small exhaustive congruence kernels, and count-recovery identities test
the construction. The varied depths are finite structural models, not
claims that arbitrary profiles are the calibrated factorial profile.

The suite explicitly retains failures of four tempting shortcuts:
ambient determinant one does not fix a retained Gram ratio; T^T cannot
replace R^T; one identical decoder for both profiles need not exist;
and a pivot factor cannot be dropped. Rank-zero scalar restoration and
local versus repeated-global count costs have separate checks.

No new Lean proof or exact-head Lean compilation is claimed here. The
complete original arithmetic/window supplier and the forward-height
comparison remain open at the specific coefficient attachment above.
