# Common physical range and the actual arithmetic attachment

Status: the finite linear-algebra results below are proved here from the
existing native constructions and checked by exact rational diagnostics.
They are not newly compiled Lean declarations. The actual arithmetic
attachment and the full native forward-height supplier remain OPEN.

This corrects an overly broad reading of the bare-star projection
calculation in [the coefficient attachment note](NATIVE_PHYSICAL_COEFFICIENT_ATTACHMENT_20261129.md).
The existing anchored frames have a common range. Their relative
determinant needs no isometry of the ambient coefficient space, and their
physical projected determinants have a small independent denominator.
The source proof supplies its stronger arithmetic compatibility by
actual period identities and integral operators; it does not assume it.

## 1. Keep the existing physical rows and the existing anchor

In one original block let Omega be the complete address set, partitioned
into d=r+1 nonempty layers Omega_i of size n_i. Let E repeat layer
coordinates: E(a,i)=1 when a belongs to Omega_i, and zero otherwise.
Let T be the original integral physical Hasse translation and R its
integral inverse. Put

    J = T E,   H = J^T J,   Delta = det H.

The existing [physical transport](NativePhysicalJetTransport.lean) proves
RT=TR=I and ||T v||^2, ||R v||^2 <= U^4 ||v||^2 on these addresses,
where all original integer addresses are at most U. Thus J has rank d.
Choosing one existing address per layer gives an integral left inverse
of E; composition with R gives an integral left inverse of J. In
particular J Z^d is primitive. No new address is inserted.

For the actual positive depth profile D, let

    A_D = [1, diag(D) star],
    a_D = sum_i product_(j != i) D_j.

Here the first column of A_D is the all-ones anchor, and the remaining
columns are exactly the existing stars. The theorem `amplitude_det` in
[NativeTrueZeroSchurFit.lean](NativeTrueZeroSchurFit.lean) gives
det A_D=a_D>0. The anchored physical lift is

    U_D = J A_D.

Consequently, for every positive depth profile on these same layers,

    range U_D = range J,
    P_D = P = J H^(-1) J^T,
    det(U_D^T U_D) = Delta a_D^2.                   (1)

The range and its orthogonal projector are independent of the depths.
Moreover [J Z^d : U_D Z^d]=a_D. The common projector does not change
this exact amplitude index.

The anchor is the existing rank-(r+1) construction, not an additional
free retained direction. `anchor_relative_price` and `lifted_relative`
in [NativeSignSchurHandoff.lean](NativeSignSchurHandoff.lean) give

    |log(a_D/a_E) - (log vol(X_D)-log vol(X_E))|
      <= (1/2) log((sum_i n_i)/min_i n_i).          (2)

This correction is summed over the original sites and translates by
`originalGx_price`. Its actual rank and complement count must be retained
when applying a determinant theorem. Rank-zero blocks do not authorize
discarding the separate scalar factors of the complete certificate.

## 2. Relative determinants require nondegeneracy, not isometry

Let K be any fixed complex coefficient kernel on Omega for which
det(J^* K J) is nonzero. No positivity or isometry assumption is needed
for the following algebraic identity:

    det(U_D^* K U_D) / det(U_E^* K U_E)
      = |det A_D/det A_E|^2
      = det(U_D^* U_D) / det(U_E^* U_E).            (3)

Proof: each numerator is
conjugate(det A_D) det(J^* K J) det A_D. Cancel the common nonzero
middle factor. The same argument applies to any common injective
arithmetic map on range J, with its actual target metric pulled back
to K. Thus even a nonconstant common Weyl metric cancels exactly on
these full anchored ranges. The separate bare-star metric estimate
is not a mandatory additional loss for this route.

The full four-sector observation with a fixed unsigned profile M is
unitarily equivalent to the direct sum U_M plus U_D. Its range is
range J plus range J, its common projector is P plus P, and the
unsigned determinant cancels between D and E. If half-sums are used
as integral test vectors, their actual factors of 2 must still be
included in their integral normalization.

## 3. One discriminant clears every projected determinant

The paid Hasse norm bound implies the positive-matrix inequality

    0 < H <= U^4 diag(n_i).

Hence

    1 <= Delta <= U^(4d) product_i n_i <= U^(5d).  (4)

The lower bound follows because H is positive definite and integral.
The sharper product bound product n_i <= (|Omega|/d)^d can also be
used. All these bounds are independent of the depths.

For arbitrary integral m-by-k test matrices Y,Z, where m=|Omega|,
the following is stronger than clearing every entry of P separately:

    Delta det(Z^T P Y) is an integer.              (5)

Proof: the integral block matrix

    B = [[H, J^T Y], [Z^T J, 0]]

has determinant

    det B = (-1)^k Delta det(Z^T J H^(-1) J^T Y).

This proves (5) for every k, including k>d, when the projected
determinant vanishes. For k=d it is also the direct identity

    det(Z^T P Y) = det(Z^T J) det(J^T Y)/Delta.

Thus, with the usual p-adic norm,

    |det(Z^T P Y)|_p <= p^(v_p(Delta)),
    sum_p v_p(Delta) log p = log Delta <= 5d log U. (6)

The determinant pays Delta once, not Delta^k. The four-sector common
range gives Delta^2 and the bound 10d log U. Conjugate-integral
algebraic test matrices satisfy the same block determinant argument at
each specified place.

If the actual coefficient pairing has an additional nonzero rational
scalar q, the local bound is

    |det(q Z^T P Y)|_p <= p^(v_p(Delta)-k v_p(q)).   (7)

The k copies of q must be retained. A common q cancels in equal-rank
relative determinants. Signed height normalizations may also cancel a
common scalar by the product formula; positive-part bounds are only
safe upper allowances, not a requirement of `HeightLe`.

Statement (5) matches a determinant-level denominator consumer. The
literal `one_determinant` instead assumes pairwise integrality of its
two lattices. It is not justified to infer that premise from (5).
Its proof does, however, admit the same elementary determinant-level
variant: if the determinant of the recombined pairing is bounded by
exp(b_p) instead of 1, its local conclusion gains b_p once. Indeed,

    det(M_1^* G M_2) = conjugate(det M_1) det G det M_2.

For a specified place j, the original lower bounds for both
recombination determinants then give

    |j(det G)|_p <= exp(b_p+2e_p)
                   |j(conjugate(gamma)*gamma)|_p^(-k).

This retains the two conjugate places. They need not give the same
norm of gamma; replacing their product by |j(gamma)|_p^2 requires
an additional conjugation-invariance assumption.
Summing b_p=v_p(Delta)log p adds log Delta once, leaving the original
retained index 2 delta and complementary exponent k unchanged.
Actual integral-form lattices are an alternative way to supply the
literal pairwise-integral premise.

## 4. Hasse adds no index to monotone degree clearing

Let e_a be the genuine prime-exponent profile of address a. The entry
formula in [NativePrimeExponentJet.lean](../RHLean/Geometry/NativePrimeExponentJet.lean)
gives T_s(a,b)=0 unless e_a<=e_b. Suppose g_a<=g_b whenever e_a<=e_b,
and define

    L_g(N) = {v in Z^Omega : N^(g_a) divides v_a for every a}.

Then

    T_s L_g(N) = L_g(N).                           (8)

Proof: every nonzero term T_s(a,b)v_b is divisible by N^(g_a),
because N^(g_a) divides N^(g_b). Summation proves inclusion.
Apply the same inclusion to T_(-s), the existing exact inverse, to
prove equality. For N nonzero this says
diag(N^(-g)) T_s diag(N^g) is integral and unimodular.

The actual `pairedClearingDegree` in
[NativeLevelBranching.lean](NativeLevelBranching.lean) is
g(e)=((2q+1)e(t)-q)_+, which is monotone. Consequently the exact
retained preimage in [NativeRetainedDegreePreimage.lean](NativeRetainedDegreePreimage.lean)
is unchanged after T. If N is coprime to every D_i, let E_j be the
greatest g on leaf j, m its greatest value on the root, and p a leaf
minimizing E_p. The same existing integer matrix B gives

    T X_D u in L_g(N) iff X_D u in L_g(N)
      iff u in B Z^r,
    det B = N^(sum_j E_j + (m-E_p)_+).              (9)

The same B works for both depth profiles when the coprimality condition
holds for both. Its exponent is at most r max g, hence at most
r(2q+1)floor(log_2 U) for the genuine physical exponents. Apply this
block by block on the complete original population. Equation (9)
uses a minimizing leaf and therefore assumes r>0. At r=0 the retained
preimage is the zero module, with index one; separate certificate
scalars are still retained.

Equation (8) is about the Hasse map. It does not claim that P preserves
the weighted clearing lattice. For example, on addresses 1,2,3 with
layers {2,3},{1}, the actual T gives

    J = [[2,1],[1,0],[1,0]],  H = [[6,2],[2,1]],
    P = [[1,0,0],[0,1/2,1/2],[0,1/2,1/2]],  Delta=2.

For g=(0,2,0), y=(0,0,1) lies in L_g(7), whereas Delta P y=(0,1,1)
does not. This distinguishes ordinary projected-pairing integrality
from a prescribed weighted output condition. No weighted output
condition is needed when the consumer only uses (5) on already
integral tests.

## 5. The actual complementary exponent can be preserved

Suppose the depths D_i are pairwise coprime, as for the original
distinct prime powers. At a prime ell choose j for which

    N_j = product_(i != j) D_i

is an ell-unit. Such a j always exists. Replacing only the all-ones
anchor by the layer indicator e_j gives a square amplitude of
determinant N_j; all r original star columns remain unchanged.

Let M_ret be the actual retained local recombination matrix and let
gamma be the actual complementary integrality scalar. In coordinates
(anchor, stars), form the full recombination m with first column
gamma A_D^(-1)e_j and remaining columns (0;M_ret). Then

    U_D m = [gamma J e_j, T X_D M_ret],
    det m = gamma (N_j/a_D) det M_ret,
    |det m|_ell >= |gamma|_ell |det M_ret|_ell.     (10)

The last inequality uses v_ell(N_j)=0 and v_ell(a_D)>=0. The
complementary squared norm satisfies ||J e_j||^2<=U^4 n_j. Thus this
completion uses exactly one complementary direction per anchored
block and the already measured norm. It does not replace k=d-n by d.
For the fixed baseline completed basis, the all-ones anchor instead
satisfies ||J 1||^2<=U^4 sum_i n_i<=U^5. This is the bound to use for
the baseline archimedean allowance; it does not depend on the local j.

The full m may have local denominators; `one_determinant` permits
this provided its recombined vectors belong to the actual integral
lattices and its determinant has the stated lower bound. It is not
an integral `IndexLe` witness on all anchored rows. M_ret remains the
original retained witness. In particular, a_D should not be described
as an unavoidable positive index loss: the local anchor change in
(10) is favorable. What must be instantiated is the actual membership
of gamma J e_j and the retained images in the qualified arithmetic
lattices.

## 6. An explicit common table and its surviving amplitude

There is already a canonical common adjoint table on the physical
range:

    g_D = J H^(-1) A_D^(-T),
    U_D^T g_D = I,   P g_D = g_D,
    det(g_D^T g_D) = 1/(Delta a_D^2).              (11)

Its archimedean norm is independently small. In fact ||A_D^(-1)||<=1
for D_i>=1. To prove this, set t_i=1/D_i, S=sum_i t_i and
a=sum_i t_i u_i/S. The solution of A_D(a,x)=u has
x_i=t_i(u_i-a) for i>0. Put V=sum_i t_i u_i^2. Weighted variance gives
sum_i t_i(u_i-a)^2=V-Sa^2 and a^2<=V/S.
If S>=1, t_i^2<=t_i gives
a^2+sum_(i>0)x_i^2<=V+(1-S)a^2<=||u||^2.
If S<=1, t_i^2<=S t_i instead gives
a^2+sum_(i>0)x_i^2<=SV+(1-S^2)a^2<=V/S<=||u||^2.
This proves the claim. The lower singular-value bound for T E then
gives

    ||g_D|| <= U^2/sqrt(min_i n_i).               (12)

The particular table (11) is cleared by Delta a_D. Alternatively,
using J H^(-1) adj(A_D^T) gives U_D^T g_D=a_D I and is cleared by
Delta. These are explicit normalizations of the same amplitude.
Neither observation proves that every valid common-table construction
must pay a_D as a separate loss: common scalars, local completions and
the original signed height normalization must be handled jointly.

More generally, if actual arithmetic comparison maps satisfy

    U_D^* gl_D = gamma_D A

with one onto A, their projected component is forced to be

    P gl_D = gamma_D J H^(-1) A_D^(-*) A.          (13)

For the compressed Gram operator with common positive scalar h_0,

    det S_D = h_0^d |gamma_D|^(2d) det(AA^*)
                / (Delta a_D^2).                 (14)

The common A, h_0 and Delta cancel. This is precisely the useful
common-table route; no whole-table isometry is required. The remaining
task is to construct the actual maps/scalars in (13) and establish
their original norm, integral and tested properties on these rows.

## 7. How the pinned source supplies its arithmetic compatibility

At source pin 72fead102f663d5c7a407964a13dc0cf9d977207:

| Producing result | Actual construction supplied |
| --- | --- |
| `cosetKernelSum_eq_fNatural` and `inner_adjoint_comparisonForm` | Actual theta periods identify the lift-adjoint evaluation with one common map A and one twist scalar. |
| `eq_zero_of_integral_fNatural_tableTheta` | Complete actual periods separate good forms; A is onto. |
| `tableTheta_adjoint_eq_zero` / `exists_comparison_forms` | The relevant images gl_theta(A^*y) satisfy the actual tested condition. |
| `exists_isPencil` / `exists_anticyclotomic_twist` | New split primes and slopes tie cocycle inertia to Frobenius and shorten the actual Selmer modules, simultaneously for the required family. |
| `ribet_columns` / `exists_diagOp_mem_ellIntegralForms` | Those arithmetic length bounds produce integral operators with controlled nonzero eigenvalues on the selected lifts. |
| `norm_gram_det_le_of_operators` / `denominatorLe_rowBudget` | The operators bound determinants of the actual projected pairings. |
| `norm_det_compressedGramOp_padic_le` | A local Auerbach basis makes the hook-normalized adjoint tables integral in the required local gauge; their images under gl_theta are tested. |
| `crude_rows` | A globally bounded spanning family has scalar-normalized integral twisted lifts; the forward argument selects only the original d-n missing directions. |

The tested condition is orthogonality to the intersection of the
actual finite-idempotent image, Hecke-polynomial kernel and unwanted
lift complement. It removes the contribution that Hecke eigenvalues
alone do not separate. It is not generic orthogonality to a nominal
monomial.

The most direct source mechanism to reuse is the local integral tested
coordinate construction inside `norm_det_compressedGramOp_padic_le`.
One need not construct a globally short inverse of A. A local change
of coordinates with the actual integral lattice and determinant bill
is sufficient. Formulae (5), (9) and (10) supply concrete native inputs
for such a comparison, once their arithmetic images are identified.

An adaptive qualitative attachment is also explicit. Write d_arith
for the dimension of the actual target of A. Select exactly d_arith
complete table-basis columns S_0 so that A S_0 is invertible and put
Pi=A^*(AA^*)^(-1)A, S=Pi S_0. Then A S=A S_0, range S=range A^*, and
projection does not increase the ordinary complex table norm. This
does not automatically give contraction at every field-conjugate
norm, or identify d_arith with the physical retained dimension.
For the composed maps
gl_theta S, the tested condition follows since S S^* preserves
range A^*. The finite integral price of this arithmetic Pi is not
automatically the price Delta of the different physical P.

There is also a source-type distinction: the rank-one prescribed-jet
monomial construction used for the binary tags has `LValueData` as
input. The full comparison tables use the Weyl weight
`(untwistedAuxPair j).colsMinus`, indexed by `MemberIndex j` and the
small classes. A map into that exact table module must be supplied;
full separation of all tables does not assert rank on a selected
low-tag-degree dictionary.

The native coefficient attachment already proves a full-family
pairing identity on its external address direct sum. Its full
harmonic spanning and full-level theta constructions are substantive.
The evaluated family still accepts its germ/jet array, and the
full-level theta construction does not output the actual common
period-map attachment. Likewise, native finite Fourier formulas
count a supplied relation kernel; they do not construct the tied
arithmetic conditions that shorten it. These are specific missing
compositions, not evidence that a primitive translation is impossible.

## 8. Verification and source links

The exact diagnostic
[check_native_common_range_projection.py](../scripts/research/check_native_common_range_projection.py)
passes on 26 complete physical profiles, including one layer and
nonzero lower endpoints. It checks 102 projected determinant identities,
312 weighted Hasse lattice automorphisms, 300 retained preimage-frame
divisibility/determinant checks, 175 local one-complement recombinations,
the canonical common table and its amplitude, and the explicit
weighted-output counterexample. The reverse implication in the exact
preimage characterization comes from the cited `physical_preimage`
theorem and (8), not from exhaustive enumeration. All arithmetic is over
integers and rational numbers. These finite checks supplement the
uniform proofs above; they are not a proof of the arithmetic attachment.

The existing hosted verification receipt for
`NativePhysicalCoefficientAttachment.lean` is unchanged. No Lean code
was changed or run locally for this follow-up.

Primary source proofs:

- [Comparison forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean) and [period separation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/Separation.lean).
- [Tested condition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean) and [actual denominator estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/DenominatorBound.lean).
- [Constructed twists](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/TwistTheorem.lean) and [fit-family construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean).
- [Ribet elements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/RibetElement.lean), [integral operators](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Patching/OnePrimeTie.lean), and [operator determinant criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/DeterminantBound.lean).
- [Local tested coordinates and compressed Gram](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean), [crude complementary rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean), and [one-determinant consumer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean).
