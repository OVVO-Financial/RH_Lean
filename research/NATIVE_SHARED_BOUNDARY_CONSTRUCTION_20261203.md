# A common integral decoder on the original NNS address space

## Claim and status

This note proves the finite construction implemented in
`NativeSharedBoundaryQuotient.lean`. One integer map on the original
shared positive prefix recovers the layer coordinates for **every**
admissible original width and every original depth profile. It has an
integer right inverse, a bound in the actual counting metric, and an
exact signed determinant reading with the existing angular price.

This is a construction theorem, not the full native signed arithmetic
completion. In particular, it does not prove that the arithmetic
comparison fits the prescribed native norm and finite-place allowances.
The separate already supplied complete source bounds remain established.
They are not being presented as new consequences of this finite map.

The implementation passed the hosted native compiler, full
type-and-proof dependency audit, and fresh kernel replay at commit
`1e5ac8b11a804ba13e17f8a3cf22bbda490f6790`. The exact scope and
receipts are recorded below. No local Lean execution was performed.

## 1. The original coordinates

Fix the original heights h_0,...,h_r and put U=⌊h_0⌋₊. Floors and
ceilings here are the natural-number floor and ceiling used in Lean,
clamped at zero. For an
admissible width v, the nonempty bands are

\[
 B_i(v)=(\lfloor h_{i+1}\rfloor_+,\lfloor h_i\rfloor_+]\cap\mathbb N
 \quad(i<r),\qquad
 B_r(v)=(\lceil v\rceil_+,\lfloor h_r\rfloor_+]\cap\mathbb N.
\]

They partition the original interval. Their upper endpoints
b_i=⌊h_i⌋₊ do not depend on v, and b_i belongs to B_i(v).
Thus the endpoint read below uses existing rows; it adds no address.

Let E_v repeat a layer coordinate at every original address in that
layer. Let I_v insert the actual interval into {1,...,U}, with zero
outside it. For a positive integer depth profile D, retain the original
signed star

\[
 S_D e_j=D_j e_j-D_0e_0\quad(1\le j\le r).
\]

The original Hasse-translated star, inserted at its original addresses,
is

\[
 X_{v,D}=I_vT_v(1)E_vS_D.                              \tag{1}
\]

Here T_v is the already established actual prime-exponent Hasse matrix
on the interval. This is not an assertion that the full-prefix Hasse
translate of a zero-extended vector has zero coordinates outside the
interval. Equation (1) explicitly uses the original interval transport
and then its original zero insertion.

## 2. One decoder works at all widths

Let T_U be the Hasse matrix on the whole positive prefix. Its inverse
is T_U(-1), over the integers. Define one matrix

\[
 \boxed{L_{i,k}=T_U(-1)_{b_i,k}.}                       \tag{2}
\]

This definition depends on h, not on v or D. A reference admissible
width is used in Lean only to certify membership of b_i in the prefix;
`decoder_independent` proves that this choice does not change L.

Let P_v read the existing upper endpoint of each interval band. The
entries of the restricted Hasse matrix are the corresponding entries
of the full-prefix matrix, so

\[
 LI_v=P_vT_v(-1).                                     \tag{3}
\]

The original interval is convex for divisibility. Consequently its
restricted matrices satisfy the exact inverse identity
T_v(-1)T_v(1)=I. This is `PhysicalJet.physical_inverse`, proved on the
actual interval; it introduces no missing divisor rows. From (1)--(3),

\[
 LX_{v,D}
 =P_vT_v(-1)T_v(1)E_vS_D
 =P_vE_vS_D=S_D.                                      \tag{4}
\]

The last equality uses b_i in B_i(v). Equation (4) holds for every
original admissible width with the **same** L.

## 3. Integral splitting and the depth determinant

Define the difference map

\[
 R(a)_j=a_j-a_0,
 \qquad Q=RL.
\]

Then

\[
 \boxed{QX_{v,D}=K_D},\qquad
 K_D=\operatorname{diag}(D_1,\ldots,D_r)+D_0\mathbf1\mathbf1^T.
                                                               \tag{5}
\]

Choose one admissible original width v_0 and use its actual layer frame

\[
 J_0=I_{v_0}T_{v_0}(1)E_{v_0}.
\]

Equation (3) gives LJ_0=I. The integral map E_leaf(z)=(0,z) is a right
inverse of R, so

\[
 Q(J_0E_{\rm leaf})=I.                                \tag{6}
\]

Thus L and Q are integrally split onto their stated targets. This
claim concerns the common maps, not the determinant of their
restriction to a particular depth star. That determinant is retained:

\[
 \boxed{\det K_D=Q_D:=\sum_{i=0}^r\prod_{j\ne i}D_j>0.} \tag{7}
\]

One proof of (7) appends the existing constant layer direction to S_D,
then subtracts its zeroth row from the other rows. The resulting lower
block is K_D. Expanding the original determinant in its first column
gives the displayed sum. Equivalently, the matrix determinant lemma
gives the same polynomial. The Lean proof uses the existing proved
Schur determinant identities, including the case r=0.

Repeated widths all have the same image K_D. Equation (6) therefore
does not create independent source rank from repeated columns on the
same shared address space.

## 4. The actual metric price

The Hasse column-mass bound gives |T_U(-1)_{a,k}|<=U. It follows from
the binomial column sum 2^{Omega(k)} and 2^{Omega(k)}<=k<=U. Hence

\[
 |L_{i,k}|\le U,\qquad |Q_{j,k}|\le2U.
\]

For any real prefix vector z, Cauchy--Schwarz, summed over the actual
rows, gives

\[
 \boxed{\|Lz\|_2^2\le(r+1)U^3\|z\|_2^2,\qquad
        \|Qz\|_2^2\le4rU^3\|z\|_2^2.}                \tag{8}
\]

These are counting-metric bounds on the original prefix. They contain
no factor counting the number of widths. The implementation obtains
the entry cap from the public `physical_entry_cap` theorem applied to
the single interval (0,U], then proves the rectangular energy bound.

For completeness, the right section also has a direct paper bound.
Zero insertion is an isometry, each layer has at most U addresses,
and the established physical Hasse energy bound is U^4. Therefore

\[
 \|J_0a\|_2^2\le U^5\|a\|_2^2,
 \qquad
 \|J_0E_{\rm leaf}z\|_2^2\le U^5\|z\|_2^2.          \tag{9}
\]

Equation (9) is a deduction from the existing norm theorem, not a new
root in the submitted Lean audit. Common fixed positive metric scalars
multiply both sides of these energy inequalities. No changing scalar
or unrelated metric has been silently canceled.

## 5. Actual source images and their signed NNS reading

Let Y be any actual r-column source frame and form the single forward
map F=YQ. Equation (5) gives

\[
 FX_{v,D}=YK_D,
 \qquad FX_{v,E}=YK_E.                                \tag{10}
\]

This is `source_realization`. Its algebraic statement holds over any
commutative ring; it does not assume that Y has any arithmetic or
shortness property. Those properties must come from an actual source
producer when the formula is applied to that producer.

For real Y of full column rank, the original four-part NNS
reassembly `WheelNNS.coDiv` is the Gram matrix. Thus

\[
 \det\operatorname{coDiv}(YK_D)
 =\det\operatorname{coDiv}(Y)\,Q_D^2.
\]

The same base determinant cancels exactly between the two profiles:

\[
 \frac12\log\det\operatorname{coDiv}(FX_{v,D})
 -\frac12\log\det\operatorname{coDiv}(FX_{v,E})
 =\log Q_D-\log Q_E.                                 \tag{11}
\]

Let l_i=|B_i(v)| and choose 0<m<=l_i for all i. The existing
anchored-to-bare-star comparison gives

\[
 \left|\log Q_D-\log Q_E
 -\bigl(\operatorname{logVolume}(B(v),D)
       -\operatorname{logVolume}(B(v),E)\bigr)\right|
 \le\frac12\left(\log\sum_i l_i-\log m\right).       \tag{12}
\]

The new `shared_relative_price` combines (10) with that established
comparison. Both physical profiles keep their complete original rows
and original depths. The Gram is computed from the realized columns;
no norm is assigned to force (11).

On the original block product, (12) is summed with the original
multiplicities and normalization by the existing
`SignSchurHandoff.originalGx_price`. This does not replace a Gram of
overlapping columns by a block determinant product: these are distinct
measurements, and the original `Gx` definition specifies the latter.
Restored pivots, unserved primes and external rank-zero scalar factors
remain in the complete certificate ledger.

## 6. The source index transport and the remaining comparison

The separately submitted source theorem
`SourceShortFormIntegralSpan.short_forms_integral_span` extends the
actual source producer's `IndexLe` bound to finite integer combinations
at its unchanged source allowance. In particular, if Y consists of
the required actual source images, YK_D and YK_E qualify by the integral
matrix formula (5), with
no inverse K_D and no new denominator cost. The generic theorem also
covers rectangular integer recombinations.

This is a finite-place statement. It does not identify source rank,
source norm, source twist or the source allowance with the corresponding
native objects. The companion anchored-family note constructs a real
same-family comparison and explains this distinction quantitatively.

One route to the native fitted comparison asks for an arithmetic
transfer. For the actual source frame
B_theta, its Gram M_theta, and the original comparison output X_0,
write B_theta^* X_0=Gamma_theta. Matching the projection of X_0 W with
the short-frame output B_theta F requires

\[
 \Gamma_\theta W=M_\theta F,
 \qquad F=M_\theta^{-1}\Gamma_\theta W.               \tag{13}
\]

Equations (2)--(12) provide the physical decoder and its metric price.
They do not prove that the coefficients in (13) belong to the actual
short module with the required native allowance, or identify a source
twist with a native change of depth profile. Integer-span stability
applies after membership is established. Section 8 of the companion
[anchored-family note](NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md)
also supplies the larger local image module and its uniform source
allowance; membership in that module suffices for that route.

Equation (13) is not necessary for every possible construction.
Section 9 of the companion note gives a second, positive-Gram
realization which retains the actual comparison output and source
scalar. It avoids (13) by using paired target families. Its determinant
is exactly the complete physical determinant times the actual source
comparison factor. Its remaining quantitative hypothesis is the joint
finite-place price of the four actual source/comparison integralizers,
including any pairing denominator. That price has not been proved to
fit the original native allowance. The explicit construction does not
permit replacing actual integralizer determinants by free unit factors.

Likewise, two separate source lower-volume inequalities cannot be
subtracted to obtain a small native signed difference. In the anchored
realization W_D=B_J+2c_D and W_E=B_J+2c_E. Crossing its lower bound for
D with its upper bound for E and substituting R=c_D-c_E returns the
original absolute inequality for c_D; it proves no additional relative
estimate. This is an exact boundary of that attempted argument, not a
claim that another native construction is impossible.

## 7. Verification scope

- At native commit `1e5ac8b11a804ba13e17f8a3cf22bbda490f6790`,
  all three new files passed fresh compilation with warnings fatal,
  and the full type-and-proof dependency audit passed all 26 roots in
  [run 47026845809, job 143981749409](https://github.com/OVVO-Financial/RH_Lean/actions/runs/47026845809/job/143981749409).
  The independent `lake env leanchecker --fresh NativeStarQuotientAudit`
  replay also passed, and the full workflow completed successfully.
  The audit inspected full kernel types and proof bodies for all 26
  roots, allowing only the three standard axioms. Root closures ranged
  from 3,795 declarations for `difference_star` to 20,568 for
  `shared_relative_price`. The common decoder and weighted paired
  determinant roots had 12,358 and 10,950 declarations respectively.
  The [proof artifact](https://github.com/OVVO-Financial/RH_Lean/actions/runs/47026845809/artifacts/15682578902)
  has ZIP SHA256
  `3cbdf98cb03ccd86ec0fc49d9ea9fd9182d6a08a14295af44b9f88a2d246df2a`.
- The separate source integral-span extension at commit
  `2484fece357bbe165d4bd9015e6e742719996d3d` passed fresh compilation,
  its full dependency audit and `leanchecker --fresh` in
  [run 47012737464, job 143934466077](https://github.com/OVVO-Financial/RH_Lean/actions/runs/47012737464/job/143934466077).
  Each audited endpoint had 152,735 declarations in its dependency
  closure and only `propext`, `Classical.choice`, and `Quot.sound` as
  axioms. This checks the finite-place integer-span supplier on the
  pinned compact source toolchain; it is not a native-file receipt.
- The passed native audit retains all nine previous star-quotient
  roots and adds twelve common-decoder roots: choice independence,
  decoding, quotient, integral sections at every original width,
  surjectivity, star and full-layer realizations, both energy bounds
  and the original relative-volume price. The full-layer realization
  covers the original anchored coefficient matrices with exactly
  their supplied r+1 source columns.
- It also checks five roots of `NativePairedComparisonGram.lean`:
  the counting-metric specialization, the actual projected cross
  pairing, its Gram, the retained source scalar, and the exact
  amplitude-weighted determinant. The ambient Hermitian metric is
  an explicit parameter. Their full closures include all eleven
  helper and conclusion theorems in that file. This algebraic
  construction supplies no finite-place allowance.
- The audit inspects complete kernel types and proof bodies, requires
  the named actual physical dependencies, and forbids the external
  terminal or completed forward-height endpoints.
- The workflow freshly compiles all three new native files with warnings
  fatal and replays the resulting audit module with `leanchecker
  --fresh`. Dependency caching is only a build optimization; native
  targets are still verified by Lake before the new proof check.
- A separate exact integer check used U=36, endpoints (36,24,12),
  lower widths 0,1,5,11 and profiles (3,5,7), (9,25,49), (1,1,1).
  It checked the Hasse inverse, one common decoder, the integral layer
  section, equation (5) and determinant (7). This finite check passed;
  it is not being substituted for the universal proof or kernel replay.

The code and this proof establish a concrete common integral NNS
construction. Full native signed completion requires the additional
quantitative arithmetic comparison just distinguished above.

## 8. A constructed source candidate and its remaining quantitative price

Sections 11--13 of
`NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md` sharpen the
remaining question. The integer splitting above preserves the
full-minor content of every actual adjusted source table: if
LS=I, then the ideals of maximal minors of ZL and Z agree, and
ZL(O^n)=Z(O^d). Thus this native transport adds no saturation cost.

At the source's definite endpoint, the paper construction chooses
a fixed full good-form basis whose actual lifts B are integral at
every required place. Its B integralizers are the identity. If the
one-sector rank is a multiple of the full source rank, the existing
two-sector population can be reindexed into complete source copies.
One may achieve this when initially choosing the original free row
parameter. This does not change a previously fixed population or
turn overlapping shared-prefix widths into independent directions.

The source comparison operator then gives a sufficient joint local
allowance

\[
 e_p=\sup_{\text{required fits/embeddings}}
                 (d R\beta_p-A_{p,\jmath})_+,
\]

where d is the existing one-sector rank, R is the source auxiliary
rank, beta_p is its actual full-range denominator allowance, and A
is the complete original native prime credit. An explicit separated
bound is delta_joint<=delta_nat+d R B_0. It is not a proof that the
original native allowance is unchanged.

The fixed source basis also has a proved paper norm allowance b_B
per column, with all its class, polynomial and metric factors
retained. If delta_joint<=delta_nat+d lambda_fin, the extra height
allowance is dL, where

\[
 L=b_B+2R B_0+2\lambda_{\rm fin}+g_\gamma.
\]

In the original signed recovery, its normalized loss allowance is
exactly 3|P|L/c_nat. The row count cancels from this expression. The
separated source-only calculation gives
b_B+4R B_0+g_gamma>=0 by the product formula. It therefore cannot
provide a free negative contribution; the actual same-prime credits
and a sufficiently sharp measured norm estimate must do the work.

The companion note's section 14 also proves a cheaper alternative:
the comparison-operator witness bounds the native matrix ratio times
(lambda_1/lambda_theta)^c without b_B. The supplied source relative
volume theorem bounds that same factor, so it cannot cancel the factor
from this product by division of upper height bounds. Using the source
relative theorem in the correct direction with the M-only witness
recovers the native ratio, but keeps the actual b_B baseline. The
outside unserved and rank-zero factors retain their original separate
ledger throughout.

This endpoint construction and its cost calculations are paper
deductions from the pinned nonterminal source, not additional Lean
receipts. The kernel-checked native maps and determinant identities
do not prove that their explicit remaining price satisfies the full
original NNS signed bound. The supplied scalar NNS, Chebyshev and
signed-high estimates are not being relabeled as missing inputs.

## 9. Quantitative verdict for the constructed endpoint certificates

The companion note's sections 15--17 improve the actual source
normalization twice. First they use the literal Schur operator
bound rather than the coarse exp(x1) kernel wrapper. Then they use
the algebraic level generator piGBar and the singleton untwisted
datum. The latter reduces the normalization terms from
12 f R n log g to 2 f R n log g and from 4 ell log g to ell log g,
while retaining identity B integralizers, the actual source metric,
the vacuum and period factors, and the same full source copies.
These are paper constructions; the native Lean receipts in section 7
cover the three stated native files, not these source instantiations.

The resulting certificate still pays the actual generic short-input
allowance 6 M_W log C_bas. The source's exact endpoint weights and
scale bounds give, for its displayed improved allowance b_pi,

\[
 b_\pi-k_{\rm src}\,\mathrm{dirCost}
       \ge 2k_{\rm src}S>0,\qquad S=\sum_\tau w_0(\tau).
\]

This is a lower bound on the numerical upper allowance we obtained.
It is not a lower bound on the frame's actual Gram norm.

There is also an exact sign check on the finite bill. The concrete
source fit constructor uses beta_p=rowBudget(D,p) log p, where
rowBudget takes values in NNReal. Hence beta_p>=0. Over the same
compatible fit family define

\[
 e_{0,p}=\sup_\jmath(-A_{p,\jmath})_+,\qquad
 \delta_{\min}=\sup_{U\ {\rm finite}}\sum_{p\in U}e_{0,p}.
\]

The displayed new joint bill is at least e_0 prime by prime. If H_0
is the original native height allowance with its sharp delta_min,
the paired/compressed certificate satisfies

\[
 \begin{split}
 H_{\rm new}-H_0
 &=d\bigl(b_\pi+2RB_0+g_\gamma\bigr)
                    +2(\delta_{\rm joint}-\delta_{\min})\ge0,\\
 b_\pi+2RB_0+g_\gamma
 &=b_\pi-k_{\rm src}\mathrm{dirCost}
            +(2R+6k_{\rm src})B_0+10m x^{999}>0.
 \end{split}
\]

The valid M-only alternative also has a positive additional core,
b_pi+k_src(log b B0-dirCost). All physical metrics, unsigned
amplitudes, complements and external scalar factors are the same
on both sides of these comparisons. No comparison between source
and native scales is needed for this conclusion.

Thus these specific explicit norm bounds and this nonnegative
source envelope do not improve the sharp native certificate. The
unsigned-main/denominator identity in recovery section 22 remains
in the resulting bound. Increasing the translation count does not
change the normalized per-column cost.

This is a proved limitation of these chosen upper certificates.
It does not prove that the actual source frame is too large, or
that no different native construction can work. A sharper actual
basis/determinant estimate, a sharper signed local supplier, or
new independent arithmetic controlling the joint finite bill could
still be useful. In particular, such a joint bill bound would also
bound delta_min. The already supplied source-backed NNS,
Chebyshev and signed-high scalar estimates remain established.
