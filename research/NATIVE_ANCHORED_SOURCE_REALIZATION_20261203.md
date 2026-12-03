# The original anchored four-channel family as a source witness

## Status and exact claim

This is a paper proposition about the original anchored family in
`NativeSignSchurHandoff.liftedGx`. It gives a common forward realization
of both depth profiles on actual short source rows, preserves their
relative determinant in the original physical metric, and pays the
integer coefficient determinant at the existing source index budget.
The anchors used here already belong to that lifted family. No new
anchor or independent column is inserted into a block.

The proposition also identifies the limit of this construction. Its
short/long comparison reproves the source remainder estimate using
these actual-family images. It does not supply a new small bound for
the native signed difference directly from the native arithmetic.
The source-backed complete-certificate bound and its calibration were
already available in the recovery note, section 19. They are not newly
closed here. No claim of full native signed closure or Lean verification
of this anchored proposition is made. The separate source integral-span
extension has passed fresh compilation, full dependency auditing and
fresh kernel replay at commit
`2484fece357bbe165d4bd9015e6e742719996d3d`; see
[the verification job](https://github.com/OVVO-Financial/RH_Lean/actions/runs/47012737464/job/143934466077).

Sections 7--8 give a local module route and its exact finite-place
cost. Section 9 gives a different paired, positive-Gram construction
that retains the source comparison scalar and avoids the projected
short-module membership requirement. Its actual joint integralizer
cost remains to be bounded within the original native allowance.
These later constructions distinguish that remaining arithmetic
obligation from the explicit determinant identities proved here.

The cited source inputs are the pinned nonterminal short-family,
integer-span index, and `Data.integral_forms_long` contracts, as used
in `NATIVE_STAR_QUOTIENT_REALIZATION_20261202.md`, section 7. The
quantitative selection refinement there is a paper proof, not a new
compiled source theorem.

## 1. Keep the actual anchors and the complete original block labels

For an original occupied site and row label, let the number of
nonempty layers be ell=r+1. In layer coordinates put

\[
 S_D e_j=D_j e_j-D_0e_0\quad(1\le j\le r),\qquad
 A_D=[\mathbf1,S_D].
\]

All D_i are positive integers. Subtracting the zeroth row from each
other row of A_D gives the quotient block from the preceding note, so

\[
 \det A_D=Q_D:=\sum_{i=0}^{r}\prod_{j\ne i}D_j>0.
\]

Let E be the other actual profile, M_i=max(D_i,E_i), and use the
literal original four-channel coefficient matrix

\[
 C_D=O(A_M,A_D)
 =\frac12\begin{pmatrix}A_M+A_D&A_M-A_D\\
                         A_M-A_D&A_M+A_D\end{pmatrix}.
 \tag{1.1}
\]

The rational plus/minus change of coordinates proves

\[
 \det C_D=\det A_M\det A_D=Q_MQ_D>0.                 \tag{1.2}
\]

This change of coordinates is used only to verify the determinant.
Finite integrality is established directly below, without asserting
that the change of coordinates is unimodular at 2.

Let J be the original full-rank physical layer frame and L its common
integer left inverse, LJ=I. For the counting-layer realization these
are the layer repetition map and a choice of one existing address per
layer. For the physical Hasse realization they are J=TE and
L=PT^{-1}, with the actual integer Hasse inverse. Then

\[
 X_D=O(JA_M,JA_D)=(J\oplus J)C_D.                    \tag{1.3}
\]

The corresponding formula uses the same J,L,M for E. Take the direct
sum over every original occupied-site and row label. Write
\(\mathcal J,\mathcal L,C_D,X_D\) for the resulting block matrices,
and N for the number of columns. Thus

\[
 \mathcal L\mathcal J=I_N,\qquad X_D=\mathcal J C_D,
 \qquad c_D:=\log\det C_D
       =\sum_{\text{blocks}}(\log Q_M+\log Q_D).
 \tag{1.4}
\]

This direct sum represents the product of the original block Gram
determinants appearing in `liftedGx`. Two original labels remain
distinct summands even if they have identical address values or
widths. The construction does not assert an operator on the ambient
space obtained by identifying overlapping address values.

### Exact rank and the one-layer case

Use the original notation Top,T,P,n_tr and k=|T|n_tr. If ell_s is
the number of partners at occupied site s, the original incidence
identity and row count give

\[
 \sum_s\ell_s=|\mathrm{Top}|\,|P|,\qquad
 N=2k|\mathrm{Top}|\,|P|.                             \tag{1.5}
\]

The rank per original repetition is therefore

\[
 s_0=2|T|\,|\mathrm{Top}|\,|P|.                       \tag{1.6}
\]

In particular s_0>0 whenever the original T,Top,P are nonempty;
no site with two partners is needed. When ell=1, the bare star has
rank zero, but A_D=[1] and C_D=I_2. Its two existing anchors are
genuinely retained and contribute rank two and determinant one.
External rank-zero scalar factors in the complete arithmetic
certificate remain external; these two anchors do not represent them.

If P is empty, this physical population has rank zero and cannot meet
a positive near-full-source quota. It must be treated as that case,
not repaired by adding columns. The statement s_0>0 is discharged
under the actual nonempty-population hypothesis, not for an arbitrary
possibly empty served subset.

## 2. Integer source images and their exact source cost

Choose N independent members Y of the actual finite short source
family, with N no larger than the dimension of its span. Define

\[
 \mathcal F=Y\mathcal L.
\]

Then on the original physical columns, without changing either depth
profile,

\[
 \mathcal F X_D=YC_D,\qquad \mathcal F X_E=YC_E.       \tag{2.1}
\]

The map has coefficients in the source field. The relevant integer
assertion is that its displayed images are integer combinations of
the same actual source rows, not that Y itself is an integer matrix
in an arbitrarily chosen complex basis.

For the admitted high primes with x>4, every owner prime is odd.
D_i,E_i,M_i are therefore odd. The matrices A_M,A_D,A_E have exactly
the same entries modulo 2: their anchor column is all ones, and
their star columns have the same support and odd nonzero entries.
Consequently C_D and C_E in (1.1) are integer matrices.

The source integer-span supplier therefore gives

\[
 \operatorname{IndexLe}(YC_D,\delta),\qquad
 \operatorname{IndexLe}(YC_E,\delta)                   \tag{2.2}
\]

at the same source allowance as Y. Invertibility in (1.2) proves
independence. No inverse of A_D or C_D is used for the integer-span
claim; no new local denominator is introduced.

There is also a uniform fallback if the oddness hypothesis is not
available: use \(2\mathcal F\), whose images are Y(2C_D),Y(2C_E).
The coefficient matrices 2C_D,2C_E are integral for arbitrary integer
profiles. Their determinants acquire 2^N, and their squared
covolumes acquire 2^(2N). Thus the extra common logarithmic cost is
exactly 2N log 2. It cancels in the relative reading and must remain
in an absolute source comparison. This fallback changes the forward
map, not the original physical columns or their metric.

In the formulas below let lambda=1 in the actual odd-prime case,
or lambda=2 for this explicitly paid fallback. The source images are
\(Z_D=Y(\lambda C_D)\).

## 3. Exact metric identity and signed reading

Keep the original physical positive inner product. Its fixed positive
scalar factors, including any common nominal class or factorial
factor, are part of that inner product; they are not discarded or
interpreted as an integer change of basis. Let

\[
 B_J=\log\det(\mathcal J^*G\mathcal J),\qquad
 W_D=\log\det(X_D^*G X_D),
\]

where G denotes this fixed positive metric on the direct sum. Since
\(\mathcal J\) has full column rank,

\[
 W_D=B_J+2c_D,\qquad W_E=B_J+2c_E.                    \tag{3.1}
\]

For each actual conjugated source realization sigma, let Y_sigma
denote the baseline source realization of these rows and put
\(v_Y(\sigma)=\log\det\operatorname{Gram}(Y_\sigma)\).
Integer coefficients are fixed under every such conjugation. Hence

\[
 v_D(\sigma)
 =v_Y(\sigma)+2c_D+2N\log\lambda.                    \tag{3.2}
\]

Equations (3.1)--(3.2) give the same exact relative reading:

\[
 \frac{W_D-W_E}{2}
 =\frac{v_D(\sigma)-v_E(\sigma)}2
 =c_D-c_E
 =\sum_{\text{blocks}}(\log Q_D-\log Q_E).
 \tag{3.3}
\]

In particular the unsigned M, physical base Gram, source base Gram,
and optional common factor 2 all cancel. Equality (3.3) does not
require an isometry between the physical and source spaces.

For the original counting metric, (3.3) is exactly the relative
volume in `SignSchurHandoff.liftedGx`. The existing
`lifted_relative_price` and `originalGx_price` give its original
bare-star reading with the already measured angular error. For one
block with layer sizes l_i and 0<m<=l_i, that error is

\[
 \left|\log Q_D-\log Q_E
       -(\operatorname{logVolume}(D)-\operatorname{logVolume}(E))\right|
 \le\frac12\left(\log\sum_i l_i-\log m\right).
 \tag{3.4}
\]

For the complete original served population, a common block error L_a
gives the existing normalized allowance
\(6|\mathrm{occupied}|L_a/(c|\mathrm{Top}|)\).
The relative identity remains valid in any fixed positive nominal
metric and for the Hasse frame, because its base Gram in (3.1) is
common. A metric or scalar that actually changes between D and E
would contribute its determinant ratio and cannot be omitted by this
argument.

## 4. Source short/long comparison on these same images

Use source notation d,m,H,B,b,rem and L_s=(log b)B. Suppose

\[
 (1-4/b^2)d\le N\le n_0\le d,                        \tag{4.1}
\]

where n_0 is the dimension of the actual selected short-image span.
Every selected row has squared norm at most exp(h) at every required
source realization, with

\[
 h=H-m\,\mathrm{rem}+L_s,\qquad
 \delta\le5d\log(1+b^2)B.                            \tag{4.2}
\]

Hadamard and the exact square coefficient determinant give the common
all-conjugate upper bound

\[
 v_D(\sigma)\le Nh+2c_D+2N\log\lambda.               \tag{4.3}
\]

The source long-forms theorem applies to these same independent
integer-span images and gives

\[
 d(H-3L_s)\le Nh+2c_D+2N\log\lambda+2\delta.          \tag{4.4}
\]

The quantifier in this step matters. `integral_forms_long` lower-bounds
a common all-conjugate upper bound V; it does not assert that each
individual embedding's actual covolume is at least this lower bound.
Equivalently, one may use the finite real supremum
\(\mathcal V_Y=\sup_\sigma v_Y(\sigma)\). The uniform short bound
makes it finite, and then the exact envelope is
\(\mathcal V_D=\mathcal V_Y+2c_D+2N\log\lambda\).
The long-forms theorem implies
\(d(H-3L_s)\le\mathcal V_D+2\delta\).

There are consequently genuine lower and upper inequalities for the
same original physical volume:

\[
 \begin{split}
 W_D&\ge B_J+d(H-3L_s)-Nh-2\delta-2N\log\lambda,\\
 W_D&=B_J+2c_D.
 \end{split}                                                   \tag{4.5}
\]

All physical metric factors are retained in B_J. They cancel when
the two inequalities are compared.

### The actual coefficient determinant is affordable to the source

For both original high-prime removal profiles, the capacity bounds
give 0<=alpha_p,beta_p<=d_p<=x and p<=x. Thus every amplitude of
D,E,M has log at most x log x. For r>=1, r+1<=2^r, so

\[
 \log Q_D,\log Q_E,\log Q_M\le r(x\log x+\log2).
\]

For r=0 all three logarithms are zero. Summing over the anchored
four-channel blocks yields, with C_x=x log x+log 2,

\[
 0\le c_D\le2\sum_{\text{blocks}}r\,C_x\le NC_x.      \tag{4.6}
\]

The source crude estimate -h<=b^2 x^99 and (4.1) imply from (4.4)

\[
 \boxed{
 m\,\mathrm{rem}\le
 4L_s+4x^{99}+2C_x+2\log\lambda
       +10\log(1+b^2)B.}
 \tag{4.7}
\]

Indeed d(H-3L_s)-Nh equals
\(d(m\,\mathrm{rem}-4L_s)+(d-N)h\), and
\((d-N)h\ge-4dx^{99}\). For the original source scales
log b=x^epsilon and B=f a(log b)^3 with f>=1 and a>=xb, the
right side of (4.7) is eventually at most (log b)^2 B. The extra
2 log lambda is constant. This is the same source remainder scale,
proved with the literal anchored physical-family images.

The allowance in (4.2) is still the source allowance. Nothing in
integer recombination or (4.7) identifies it with a different prescribed
native finite-height budget.

## 5. Matching complete blocks to the source quota

The refined finite selection argument in the quotient note, section
7.1, gives at paper level

\[
 n_0\ge(1-2/b^2)d
\]

at the original source bound 5d log(1+b^2)B. It uses the actual
spreading error at most 1/(4b^2), not a new inflated cardinal budget.

Assume the original Top,T,P are nonempty, so s_0 in (1.6) is positive.
If s_0<=2d/b^2, choose the original free positive row parameter

\[
 n_{\rm tr}=\lfloor n_0/s_0\rfloor,\qquad N=s_0n_{\rm tr}.
\]

For b>=2 the stated bounds ensure n_tr>=1, and

\[
 N\le n_0,\qquad n_0-N<s_0,\qquad N\ge(1-4/b^2)d.
\]

Every original block and both of its anchors/sectors are retained;
there is no truncation inside a fixed block population. The row
parameter is chosen once when constructing this family. This does
not change the row count of a family that was already fixed.

In the shared-scale parameter regime of the recovery note, section
18, the original native per-repetition bound gives

\[
 s_0\le2x^{5+16\epsilon+2\epsilon/100},
 \qquad
 \log d\ge\tfrac14x^{5+\epsilon}-\log3,
 \qquad \log b=x^\epsilon.
\]

These inequalities imply s_0<=2d/b^2 eventually: the ratio is bounded
by a polynomial in x times
\(\exp(2x^\epsilon-\tfrac14x^{5+\epsilon})\), which tends to zero.
Thus the earlier positivity problem for bare stars is removed by
retaining the existing anchors, and the quantitative size margin is
available in that stated regime. These are paper deductions under
the displayed parameter and nonempty-population hypotheses, not an
assertion of a new uniform parameter-matching theorem for every
previously fixed source/native population.

## 6. Why this is not yet a new native signed cancellation

Let

\[
 R_{\rm cof}=c_D-c_E
           =\sum_{\text{blocks}}(\log Q_D-\log Q_E).
\]

Equation (3.3) realizes this actual signed reading in both spaces.
Nevertheless the quantitative comparison (4.4) contains only the
absolute determinant c_D. The same proof works with E=D, when
R_cof is zero. The common reference M affects a harmless unsigned
coefficient cost, but the signed difference is not what forces the
source remainder estimate.

Even crossing the lower bound for D with the upper bound for E gives
only

\[
 2R_{\rm cof}\ge
 d(H-3L_s)-Nh-2\delta-2c_E-2N\log\lambda.             \tag{6.1}
\]

Substituting R_cof=c_D-c_E cancels c_E identically and reduces (6.1)
to (4.4). Reversing D and E gives its counterpart for c_E. Two
absolute lower bounds cannot be subtracted to obtain a small signed
difference. The source errors L_s and delta, together with the
absolute determinant c_E in (6.1), have also not been shown to fit the
original normalized native signed allowance.

Thus (4.5) really is a pair of estimates on the same physical volume,
with its exact metric retained. Comparing them is nevertheless the
source absolute-volume argument expressed in these physical
coordinates. The correction B_J cancels; the useful arithmetic is
still in the actual source short-family and long-forms theorems.

The source analytic return may then convert (4.7) to the known
principal arithmetic source bound. The existing complete calibration
includes all restored pivots, unserved factors and rank-zero scalar
terms and already yields the bound for the original full rational
certificate. The cofactor reading above represents the served
original `liftedGx` volume; it must not be substituted for that complete
certificate while dropping its external ledger.

What has been proved here is a common, quantitatively affordable,
actual anchored-family realization of that nonterminal source
argument, with exact relative metric compatibility and a positive
original anchored rank. A direct native signed completion would need
an additional quantitative relation that uses the actual D/E reading
with its prescribed costs. Literal identification of the source twist
with a profile change is one possible route, not a proved necessary
route or an impossibility barrier. This note does not claim that
additional relation.

## 7. A local comparison-output inclusion with its exact joint cost

This section addresses equation (22.11) of the recovery attachment.
It is a separate local proposition, conditional on an actual transfer
of the short frame to the single-lift space. It constructs a
determinant-priced inclusion. It does not prove a global integer-span
statement, identify the fitted native amplitude reading, or bound its
new cost by the original native allowance.

### 7.1. Hypotheses and the two places

Fix a prime p, a required embedding iota into the source's p-adic
field, and its conjugate place iota^c=iota composed with complex
conjugation. Write O_iota for the corresponding `embValRing` and

\[
 v_\iota(a)=-\log|\iota(a)|\quad(a\ne0).
 \tag{7.1}
\]

This valuation already includes the factor log p: in particular
v_iota(p)=log p under the standard normalization. No further log p
is multiplied into any cost below.

Keep one common full-column-rank cut of rank q>0 and assume the
following actual data have been supplied:

1. A fixed short frame Y has been transferred to the single-lift
   domain by a justified lattice-preserving map. Put B=u_theta Y,
   and assume B has column rank q. The common frame, the transfer,
   and the source integer-span supplier are hypotheses here; a
   determinant identity for the chain alone does not supply them.
2. The unnormalized comparison output X_0 has q columns and satisfies
   \(B^*X_0=\boldsymbol\Gamma\), with the actual invertible
   comparison-scalar matrix \(\boldsymbol\Gamma\). Set
   \(M=B^*B\), which is invertible. All blocks use these same
   q coordinates; mixing blocks is allowed.
3. The actual source index supplier for the fixed Y provides
   nonsingular integralizers
   \(U\in M_q(O_\iota)\) and
   \(V\in M_q(O_{\iota^c})\), such that BU is integral at iota
   and BV is integral at iota^c. If their determinant allowance is
   e_p, retain
   \(v_\iota(\det U)\le e_p\) and
   \(v_{\iota^c}(\det V)\le e_p\).
   One matrix is not assumed to remain integral after conjugation.
   The source `IndexLe` writes its cleared tuple as
   \(y'_i=\sum_k u_{ik}y_k\). Since B here is a column frame,
   U is the transpose of that source clearing matrix u, and V is
   the transpose of the corresponding matrix at iota^c. Their
   determinant costs are unchanged; this is a transpose, not an
   adjoint.
4. A nonsingular comparison input matrix W_0 has been chosen such
   that X_0 W_0 is genuinely integral at iota. Its columns belong to
   the actual qualified-test module, with its closure under the
   O_iota-linear combinations used below established. If a proposed
   qualification is not such a module, that closure is an additional
   hypothesis, not a consequence of output integrality. Its existing normalization and
   determinant price are retained separately. Projected matching is
   not substituted for this output-integrality hypothesis.
5. The actual paired-integrality statement applies to these forms:
   pairing the iota^c-integral columns BV with either BU or X_0 W_0
   gives entries in O_iota. This hypothesis includes the actual
   source class, gauge, and pairing normalization. It is not inferred
   from positive definiteness of M.

Algebraicity is not needed for the local valuation-ring elimination
below. If this proposition is instead to be interpreted as a
number-field lattice calculation, additionally assume that all
entries of M, \(\boldsymbol\Gamma\), U,V,W_0 lie in one common
conjugation-stable number field for this local instance. Then the
finite elimination can be carried out in that field. This additional
algebraicity hypothesis, and any uniform field or support assertion
over the varying twists and places, is not supplied by the
integer-span extension. The general source `embValRing` need not be
a DVR; no ordinary module length or finite residue-field cardinality
is used below.

Define the two actual q by q matrices

\[
 G=V^*MU,\qquad H=V^*\boldsymbol\Gamma W_0.            \tag{7.2}
\]

The preceding paired-integrality hypothesis gives
\(G,H\in M_q(O_\iota)\), and both are nonsingular. In particular
the use of V at the conjugate place is essential: the entries of V^*
are integral at iota.

If the available pairing theorem instead gives integrality only
after multiplication by an actual nonzero scalar kappa, use kappa G
and kappa H in (7.2). Their quotient G^{-1}H is unchanged. All exact
costs below are therefore unchanged, while the coarse upper bound
using det G must include the additional q v_iota(kappa). No such
normalizer is silently set to one.

### 7.2. Explicit local inclusion

Let

\[
 A=G^{-1}H
   =U^{-1}M^{-1}\boldsymbol\Gamma W_0,\qquad
 K=\{z\in O_\iota^q:Az\in O_\iota^q\}.              \tag{7.3}
\]

Equivalently, K is the exact preimage
\(\{z\in O_\iota^q:Hz\in G O_\iota^q\}\).
For z in this module, put

\[
 F_z=M^{-1}\boldsymbol\Gamma W_0z=U A z.
\]

Then \(F_z\in U O_\iota^q\subseteq O_\iota^q\). Thus YF_z
lies in the local O_iota-span of the actual short frame, and BF_z
is locally integral because it is an integral combination of the
already integral columns BU. At the same time X_0 W_0 z remains an
actual integral qualified output, and

\[
 \boldsymbol\Gamma W_0z=MF_z,\qquad
 X_0W_0z-BF_z\in\operatorname{range}(B)^\perp.
 \tag{7.4}
\]

The orthogonality is with respect to the actual complex inner product:
applying B^* gives zero by the first equality. There is no assertion
that the orthogonal projection itself preserves an integral lattice.

This is local O_iota-span membership. The coefficients and the module
K can depend on the place. In particular, (7.4) does not imply that
YF_z is in the global Z-span of the original source family. The global
integer-span extension may be used beforehand to supply the source
index contract for the fixed global Y; it cannot be reapplied to
F_z merely from the local membership just proved.

### 7.3. Exact determinant loss without a DVR assumption

Finite elimination over a valuation ring gives

\[
 A=P\,\operatorname{diag}(a_1,\ldots,a_q)\,Q,
 \qquad P,Q\in\operatorname{GL}_q(O_\iota),\quad a_i\ne0.
 \tag{7.5}
\]

Indeed at each step choose an entry of minimum valuation among the
finitely many remaining nonzero entries. Every other entry divided
by that pivot belongs to the valuation ring, so integral elementary
row and column operations eliminate its row and column. Induction
gives (7.5). This uses total divisibility of finitely generated ideals,
not discreteness of the value group.

Put

\[
 z_i=\begin{cases}1,&v_\iota(a_i)\ge0,\\
                  a_i^{-1},&v_\iota(a_i)<0,
       \end{cases}
 \qquad Z=Q^{-1}\operatorname{diag}(z_1,\ldots,z_q).
\]

Then Z and AZ are integral at iota, and

\[
 K=Z O_\iota^q,\qquad
 \tau_\iota:=v_\iota(\det Z)
     =\sum_{i=1}^q\max\{0,-v_\iota(a_i)\},\qquad
 |\iota(\det Z)|=e^{-\tau_\iota}.                      \tag{7.6}
\]

This is the exact additional determinant loss for the target
U O_iota^q in (7.4). If an integral nonsingular Z' also satisfies
AZ' integral, each of its columns lies in K, so Z'=Z R for an
integral R. Consequently v_iota(det Z')>=tau_iota. In the source's
index language, Z supplies a concrete `IndexDvd`-style determinant
witness; it is not a claim about an ordinary module length.
The sharpness is for these fixed U,W_0 and this target U O_iota^q;
it is not an optimality claim over different integralizers or a
larger admissible short module.

Taking the columns of Z in (7.4) gives square matrices

\[
 W=W_0Z,\qquad F=UAZ\in M_q(O_\iota),\qquad
 \boldsymbol\Gamma W=MF,
\]

with all columns of F actually in U O_iota^q. Thus the inclusion
has been constructed, with the new multiplicative determinant
factor precisely e^{-tau_iota} relative to the already priced W_0.
This is a finite-place witness calculation. It supplies no independent
Archimedean norm bound for the place-dependent matrices Z,W or F.
If any of these matrices is used to change an Archimedean frame, its
actual norm and determinant contribution must also be retained.

### 7.4. The joint cost retains the comparison-scalar credits

Let \(\mathcal J=G O_\iota^q+H O_\iota^q\). With P,Q,a_i
from (7.5), put b_i=1 when v_iota(a_i)>=0 and b_i=a_i otherwise.
Then

\[
 J=G P\operatorname{diag}(b_1,\ldots,b_q)
\]

is a basis matrix for this joint module: it follows from
\(H=GA\) and
\(O_\iota^q+A O_\iota^q
  =P\operatorname{diag}(b_i)O_\iota^q\).
Since G and H are integral, J is integral as well. Its determinant
therefore has nonnegative valuation, and

\[
 \boxed{\tau_\iota
       =v_\iota(\det G)-v_\iota(\det J)
       \le v_\iota(\det G).}                              \tag{7.7}
\]

Equation (7.7) is a joint image/preimage computation. All blocks are
combined before J is formed, and the actual
\(\boldsymbol\Gamma W_0\) occurs in H. No per-block denominator
sum replaces it. In particular the upper bound v_iota(det G) is not
a necessary price: if H=G R with R integral, tau_iota=0 even when
det G has large valuation.

Without an additional pairing normalizer, the source integralizer
allowances give only the coarse comparison

\[
 v_\iota(\det G)
 =v_\iota(\det M)+v_\iota(\det U)
                     +v_{\iota^c}(\det V)
 \le v_\iota(\det M)+2e_p.                              \tag{7.8}
\]

They do not establish a bound for the exact loss tau_iota by the
prescribed native allowance. To use this construction in the original
global contract, one still needs an e'_p dominating these additional
losses at every embedding required there, with its joint finite-subset
sum, combined with the already charged normalizations, at most the
available native budget. An eventual signed prime-prefix height
bound is not that finite-subset estimate.

Thus the remaining local term is explicit: it is (7.6), equivalently
the determinant difference (7.7), for the actual G,H. This section
proves neither its required uniform global bound nor the prerequisite
lattice-preserving transfer from the full short-row chain to the
single-lift comparison space. It does prove the claimed local
inclusion with its exact joint determinant price, conditional on
those stated actual inputs.

## 8. The larger local source-image module has a uniform supplier

The selected-Y target in section 7 is not the only module allowed by
the source. The proof of `Data.short_forms` already gives the following
stronger local statement. This is a paper extraction of its existing
`IndexDvd.sup` argument, not a new submitted Lean theorem.
The source identifiers below refer to `lsernau/grh-lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, under `grh-compact/src`.

### 8.1. Uniform local image-module proposition

Fix the source data D, its actual positive rational q and maps
\(B_s=q\,D.\mathrm{projectedPoincare}(s)\), and the same finite
translate set t. These are fixed before the prime, embedding, twist,
or finite family of rows. At a prime p and embedding iota, put

\[
 \mathcal C_{p,\iota}
  =\{\phi\in D.\mathrm{ramifiedColumns}:
                \phi\in D.\mathrm{integralColumns}_{\iota}\},
 \qquad
 \mathscr M_{t,p,\iota}
  =\sum_{s\in t} B_s(\mathcal C_{p,\iota}).            \tag{8.1}
\]

The first condition is understood through the actual ramified-column
subtype map. These are O_iota-modules. In particular the second is
the whole local integral image module, not the local span of a
previously selected short basis. The integer span of the global
`Set.image2 (B ·) t D.integralRamified` is contained in it.

Let c_col=dim_C D.Column, and set

\[
 e_p=|t|c_{\rm col}\,D.\mathrm{allowedLoss}(p)\log p.
 \tag{8.2}
\]

For every prime p, every iota above p, every admissible source twist
vartheta prime to p, every finite n, and every tuple
\(y:\operatorname{Fin}n\to D.\mathrm{rows}\) whose entries belong
to \(\mathscr M_{t,p,\iota}\), there is a matrix
\(u\in M_n(O_\iota)\) such that

\[
 |\iota(\det u)|\ge e^{-e_p},\qquad
 D.\Theta_\vartheta\left(\sum_k u_{ik}y_k\right)
      \in\operatorname{integralForms}_{\iota}
 \quad\text{for every }i.                              \tag{8.3}
\]

The same explicit e_p works for every such tuple, irrespective of
its number of generators or its dependence on the place. The source
bound `sum_allowedLoss_mul_log_le` gives, with the source's original
nonprime convention,

\[
 \sum_{p\in U}e_p\le |t|c_{\rm col}D.\mathrm{budget}
 \quad\text{for every finite }U.                       \tag{8.4}
\]

For the original selected translates, this is at most
\(5d\log(1+b^2)D.\mathrm{budget}\). This remains a source
allowance, not an identification with the prescribed native allowance.
No short-norm bound is asserted for arbitrary members of this larger
module; the source's specially chosen short spanning family and its
Archimedean estimate remain separate inputs.

**Proof provenance.** In `New/Columns/LocalStatement.lean`,
`Data.exists_indexDvd_Bmu_divisible` supplies, for fixed p and iota,
an integral column submodule S with `IndexDvd` dividing p^ell,
\(\ell\le D.\mathrm{allowedLoss}(p)c_{\rm col}\).
Importantly, this same S works for every twist prime to p and every
`IsGoodDatum` Psi, before those data are chosen. Take the integer
beta and the rational q exactly as in `Data.short_forms`; their
p-adic valuations cancel the stated B_mu divisibility.

Restrict S to the ramified columns. `Data.seesaw` supplies its actual
good datum for each twist, and
`Data.goodProjTranslate_mem_integralForms` transports the resulting
integrality to each B_s image under the full chain Theta. The same
`IndexDvd.comap` and `IndexDvd.sup` calls used in `short_forms` now
apply to an arbitrary finite tuple in the module (8.1), rather than
only to members of the global image set. The clearing determinant
divides the corresponding p-power with exponent at most |t|ell.
This proves (8.3); the displayed common e_p and the original
allowed-loss sum prove (8.4).

Thus local, place-dependent tuples can use this supplier once their
membership in (8.1) is proved: the summable bound has been chosen
uniformly before the tuple. This is a direct use of the underlying
local module argument. It does not deduce global integer-span
membership from local coefficients or change the quantifiers of the
already compiled integer-span endpoint without proof.

### 8.2. What the actual comparison construction supplies

The available larger module does not yet identify the comparison
output as one of its images. The literal source domains and targets
are:

| Construction | Domain | Output |
| --- | --- | --- |
| B_s | Ramified columns on X_0 | `D.rows`, the good forms on Y_0 at the source principal level |
| `D.Bμ vartheta Psi` | `D.Column` | Algebraic forms on Y_m after the full m-step definite chain and `restrictToY` |
| `D.Theta vartheta` | `D.rows` | The full-chain realization on Y_m at its actual `lastResLevel` |
| `comparisonForm j vartheta` | `Tables j` | `(D.auxPair vartheta j).FormV`, on V_j=I_(r+t) at its auxiliary-pair level |
| `goodLift vartheta j` | Good forms on W_j | That same auxiliary-pair form space on V_j |

Here the r,t,m in the space names are the source parameters, not the
native star rank or the finite translate set in (8.1).

`New/Exchange/CrudeModularData.lean` defines B_mu as the full chain
followed by `restrictToY`. `New/Trace/GoodIdempotent.lean` defines
the auxiliary pair with W=W_j and V=I_(r+t). In
`New/Rows/ComparisonForms.lean`, the comparison output is instead
a class sum of product forms built from `lineMultiplier` and the
input table. Its proved identity is

\[
 u_\vartheta^*gl_\vartheta
       =\gamma_\vartheta A,                            \tag{8.5}
\]

with A a common surjection from tables to good forms on W_j.
The source seesaw identity is a different equality: the full-chain
image of a Poincare generator agrees with B_mu for the good datum
it constructs; good-projection translates are then accounted for by
`iota_goodProjTranslate_apply`.

The all-good-data quantifier in the divisibility theorem permits any
proved `IsGoodDatum` in that full-chain construction. It does not
change B_mu's column domain, its Y_m target or its output level,
and it does not by itself express gl_j or X_0 as B_mu of a locally
integral ramified column. Nor does the seesaw theorem assert that
every good Psi has the same Poincare-image identity. The comparison
identity (8.5) concerns an adjoint; it is not such an integral
preimage assertion.

For example, after an actual compatible transfer T_j from the row
space to good forms on W_j has been supplied, the concrete sufficient
membership for the projected comparison is

\[
 (T_jY)M_\vartheta^{-1}\boldsymbol\Gamma_\vartheta
                 W_{0,\vartheta}O_\iota^q
       \subseteq T_j(\mathscr M_{t,p,\iota}).             \tag{8.6}
\]

This allows the entire module (8.1), including its generators beyond
the selected Y. The present source comparison-form and seesaw
identities do not establish (8.6). `GoodFormTransfer.lean` proves
equal Hecke traces, determinants, dimensions and eigensystem
occurrence on Y_0 and W_j; those statements do not themselves
construct T_j with the required local-module property. A new direct
full-chain comparison could also address the membership without
choosing this particular transfer route.

Consequently the whole-image-module avenue remains available and
has the uniform supplier (8.3)--(8.4). The unresolved assertion for
this application is the actual comparison-output membership, not a
restriction that forces use of the smaller selected-Y lattice.

## 9. Keeping the actual comparison form in the paired determinant

There is a second route which does not require the projected
membership equation of section 7. The actual comparison form can
remain in the two existing sectors, with its source comparison scalar
retained. The mixed determinant, and also a projected positive Gram
determinant, then have an exact native reading multiplied by that
scalar. The remaining arithmetic condition is a joint determinant
price for actual integralizers. This section computes that condition;
it does not assert that its price fits the original native budget.

The complex Gram core of (9.8), including its full source scalar and
arbitrary square amplitude matrices, is implemented in
`NativePairedComparisonGram.lean` and submitted to the native audit
and fresh replay. That file also proves the projected cross-pairing
identity. It retains the supplied ambient Hermitian metric as an
explicit parameter and assumes the original source Gram is
nonsingular. The source-contract instantiation and
finite-place arguments below remain paper proofs with their stated
hypotheses. They are not assertions that a complex source frame has
the original real `coDiv` entrywise metric. Equality of complete
determinants does not assert an isometry of frames.

### 9.1. Keep the fixed table map and its normalization

At the pinned source revision
`72fead102f663d5c7a407964a13dc0cf9d977207`,
`New/Rows/ComparisonForms.lean::exists_comparison_forms` supplies

\[
 u_\vartheta^*gl_\vartheta=\gamma_\vartheta A,
 \qquad A:\mathrm{Tables}\longrightarrow\mathrm{goodForms}
 \quad\hbox{surjective}.                              \tag{9.1}
\]

The source and target here are the single-lift spaces listed in
section 8.2. Choose an actual injective d-column frame Y in that
domain, and a fixed d-column table map K. Put

\[
 B_\vartheta=u_\vartheta Y,\qquad
 X_\vartheta=gl_\vartheta K,\qquad
 C=Y^*AK.
\]

Assume C is invertible. Then the actual identity is

\[
 B_\vartheta^*X_\vartheta=\gamma_\vartheta C
      =:\Gamma_\vartheta.                            \tag{9.2}
\]

In particular C is not silently replaced by the identity. The
normalized table section used in recovery section 16.6 is

\[
 K_0=A^*(AA^*)^{-1}Y(Y^*Y)^{-1},\qquad Y^*AK_0=I_d.
 \tag{9.3}
\]

The inverses exist by surjectivity of A and injectivity of Y.
For its actual table metric this section has

\[
 K_0^*K_0=(Y^*Y)^{-1}Y^*(AA^*)^{-1}Y(Y^*Y)^{-1}.
 \tag{9.4}
\]

Formula (9.3) supplies a right inverse over the complex field. It
does not supply integrality in the table gauges. The repaired
smaller-cut testedness and algebraic realization established in
recovery sections 16--20 are needed when this particular section is
used as a qualified comparison family; they are not asserted for an
arbitrary K merely from (9.2).

One may use the concrete source normalization \(\gamma_1=1\).
Its provenance is the proof of `exists_comparison_forms`, which
chooses \(\gamma_\vartheta=\overline{\kappa_1/\kappa_\vartheta}\)
after proving every \(\kappa_\vartheta\ne0\). This normalization
does not remove C or make K integral. The theorem's interface states
the nonzero scalar and its relative squared norm; the additional
baseline equality here refers to that displayed concrete choice.

The same source contract proves that \(gl_\vartheta\zeta\) is
integral away from the twist conductor when the input table satisfies
the stated conjugate Weyl-gauge integrality. Its norm statement is

\[
 h\,(gl_1\zeta).\mathrm{normSqAt}(\sigma)
 \le e^{2r_{\rm src}B_0}
             \sum_a\mathrm{weylNormSq}(\sigma\circ\zeta_a),
 \qquad h=\mathrm{smallHookNumber}.                  \tag{9.5}
\]

For \(\zeta=Kz\), this carries the actual table-map norm of K.
For K_0, that norm includes (9.4). No estimate by the physical
Hasse-frame norm follows just from (9.5). Conversely the determinant
argument below does not require a separate column-norm estimate for
K_0: its baseline determinant is known exactly. Its finite-place
integralization still has to be paid.

### 9.2. The mixed identity and its positive-Gram realization

Keep one original completed physical block, including both existing
sectors and their original anchors. Use the recovery notation

\[
 J=TE,\quad H=J^*J,\quad\Delta=\det H>0,
 \quad A_M,A_D,A_\vartheta\in GL_d(\mathbb C),
 \quad A_o=A_D.
\]

Here the A's must be the actual specified native amplitude matrices,
with their proved fitted reading. They are not inferred from a
source theta action. Let \(a_M=\det A_M\),
\(a_\vartheta=\det A_\vartheta\), and keep the original positive
rational metric scalars \(q_+,q_-\). Define

\[
 \mathcal D_\vartheta
  =(q_+q_-)^d\Delta^2
        \overline{a_Ma_\vartheta}\,a_Ma_\vartheta.
 \tag{9.6}
\]

This is the complete physical Gram determinant. In particular its
unsigned factor \(a_M\) has not been canceled. On the two copies of
the actual source output space corresponding to those same sectors,
put

\[
 \begin{split}
 U_\vartheta&=\operatorname{diag}
  (\sqrt{q_+}B_\vartheta A_M,
          \sqrt{q_-}X_\vartheta H A_\vartheta),\\
 V_\vartheta&=\operatorname{diag}
  (\sqrt{q_+}X_\vartheta A_M,
          \sqrt{q_-}B_\vartheta H A_\vartheta).
 \end{split}
\]

Taking determinants of their cross Gram gives exactly

\[
 \det(U_\vartheta^*V_\vartheta)
   =\mathcal D_\vartheta
        \overline{\det C}\det C\,
        (\overline{\gamma_\vartheta}\gamma_\vartheta)^d.
 \tag{9.7}
\]

Indeed the two diagonal cross-Gram blocks contain respectively
\(\Gamma_\vartheta\) and \(\Gamma_\vartheta^*\). Their
determinants multiply as in (9.7), whether or not C or H commute.
The part of X orthogonal to B disappears from this mixed pairing.
For K_0 and the concrete \(\gamma_1=1\), its baseline determinant
is exactly \(\mathcal D_o\).

There is also a realization using a positive Gram, so one need not
first formalize a new two-map version of `one_determinant_paired`.
Write \(M_\vartheta=B_\vartheta^*B_\vartheta\) and

\[
 \widehat X_\vartheta=P_{\operatorname{range}B_\vartheta}X_\vartheta
             =B_\vartheta M_\vartheta^{-1}\Gamma_\vartheta.
\]

Replace X by \(\widehat X\) in U and call the resulting frame
\(\widehat U\). Then

\[
 \det\operatorname{Gram}(\widehat U_\vartheta)
   =\mathcal D_\vartheta
      \overline{\det C}\det C\,
      (\overline{\gamma_\vartheta}\gamma_\vartheta)^d.
 \tag{9.8}
\]

This follows by canceling \(\det M_\vartheta\) between the two
Gram blocks. The comparison scalar is retained: there has been no
division by \(\gamma_\vartheta\). The complete frame has rank
2d, the fixed input can remain \(\operatorname{diag}(A_M,A_D)\),
and the varying map uses the actual factor
\(A_\vartheta A_D^{-1}\), as in recovery section 20.1.

Using the unprojected positive Gram instead of (9.7) or (9.8) would
introduce a different quantity. If
\(X=BM^{-1}\Gamma+E\), \(B^*E=0\), its extra factor is

\[
 \frac{\det M\det(X^*X)}{|\det\Gamma|^2}
   =\det\bigl(I+(E\Gamma^{-1}M^{1/2})^*
                       (E\Gamma^{-1}M^{1/2})\bigr)\ge1.
 \tag{9.9}
\]

No bound for this factor is needed in (9.7)--(9.8), and it cannot
simply be omitted when using the unprojected positive Gram. These
are determinant comparisons in the stated metrics; no assertion
that the source frame has the physical entrywise Gram is made.

### 9.3. Actual integralizers and the exact paired recovery price

Fix the prime and required embedding \(\jmath\), with
\(\jmath^c=\jmath\circ\mathrm{conj}\). Choose nonsingular
actual integralizers at the two places:

\[
 B W_{B,\jmath},\quad X W_{X,\jmath}
       \text{ integral at }\jmath,
 \qquad
 B W_{B,\jmath^c},\quad X W_{X,\jmath^c}
       \text{ integral at }\jmath^c.
\]

The X families retain whatever qualified-test witnesses are used.
These are integralizers of the actual output forms, including the
class representatives and Weyl gauges. An integral matrix acting
on coefficients alone does not supply these assertions.

For each fixed twist and prime, choose one representative from every
orbit of embeddings under \(\jmath\mapsto\jmath^c\). Define the
following two target bases once for each such pair, with the displayed
swapped assignment at its conjugate. This gives one coherent family
of paired targets. The orbits have no fixed point: an embedding of
the algebraic numbers cannot identify i with -i.

For the projected frame (9.8), take target bases

\[
 \Xi_\jmath=\operatorname{diag}
    (BW_{B,\jmath},\widehat XW_{X,\jmath}),\qquad
 \Xi_{\jmath^c}=\operatorname{diag}
    (\widehat XW_{X,\jmath^c},BW_{B,\jmath^c}).
 \tag{9.10}
\]

Both lie in the same original \(L\oplus L\), with
\(L=\operatorname{range}B\). Their cross pairings are pairings
of the actual integral B and X families, since
\(B^*\widehat X=B^*X\). If the actual class/Weyl metric gives
paired integrality, the O-linear spans of these targets have the
integrality required by the paired determinant theorem. Otherwise
the actual determinant denominator bill must be retained. Denote a
bound on the cross-pairing determinant by \(e^{b_p}\), uniformly
over the required embeddings. A class-based paired-integrality
estimate for these actual output spaces is one way to obtain b_p.
It uses the corresponding class and Weyl normalization and does
not require the separate `DenominatorLe` hypotheses.

Alternatively, suppose `DenominatorLe` is available at the embedding
where the determinant is estimated for this same cut L. To obtain
\(b_p=2d r_{\rm src}\beta_p\), require the actual first families
\(XW_{X,\jmath^c}\) and \(BW_{B,\jmath^c}\) to be integral
at every embedding above p. Require the second families
\(BW_{B,\jmath}\) and \(XW_{X,\jmath}\) to be integral at
the selected place and to satisfy the required testedness relative
to \(L^\perp\). Apply the denominator bound to the two diagonal
pairing blocks. The first block can use its unprojected first
family X because its second family lies in L. The second block
uses B against the projection of X. These all-place and cut
hypotheses are additional to the per-place integralizer assertions
above. Use this bill or a valid class-based bill; do not charge
both when only one is used.

Define the actual positive recovery-content factor

\[
 \eta_{\vartheta,\jmath}=
 |\jmath(\det W_{B,\jmath}\det W_{X,\jmath})|
 |\jmath^c(\det W_{X,\jmath^c}\det W_{B,\jmath^c})|.
 \tag{9.11}
\]

Let \(R_\jmath,R_{\jmath^c}\) recombine the columns of
\(\widehat U\) into (9.10). Direct block multiplication gives

\[
 |\jmath\det R_\jmath|\,
 |\jmath^c\det R_{\jmath^c}|
       =\frac{\eta_{\vartheta,\jmath}}
                    {|\jmath\mathcal D_\vartheta|}.
 \tag{9.12}
\]

For the conjugate target the first recovery block contains
\(M^{-1}\Gamma\), and the second contains
\(\Gamma^{-1}M\). Their determinants cancel. What survives is
exactly the four actual integralizer determinants in (9.11), along
with the full native coefficient determinant in (9.6). The source
row convention transposes these recovery matrices and does not
change their determinant.

For the original complementary exponent k and the actual chosen
complement scalar chi, the paired determinant lower-bound condition
is therefore exactly

\[
 \boxed{\quad
  \log|\jmath(\mathcal D_\vartheta
                     (\overline\chi\chi)^k)|
          -\log\eta_{\vartheta,\jmath}\le 2e_p.
 \quad}                                                   \tag{9.13}
\]

The same e_p must work uniformly for every required twist and
embedding; it is chosen before those choices. In addition one needs
\(\sum_{p\in U}e_p\le\delta\) for every finite U, and a uniform total bill
\(\sum_{p\in U}b_p\le B_{\rm pair}\) when the pairing is not
integral. One can instead incorporate \(b_p/2\) into e_p; the
same cost must not be charged twice. A determinant bound with
\(b_p\ne0\) uses the same determinant-integrality proof with
that explicit right side; it is not the literal zero-bill hypothesis
of the already checked theorem.

These formulas require no equation \(\Gamma W=MF\), no membership
in the selected short-row module, and no assertion that an orthogonal
projection preserves an output lattice. They still require the
actual B and X integralizers and their quantitative price.

When their finite adjusted coordinate tables have full rank, the
saturation construction gives an especially explicit version. Let
\(\Pi_{B,\jmath}\) and \(\Pi_{X,\jmath}\) be the maximum norms
of their full-size minors at the indicated place. For the saturated
integralizers,

\[
 \eta_{\vartheta,\jmath}^{-1}
   =\Pi_{B,\jmath}\Pi_{X,\jmath}
      \Pi_{B,\jmath^c}\Pi_{X,\jmath^c}.
 \tag{9.14}
\]

Thus (9.13) is a concrete joint minor-content inequality, not an
unpriced statement that a dual frame exists. The original field and
gauge hypotheses of that saturation construction remain necessary.

Formula (9.14) describes saturation for the stated local integrality
conditions. If the chosen `DenominatorLe` route requires simultaneous
integrality at all embeddings above p, its actual stronger
integralizers and their determinant prices must be used. Independently
optimal local integralizers do not acquire that all-place property
without proof.

### 9.4. The candidate height bound, with every contribution retained

In this subsection take o=1 and use the concrete source normalization
\(\gamma_1=1\) described in section 9.1.

Put \(c_C=\overline{\det C}\det C\). Suppose its actual
all-conjugate baseline bound is
\(\lvert\sigma(c_C)\rvert\le e^{\alpha_C}\); for K_0 one
can take \(c_C=1\), \(\alpha_C=0\). Let
\(\alpha_{\rm phys}\) be the original complete physical baseline
determinant allowance. If (9.13) has the stated finite-subset bound,
the paired determinant argument applied to (9.8) gives

\[
 \operatorname{HeightLe}\left(
   \alpha_{\rm phys}+\alpha_C+2\delta+k g_\chi+B_{\rm pair},
   \frac{\mathcal D_\vartheta}{\mathcal D_o}
                 |\gamma_\vartheta/\gamma_o|^{2d}\right).
 \tag{9.15}
\]

Here \(g_\chi\) is a proved height bound for \(|\chi|^{-2}\).
The source comparison factor has not disappeared. At an actual
source fit, `New/Rows/HeckeValueHeight.lean` proves

\[
 \operatorname{HeightLe}\left(g_\gamma,
         |\gamma_{(\theta_\iota)^j}/\gamma_1|^{-2}\right),
 \qquad
 g_\gamma=10m_{\rm src}x^{999}
       +k_{\rm src}(6B_0-\mathrm{dirCost}).
\]

This is `heightLe_inv_heckeValueProd_div`, using the relative squared
norm identity in (9.1); its \(k_{\rm src}\) is not the native
complement count k. Multiplication in `HeightLe` consequently gives

\[
 \boxed{\quad
 \operatorname{HeightLe}\left(
  \alpha_{\rm phys}+\alpha_C+2\delta+k g_\chi
                       +B_{\rm pair}+d g_\gamma,
  \mathcal D_\vartheta/\mathcal D_o\right).
 \quad}                                                   \tag{9.16}
\]

For several actual source components replace \(d g_\gamma\) by
the corresponding sum over their actual dimensions and fit
families. This is a genuine surviving source term in the candidate
bound. Its use does not identify the source chi of `crude_rows`
with a native metric scalar, nor does it change the proved native
reciprocal reading of \(\mathcal D_\vartheta/\mathcal D_o\).

For clarity, specialize to the restored-product gain-fit instance
of recovery section 22, retaining its actual restored-anchor scales
and norm ledger. There

\[
 \mathcal D_o=Q^{2d}\Delta^2(P_M P_D)^2,\qquad
 d=r+1,\quad k=2,\quad g_\chi=-\log Q,\quad
 \delta_Q=r\log\operatorname{den}(Q),
\]

and the proved native inverse reading has height
\(-2\log P_E\). If the actual (9.13) allowance satisfies
\(\delta\le\delta_Q+E_{\rm int}\), product-formula
nonnegativity applied to (9.16) and that inverse reading yields

\[
 \boxed{\quad
 \log(P_D/P_E)\ge
  -\log P_M-\log\Delta-r\log\operatorname{num}(Q)
  -\tfrac12\alpha_C-E_{\rm int}
  -\tfrac12 B_{\rm pair}-\tfrac12 d g_\gamma.
 \quad}                                                   \tag{9.17}
\]

This displays the candidate additional source gain and all the
costs that accompany it. It does not remove P_M. It is a
specialization to the already specified gain fit, not a new claim
that any anchored determinant has that reciprocal reading.

For the complete original matrix population use the product of all
\(\mathcal D_b\), all \(c_{C,b}\), and all actual integralizer
determinants before bounding (9.13). This retains same-prime
cross-block credits. The native allowance is the original
\(\delta_Q=\sum_b r_b\log\operatorname{den}(Q_b)\), and
the physical contribution in (9.17) is
\(\sum_b[\log P_{M,b}+\log\Delta_b+
r_b\log\operatorname{num}(Q_b)]\). Replace the source term by
\(G_\gamma=\sum_b d_b g_{\gamma,b}\), use the joint
\(\alpha_C,E_{\rm int},B_{\rm pair}\), and retain the old
complement count. If the original certificate has an outside
rank-zero or unserved scalar factor \(R_{\rm out}\), the bound
for \(\log R_{\rm all}\) has the additional explicit term
\(+\log R_{\rm out}\) on the right, since
\(R_{\rm all}=R_{\rm out}\prod_b(P_{D,b}/P_{E,b})\).
Its existing separate reading and bound are still required. No
partner row or anchor is inserted for such a factor. The original
four-to-two-sector change, including its finite factors at 2, and
any later bare-star/angular conversion keep their existing costs.

### 9.5. What is paid and the exact remaining estimate

The original native fit calculation pays the first term of (9.13):
the full product \(P_M P_s\) is integral, and the prescribed
metric-denominator allowance is \(\delta_Q\). The source supplies
the comparison identity, the input-gauge implication for actual
comparison-form integrality, the norm bound (9.5), and the reciprocal
height used in (9.16). The source index supplier can pay actual B
integralizers only where its domain, realization and local-module
hypotheses have genuinely been matched. Section 8 does not match
the single-lift comparison output to `B_mu` merely by its uniform
all-good-data quantifier.

What has not been proved for the retained physical family is the
additional joint estimate in (9.13), with the actual four
integralizers and any pairing bill, at the original available
finite-subset budget. In the normalized version, the first literal
unavailable implication is that K_0 satisfies the comparison input
gauge, or that its failure is compensated by the other integralizer
and native coefficient determinants within that budget. An explicit
algebraic right inverse in (9.3) is not that implication. The
stronger sufficient assertion \(\eta\ge1\) would remove this
additional cost when the pairing bill is zero, but it is not needed
and is not supplied: the actual joint inequality can use native
same-prime divisibility credits.

There is a useful check on normalizing C. If one starts with K and
then replaces it by \(K C^{-1}\), the same actual integral output
forms use
\(W_{X,\jmath}'=C W_{X,\jmath}\) and its conjugate-place
counterpart. Consequently

\[
 c_C'=1,\qquad
 \eta_{\vartheta,\jmath}'=|\jmath(c_C)|
                              \eta_{\vartheta,\jmath}.
 \tag{9.18}
\]

The factor removed from the baseline is thus present in the finite
recovery price. When c_C is rational, its complete signed
Archimedean/finite change is exactly accounted for by the product
formula; the required finite-subset allowance still has to be
recomputed from its positive local parts. For general algebraic
normalization the corresponding embeddings and norm must be kept.
One cannot keep the improved baseline and silently reuse the old
integralizers.

Finally, paired integrality itself gives
\(|\jmath(\overline{\det\Gamma}\det\Gamma)|\eta
\le e^{b_p}\). This supplies a lower bound on the needed content
loss when the comparison scalar has a pole, not the upper bound
on that loss required by (9.13). It does not prove universal
cancellation of the source gain: the actual native coefficient
divisibility can still pay part or all of that loss. Thus this route
avoids the projected short-module membership requirement and
retains a potential source gain, while leaving a precise joint
finite-budget assertion to prove for the actual original family.

### 9.6. A source-only price cannot leave a free negative gain

There is an exact limitation on estimating the new costs separately
from the native coefficients. It does not rule out the joint
same-prime estimate (9.13).

**Proposition.** Keep the actual B,X,C of section 9, with C invertible
and the concrete baseline \(\gamma_o=1\). Assume:

1. \(\lvert\sigma(\overline{\det C}\det C)\rvert
   \le e^{\alpha_C}\) for every required complex automorphism.
2. At every required prime and pair of embeddings there are actual
   B and X integralizers as in (9.10)--(9.11), with the qualification
   hypotheses of the chosen pairing bound. Their cross-pairing
   determinant has norm at most \(e^{b_p}\).
3. A bound independent of the native amplitudes pays their recovery
   content: \(-\log\eta_{\vartheta,\jmath}\le2e_{B,p}\),
   with \(\sum_{p\in U}e_{B,p}\le\tau\) and
   \(\sum_{p\in U}b_p\le B_{\rm pair}\) for every finite U.
4. The actual source family satisfies
   \(\operatorname{HeightLe}(g_\gamma,
      |\gamma_\vartheta/\gamma_o|^{-2})\).

Then

\[
 \boxed{\alpha_C+2\tau+B_{\rm pair}+d g_\gamma\ge0.}
 \tag{9.19}
\]

**Proof.** Apply the same paired determinant argument to the auxiliary
source frame
\(\operatorname{diag}(B,BM^{-1}\Gamma)\), taking identity
amplitudes and metrics and complement exponent zero. This is an
auxiliary source calculation, not a change to the measured native
family. Its Gram determinant is
\(\overline{\det C}\det C\,|\gamma_\vartheta|^{2d}\),
and its paired recovery product is precisely eta. The assumptions
therefore give

\[
 \operatorname{HeightLe}(\alpha_C+2\tau+B_{\rm pair},
                         |\gamma_\vartheta/\gamma_o|^{2d}).
\]

Multiply by the d-th power of assumption 4. The resulting family is
the constant 1. `HeightLe.nonneg` proves (9.19). The proof also
works for a joint block population with the corresponding source
height sum. It does not assume that a place-dependent integralizer
preserves the Archimedean metric.

In particular, if K is an actual integral table frame at all the
required places, the comparison-form contract permits
\(W_{X,\jmath}=I\). One still pays C's baseline price and the
actual B-integralizers. Paying these by a standalone source bound
and then multiplying by the reciprocal gamma height cannot produce
a net negative additional allowance. A useful improvement must
instead exploit (9.13) before separating its native and source
terms. For nonnegative local source loss t and negative native
term a, the saving between the separated and joint positive parts
is exactly
\(a_++t-(a+t)_+=\min(-a,t)\). This is where actual native
prime-power divisibility could pay a source loss. Matching those
terms requires information about their locations and sizes, not
only separate global upper bounds.

**Sanity check, not a counterexample to the arithmetic family.**
Take a prime p and integers \(a,m\ge0\). In one-dimensional
standard Hermitian spaces set Y=K=1, \(gl_\vartheta=1\),
\(A=C=p^a\), and \(B_o=p^a\). At the selected prime use
\(B_\vartheta=p^{a-m}\), \(\gamma_\vartheta=p^{-m}\);
at other primes use the baseline values and gamma=1. These satisfy
the comparison identity with integral K and comparison output.
The exact baseline price is \(\alpha_C=2a\log p\). The minimal
B-integralizer at p is \(p^{(m-a)_+}\), so
\(\tau=(m-a)_+\log p\), with no pairing bill. The inverse gamma
family has the explicit height bound \(g_\gamma=-2m\log p\).
Thus

\[
 \alpha_C+2\tau+g_\gamma
       =2(a-m)_+\log p\ge0.                         \tag{9.20}
\]

If a fixed unsigned coefficient \(P_M=p^s\) is added in this
scalar model, its native local divisibility pays the whole source
loss at zero extra finite allowance only when
\(s\ge(m-a)_+\). Its retained Archimedean contribution then
gives \(2(s+a-m)\log p\ge0\). Dropping P_M would hide the
cost which bought that local credit. This example verifies the
normalization accounting; it is not evidence that the actual
calibrated family has no better joint estimate.

## 10. The literal prime-by-prime arithmetic dictionary

This section compares the actual source jet bounds with the native
depths, rather than identifying their scalar conclusions. It finds
an exact capacity-shaped term in the source top ask and an explicit
remaining determinant-content condition. It does not change the
source-backed scalar estimate already proved in recovery section 19.

The source references below are to `lsernau/grh-lean` at
`72fead102f663d5c7a407964a13dc0cf9d977207`, under
`grh-compact/src/`. Source parameters are distinguished from the
native variable X and its integer calibration.

### 10.1. Top ask and forcedPart are different explicit sums

Let T be the source's `D.thick`, let
\(g_{p,e}=D.\mathrm{placeOfInt}(-p^e)\), and put
\(\omega_p=(1-\chi_K(p))/2\). An exponent is live when
\(e>0\) and either e is odd or p is the ramified prime d.
`New/Data/AdmissibleData.lean::nominalWeight` has exactly two values:

\[
 w(\sigma)=\begin{cases}a/x,&\sigma\in T,\\
                         a/x_1,&\sigma\notin T.
          \end{cases}
\]

Consequently `New/Curve/LiveSum.lean::localAsk` gives the following
literal decomposition of the top ask:

\[
 \operatorname{ask}_p(a,\tau)=\omega_p\sum_{e\ \rm live}
 \left[
  \mathbf1_{g_{p,e}\tau\in T}\frac a x(x/p^e-1)_+
 +\mathbf1_{g_{p,e}\tau\notin T}\frac a{x_1}(x_1/p^e-1)_+
 \right].                                             \tag{10.1}
\]

For an inert prime, a top whose first partner is thick, and the
scale identification X=x, the e=1 summand satisfies

\[
 \left\lfloor\frac{cX}{a}\,
          \frac a x(x/p-1)\right\rfloor
      =\lfloor cX/p\rfloor-c=d_p.                     \tag{10.2}
\]

Here c is the native integer scale and p<=X. This is an actual
capacity match, conditional on the stated scale and partner match.
For ramified primes the factor omega is 1/2; for split primes it is
zero. The other source summands in (10.1) remain present. In
particular p>=sqrt(x) does not eliminate thin-partner terms with
\(p^e<x_1\). Summing over tops retains the actual counts of thick
and thin partners, not one copy of every prime by declaration.

The forced part uses y=w(sigma), rather than y=a. Since x<=x_1,
only a thick-to-thin transition can contribute. If

\[
 N_{p,e}=\#\{\sigma\in T:g_{p,e}\sigma\notin T\},
 \qquad X_F=x_1/x,
\]

the same definitions give exactly

\[
 F(p)=\mathrm{forcedPart}(p)
   =\omega_p\frac a{x_1}
        \sum_{e\ \rm live}N_{p,e}(X_F/p^e-1)_+.
 \tag{10.3}
\]

For p>=sqrt(X_F), only e=1 can contribute. Matching this term to
the native d_p would require the different scale identification
X=X_F and would still retain N_{p,1} and a/x_1. It must not be
substituted for the top-ask match (10.2). `Data.scale` additionally requires
\(10^6\log x\le\log x_1\), hence
\(X_F\ge x^{999999}\). These two source scales cannot both
be identified with the same native X. This does not prohibit a
construction using both scales with their actual costs.

The source chain asks
`LiveSum.lean::gain` for

\[
 m_{\rm src}\left(
       \sum_{\tau\in\mathrm{tops}}\operatorname{ask}_p(a,\tau)
                         +k_{\rm src}F(p)\right);
\]

both source multiplicities remain. Identifying the corresponding
native incidence population is a further requirement.

There is also an exact factorial description of the source direction
cost. Put \(n_H=b_1+h_2\), \(n_L=b_2+h_2\),
\(t_T=|T|\), and f=|Phi|. The definitions `w`, `jetSize`,
`dirCost`, and `New/Columns/SizeEstimates.lean::primeSum_eq_sum_localAsk`
give

\[
 \begin{split}
 \mathrm{dirCost}
 &=\log[(n_H!)^{t_T}(n_L!)^{f-t_T}]
    -[t_Tn_H+(f-t_T)n_L]\log(\Omega/g)\\
 &\hspace{12mm}-2\sum_{p<x_1}F(p)\log p .
 \end{split}                                           \tag{10.4}
\]

The sum is over primes; Omega is `P.bigOmega D.s` and
g is `D.gProd`. In particular F(p) is a real threshold bound, not
itself an asserted integer valuation. The period term in (10.4) is
an Archimedean term.

### 10.2. The native calibrated valuation is an address sum

Retain recovery (19.2), with \(m=4\lfloor X/4\rfloor\),
\(n=m/2\), \(c=\lfloor\sqrt X\rfloor\), and
\(b_k=\lfloor cH_m(k)\rfloor\) on n<k<m. Define the actual
integer address weight

\[
 w_m(k)=\begin{cases}
  2c-b_{m-k},&0<k<n,\\
  c,&k=n,\\
  b_k,&n<k<m.
 \end{cases}
\]

Then the literal calibrated integer and its valuation are

\[
 J_{\rm cal}=\prod_{1\le k<m}k^{w_m(k)},\qquad
 h_p=\sum_{e\ge1}\sum_{\substack{r\ge1\\rp^e<m}}w_m(rp^e).
 \tag{10.5}
\]

For every original high prime with m<p^2 this is simply
\(h_p=\sum_{rp<m}w_m(rp)\). The condition holds on the original
sufficiently large high-prime population. The definition of H_m
retains its even/fourfold Mobius-split terms and the fixed
integral calibration; it is not the two-valued source weight.

Write \(s_p=\beta_p-\alpha_p\). With remainders
\(r_D=d_p-6\lfloor d_p/6\rfloor\) and
\(r_H=(h_p-6)_+-6\lfloor(h_p-6)_+/6\rfloor\), both in
\(\{0,\ldots,5\}\), the original definitions give exactly

\[
 6s_p=(h_p-6)_+-d_p+r_D-r_H.                         \tag{10.6}
\]

Thus the part beyond the capacity match is the full address sum
(10.5), together with the displayed rounding and fixed-six terms.
It is not F(p). For example, take X=4p for an odd prime p>4. The
three multiples p,2p,3p have weights summing to 3c, so h_p=d_p=3c
and s_p=-1. If p is split in the source CM field, F(p)=0.
This rules out identifying these individual quantities directly;
it does not rule out a comparison including the other terms of
(10.4).

Equations (10.5)--(10.6) concern the complete original
\(P^*(X)=\{p:\sqrt X\le p,\ p+1\le X\}\). Passing to served
source partners cannot drop the original unserved valuations,
restored pivots, or rank-zero scalar factors. The complete
calibration to G_z includes all proper powers and the real Euler
centering \(-X\log X+(1+\gamma_{\rm Euler})X\), with its
already stated error. That equality of global weighted sums is
not a primewise valuation credit for the finite-subset eta budget.

### 10.3. What the source coefficient witness actually controls

`New/Rows/GluedFormTheta.lean::depth_indicator_jet` fixes degrees
\(w(\sigma)\le n_\sigma\le w(\sigma)+x^{42}\), and constructs
one nonzero t with all conjugates bounded by
\(\exp(fm_{\rm src}b/k_{\rm src})\). For every required prime,
embedding and modulus it then chooses an indicator datum x_0 and
a multi-index alpha of those degrees such that

\[
 p^{-F(p)}\le
 \left|\jmath\left(
 \frac{\kappa_0^{12}}t\prod_\sigma n_\sigma!\,
                         a_{\alpha,x_0}\right)\right|.
 \tag{10.7}
\]

Here a is a coefficient of the actual CM `Space.jetSeries` on
\(\operatorname{Hom}(I_1,I_{12})\), with the stated
`modDatum`, vacuum vector and jet scale. The construction of t
includes
\(g^{24f}\prod_\sigma\mathrm{depthLossInt}(n_\sigma)\),
where `New/Curve/DepthPairs.lean::depthLossInt` is the square of an
ascending factorial of length \(\lceil60b/k_{\rm src}\rceil\).
Those factors are not native Hasse coefficients or free units.

`New/Rows/HeckeValueHeight.lean::heightLe_inv_ratio` transports
(10.7) into a rank-one test pairing. Write N_cl for the actual
number of U(1) classes at `D.chosenLevel`, and z_theta for the
relevant `Pair.trivialLift`. The proof supplies a fixed nonzero V,
\(|\sigma V|\le e^{B_0}\), and actual test forms for which

\[
 |\jmath V|p^{-F(p)}\le
 \left|\jmath\left(
    N_{\rm cl}^{2}
    \frac{\langle\Xi,z_\vartheta\rangle}
         {q_2.\mathrm{ratio}(\vartheta)}\right)\right|.
 \tag{10.8}
\]

V is chosen as a root of the product of the actual untwisted
`intAlgPart` factors and t over the finite tame-character family.
Combining the two conjugate tests with `rank_one_bound` gives the
literal finite inequality used in its height witness:

\[
 \left|\jmath\left(
  V\overline V\,
  \frac{(q_2.\mathrm{ratio}(\vartheta)/\|z_\vartheta\|)^2}
       {N_{\rm cl}^{3}}\right)\right|
       \le e^{\beta_p}p^{2F(p)}.                      \tag{10.9}
\]

The source's further norm and Hecke-factor identities turn this
into the reciprocal height used in section 9. All of V, N_cl,
the factorials, and the period normalization participate. Neither
N_cl nor the source's separate level prime `D.N` is a native
incidence count or a native base prime by definition.

The quantifier and matrix distinctions are concrete. Equation
(10.7) selects one coefficient depending on the prime and embedding;
(10.8) selects one rank-one test. The eta in (9.11) is the
determinant content of a fixed full d-column B/glK frame. Choosing
K from the varying coefficient witness changes C=Y*AK; simply
repeating that coefficient does not prove a nonzero full minor.
The outputs in (10.8) are the rank-one L-value auxiliary forms, not
the full-chain B_mu output or a specified comparisonForm_j table.

### 10.4. The joint inequality after these substitutions

The native gain fit gives a fully explicit finite credit. At its
selected unit root, a layer with owner prime p has
\(v_p(s_i)=\beta_i-\alpha_i\), and

\[
 v_p(M_i s_i)=\max(\alpha_i,\beta_i)+\beta_i-\alpha_i\ge0.
 \tag{10.10}
\]

The other conjugate root can only increase this valuation. For
the original restored-product block of section 9.4, the selected
native credit is therefore

\[
 A_p=\left[r\,v_p(Q)+v_p(\Delta)
       +\sum_{i:p_i=p}
          (\max(\alpha_i,\beta_i)+\beta_i-\alpha_i)\right]\log p.
 \tag{10.11}
\]

In general set
\(A_{p,\jmath}=-\tfrac12\log|
\jmath(\mathcal D_\vartheta(\overline\chi\chi)^k)|\) and
\(T_{p,\jmath}=-\tfrac12\log\eta_{\vartheta,\jmath}\).
After multiplying over the complete actual block population,
(9.13) is precisely

\[
 T_{p,\jmath}-A_{p,\jmath}\le e_p.                  \tag{10.12}
\]

The pairing bill can be added as b_p/2 here, or paid separately,
but not both. Thus the required sharp nonnegative joint allowance
uses the supremum, over the required twists and embeddings at p,
of the positive part of this difference, before summing over p.

The calculations above identify A explicitly and match a genuine
piece of the source top ask to the native capacity. They do not
bound T by those same capacities: (10.7)--(10.9) contain a selected
coefficient and a rank-one ratio, not the determinant of the fixed
comparison table whose integralizers define T. The source
`SizeEstimates.lean::allowedLoss` also budgets nonsplit primes below
x_1 and the separate level prime D.N; its upper allowance alone
does not identify the actual eta losses with the high native
prime-power support. Multiplying the supplied formulas before
taking positive parts therefore leaves T explicitly in (10.12).
A compatible full-minor or actual lattice-image identity would
permit that final substitution. The scalar identities alone do
not establish it, and no impossibility of such an identity is
claimed here.
