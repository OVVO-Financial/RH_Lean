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
Section 11 proves that the common native decoder preserves actual
full-minor contents without an added saturation cost. Section 12 uses
the source's full comparison-operator estimates to derive or bypass
the independent comparison-output integralizer price. That stronger
route still requires the actual single-lift frame cost, the correct
subspace hypotheses, and its own source baseline within the original
native allowances. These are paper deductions, not new Lean receipts.
Section 13 gives a concrete definite-endpoint candidate with a fixed
full input basis and identity B integralizers. Grouping the existing
two-sector population into full source copies removes the smaller-cut
condition when its original row parameter is freely chosen, or the
fixed one-sector rank is divisible by the source rank. The source
parameter inequalities are checked on paper. The actual baseline and
joint finite-place allowance are explicit, but their normalized cost
has not been shown to fit the original native signed bound. Thus this
candidate narrows the remaining task to a quantitative comparison;
it does not complete that comparison or have a native Lean receipt.
Section 14 gives a cheaper comparison-operator witness that eliminates
the B-baseline for the native matrix ratio multiplied by the inverse
source lift-volume ratio. The supplied lift-volume theorem bounds that
same extra factor, so its direction does not remove it. The valid
M-only alternative recovers the native ratio and retains its actual
B-baseline. An explicit HeightLe counterexample proves the limitation
of dividing two upper height bounds; it does not rule out a better
construction.
Sections 15--16 give a sharper explicit endpoint operator allowance
and prove that these particular rationally cleared certificates are
dominated by the sharp native-only certificate, on the same fit
family and with all physical costs retained. This is a comparison
of displayed upper bounds, not a lower bound on actual frame norms
or an impossibility claim for other native constructions.
Section 17 uses the actual algebraic level generator and singleton
trivial-twist datum to reduce the clearing cost further. Its exact
finite and all-conjugate norm accounting is given explicitly.
Section 16.4 shows that the same generic short-input certificate
still prevents these displayed bounds from improving the sharp
native certificate. A smaller actual norm or a new independent
joint arithmetic estimate remains possible and is not ruled out.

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
`NativePairedComparisonGram.lean`. At native commit
`1e5ac8b11a804ba13e17f8a3cf22bbda490f6790`, that file passed fresh
warnings-fatal compilation, the complete type-and-proof dependency
audit, and independent `leanchecker --fresh` replay in
[run 47026845809](https://github.com/OVVO-Financial/RH_Lean/actions/runs/47026845809).
That file also proves the projected cross-pairing
identity. It retains the supplied ambient Hermitian metric as an
explicit parameter and assumes the original source Gram is
nonsingular. The source-contract instantiation and
finite-place arguments below remain paper proofs with their stated
hypotheses. They are not assertions that a complex source frame has
the original real `coDiv` entrywise metric. Equality of complete
determinants does not assert an isometry of frames.

The paper scalar bridge does not require realifying the auxiliary
source columns. For an original real native matrix X, its complex
cast has Gram equal to the cast of `WheelNNS.coDiv X`; taking the
determinant commutes with that cast. The existing
`NativeSignSchurHandoff.observations_det` and
`TrueZeroSchur.augmented_gram`/`augmented_det` provide the original
real determinant factors used in (9.6). The source comparison below
concerns that same scalar through a different auxiliary complex
frame. Its complete typed source/coDiv instantiation has not been
compiled. Taking real parts of a Hermitian Gram would generally
change its determinant, while adjoining imaginary columns would
change the retained rank; neither step is used here.
This real coDiv identification uses the actual real native amplitude
matrices and their complex casts, including the reality statement of
the specified positive fit. For arbitrary complex fitted amplitudes,
(9.6) is a physical Hermitian determinant and does not by itself
identify a real coDiv frame.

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
any value of \(b_p\), including zero, can instead be used in the
same determinant argument with that explicit right side. The checked
`SourcePairedOneDeterminant.one_determinant_paired` interface assumes
entrywise pairing integrality for its paired sets. A bound on the
full determinant does not imply that entrywise hypothesis even when
\(b_p=0\). Unless entrywise integrality is separately proved, this
use of `DenominatorLe` is a paper determinant-bound variant of that
argument, not a literal instantiation of the checked interface.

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

Section 12 supplies a different full-minor bound from the source's
Fock-dual family and the actual same-cut `DenominatorLe` hypothesis,
and a compressed-operator comparison that uses only B integralizers.
Thus (10.7)--(10.9) are not the limit of the available source input.
The stronger route retains the actual B price, subspace and baseline
conditions; it has not proved their fit to the original native budget.

## 11. The common integral decoder preserves the exact minor-content price

The common boundary decoder supplies a precise local arithmetic fact for
the full anchored family. Its integral section is primitive at every
prime, and pulling an actual source coordinate table back to the shared
address space preserves its top determinantal ideal exactly. Thus this
realization introduces no additional saturation price. It also does not
remove a price already present in the source table.

This section is a paper proposition about determinantal ideals. Its
native input is the identity `decoder_common_section` in
`NativeSharedBoundaryQuotient.lean`; it does not assert that the
determinantal-ideal statements below have been formalized in Lean.

### 11.1. Local setting and the exact integral splitting

Fix one required prime and embedding. Let K be the resulting
characteristic-zero valued field, with a non-Archimedean absolute value, and let
\(O=\{z\in K:|z|\le1\}\) be its valuation ring. The integer
matrices below map into O. No discrete valuation, DVR, module length,
or common global number field is assumed.

Take finite dimensions d and n, and matrices

\[
 L\in M_{d,n}(O),\qquad S\in M_{n,d}(O),\qquad LS=I_d.
 \tag{11.1}
\]

For the actual native block, d=r+1, the rows of S are the shared
positive prefix `Prefix floor(h 0)`, and

\[
 L=\mathrm{decoder}(h,v_0),\qquad
 S=S_v=\mathrm{layerSection}(h,v).
\]

Here v_0 and v are any of the original admissible widths. The section
S_v consists of the original layer indicators, their actual integral
Hasse translates, and zero insertion at their original integer
addresses. Equation (11.1) is `decoder_common_section`. Enumerating
the finite prefix as Fin n only permutes rows and does not change
any assertion below.

The splitting gives both

\[
 Sx\in O^n\quad\Longleftrightarrow\quad x\in O^d
 \quad(x\in K^d),\qquad L(O^n)=O^d.                    \tag{11.2}
\]

Indeed the forward implication applies the integral L, and the
reverse implication applies the integral S. Surjectivity follows
from LS=I. In particular S and L have rank d and n>=d. This is an
integral statement on the native coordinates; it does not assert
that a map from those coordinates into source forms is integral.

### 11.2. Determinantal ideals and minor norms

For a finite matrix M over K, let \(\mathfrak I_d(M)\) be the
O-submodule of K generated by all its d by d minors, allowing both
row and column selections. This is a finitely generated fractional
ideal when it is nonzero. Define

\[
 \Pi_d(M)=\max_{I,J}|\det M_{I,J}|,
\]

with value zero if there are no such minors. When d=0 the empty
minor has determinant one, so the ideal is O and the content is one.
For a full-column-rank m by d matrix, \(\Pi_d\) is the usual
maximum over its full-size row minors. Logs and inverse contents
below are used only when the indicated rank is d.

**Primitivity of the native section and decoder.** Equation (11.1)
implies

\[
 \mathfrak I_d(L)=\mathfrak I_d(S)=O,
 \qquad \Pi_d(L)=\Pi_d(S)=1.                           \tag{11.3}
\]

All minors have norm at most one by integrality. Cauchy--Binet gives

\[
 1=\det(LS)=\sum_{|J|=d}\det(L_{[:,J]})\det(S_{[J,:]}).
\]

This places 1 in each of the two determinantal ideals. By the
non-Archimedean triangle inequality, at least one summand has norm
one; its two factors then each have norm one. The selected minor
may depend on the prime and the width. This does not assert that
one fixed integer minor is +1 or -1 at every place.

**Exact preservation under the common pullback.** For every
\(Z\in M_{m,d}(K)\), put \(F=ZL\in M_{m,n}(K)\). Then

\[
 \boxed{\mathfrak I_d(ZL)=\mathfrak I_d(Z),\qquad
                    \Pi_d(ZL)=\Pi_d(Z).}             \tag{11.4}
\]

One proof is two-sided Cauchy--Binet: integrality of L gives the
inclusion from left to right; the identity \(Z=(ZL)S\) and
integrality of S give the reverse inclusion. Equivalently, each
d-minor of ZL is \(\det Z_I\det L_J\), so its ideal is
\(\mathfrak I_d(Z)\mathfrak I_d(L)=\mathfrak I_d(Z)\).
The same two inequalities for maximal minor norms prove the
norm equality directly, including the rank-deficient case.

There is also an exact equality of generated output modules:

\[
                      ZL(O^n)=Z(O^d).                \tag{11.5}
\]

Thus adding all shared addresses or repeating admissible widths
does not enlarge this source image module. If Z has rank d, F has
rank d, not n. Its kernel in the larger address domain must not be
counted as additional source rank.

### 11.3. Actual coordinate gauges and what the price measures

To apply (11.4) to source forms, Z must be their actual finite
adjusted coordinate table at the chosen place. In particular,
output integrality must mean

\[
                 \text{the output for }z\text{ is integral}
                  \quad\Longleftrightarrow\quad Zz\in O^m.
 \tag{11.6}
\]

This includes the original class representatives, Weyl gauges,
and any required coefficient normalizations. The same coordinate
map must be used on the source forms and on their combinations, so
that the table of their common pullback is ZL. A K-linear adjusted
coordinate map has this property; a semilinear convention must
carry its corresponding coefficient conjugation explicitly.
The native matrices L and S are integer matrices, so they are
fixed under that conjugation. Bare unadjusted form values cannot
replace the table required by (11.6).

For full-column-rank Z, its saturated coefficient preimage is

\[
                  \Lambda_Z=\{z\in K^d:Zz\in O^m\}.
\]

Choose a row minor C=Z_I attaining \(\Pi_d(Z)>0\). Replacement
row minors and Cramer's rule show that \(ZC^{-1}\) is integral.
Conversely, if Zz is integral, its selected coordinates Cz are
integral. Consequently

\[
 \Lambda_Z=C^{-1}O^d,\qquad
                  |\det C^{-1}|=\Pi_d(Z)^{-1}.       \tag{11.7}
\]

This supplies the exact determinant price of an output-integral
basis at this place, without a discreteness assumption. It does
not bound that price by the original allowance. It also does not
require the basis-change matrix \(C^{-1}\) itself to have entries
in O. Any qualified-test condition must separately be preserved
under these combinations; (11.7) itself proves output integrality.
If the application requires the stronger coefficient-integral
`IndexLe` witness, that additional condition must be proved.
For example, Z=diag(p,p^(-1)) has top content one, while its
saturated normalizer diag(p^(-1),p) is not coefficient-integral.

There is no converse from native coordinate integrality to source
integrality without using the source table. With F=ZL one has
FS=Z, so integrality of F(Sx) means Zx is integral, rather than
merely that x is integral. The native splitting in (11.2) cannot
replace (11.6). Likewise, (11.4) concerns rank-d minors of the
rank-d map F; it does not give an invertible n-column output frame.

### 11.4. Full anchored amplitudes and the original metric

Let \(A\in M_d(K)\) be an actual full anchored coefficient
matrix. For every Z with d columns, the full-column minors satisfy

\[
 \begin{split}
 \mathfrak I_d(SA)&=\det(A)O,&
                  \Pi_d(SA)&=|\det A|,\\
 \mathfrak I_d(ZA)&=\det(A)\mathfrak I_d(Z),&
                  \Pi_d(ZA)&=|\det A|\Pi_d(Z),\\
                       F(SA)&=ZA.&&
 \end{split}                                           \tag{11.8}
\]

These follow by taking determinants of each row submatrix. They
hold as ideal identities even for singular A; the full-rank
application assumes det A is nonzero. More generally, for a
d by t coefficient matrix A, the identity is
\(\mathfrak I_d(ZA)=\mathfrak I_d(Z)\mathfrak I_d(A)\).
It yields a nonzero rank-d reading only when A has rank d. A
bare star with d-1 columns does not satisfy that qualification;
one cannot discard its original anchor and retain (11.8) as a
rank-d statement.

On the two existing sectors use \(\mathcal S=S\oplus S\) and
\(\mathcal L=L\oplus L\). They satisfy the same integral
splitting in dimension 2d. For the literal four-channel anchored
coefficient matrix

\[
 C_D=\frac12
 \begin{pmatrix}A_M+A_D&A_M-A_D\\A_M-A_D&A_M+A_D\end{pmatrix},
\]

the fixed change of sectors gives
\(\det C_D=\det A_M\det A_D\), without a commutation
assumption. Hence

\[
 \Pi_{2d}(\mathcal S C_D)=|\det A_M\det A_D|.
 \tag{11.9}
\]

For the original all-ones anchors these determinants are their
actual omit-one sums Q_M and Q_D. For the already specified
restored-product instance they are the corresponding P_M and P_D,
with its stated anchor scales retained. They are different
instances, not interchangeable determinant assignments. The
unsigned factor remains in both cases.

When the original odd-prime amplitudes make A_M and A_D congruent
modulo 2, C_D is integral, including at 2. Otherwise its rational
halves cannot be declared integral there. If the already recorded
source-image fallback uses \(\lambda C_D\), its determinant
factor is \(\lambda^{2d}\), and both its finite and
Archimedean costs remain as previously charged. Equation (11.9)
by itself is a top-minor statement and does not certify entrywise
integrality of an arbitrary rational C_D.

Primitivity does not set the counting Gram to the identity. Put
\(H=S^*S\), \(\Delta=\det H>0\), using the actual original
counting metric, or use the stated common fixed base metric in this
definition. The separately displayed sector scalars q_+,q_- are
not included in H a second time. The complete two-sector Gram determinant
is still

\[
 \mathcal D_\vartheta=(q_+q_-)^d\Delta^2
             |\det A_M\det A_\vartheta|^2.           \tag{11.10}
\]

The integral splitting leaves Delta in this formula. For example,
the primitive column S=(1,1)^T with L=(1,0) has counting Gram 2.
There is no conflict with \(\Pi_1(S)=1\).

If metric scalars are realized as actual coordinate factors
\(\sqrt{q_+}\) and \(\sqrt{q_-}\), include them in the local
field or its algebraic extension. Their top-minor factor for the
two sectors is
\(|q_+q_-|^{d/2}\), while their Gram-determinant factor is
\((q_+q_-)^d\). More generally multiplying any d-column frame
by a scalar u multiplies its content by \(|u|^d\). This records
metric scaling explicitly; it does not confuse a fixed physical
metric with the source integrality gauge.

### 11.5. Consequence for the actual paired cost T_p

Assume the B and X frames in section 9 have their actual full-rank
adjusted coordinate tables at the two conjugate places. Apply
(11.4) separately to all four tables. Define the saturated paired
normalizer determinant by

\[
 \eta_{\rm sat}^{-1}
  =\Pi_d(Z_{B,\jmath})\Pi_d(Z_{X,\jmath})
      \Pi_d(Z_{B,\jmath^c})\Pi_d(Z_{X,\jmath^c}),
\]

Replacing each table by its pullback through the native common
decoder leaves this product exactly unchanged. If the saturated
normalizers from (11.7) satisfy every additional qualification of
the actual pairing contract, they may be chosen in section 9 and
then \(\eta=\eta_{\rm sat}\). Without that qualification, this
equality is not asserted. Indeed every output-integral square
normalizer W satisfies \(|\det W|\le\Pi_d(Z)^{-1}\), since
all minors of ZW are integral. Thus arbitrary admissible
normalizers give only \(\eta\le\eta_{\rm sat}\) and
\(T_{p,\jmath}\ge-\tfrac12\log\eta_{\rm sat}\).

Every existing admissible normalization can still be transported
through S with exactly the same source outputs, by FSW=ZW.
Consequently the native address realization introduces no
additional output-integrality surcharge for that normalization;
it does not improve its original determinant allowance. The
anchored amplitudes contribute precisely the known
determinant factors in (11.8)--(11.10). Their joint native credit
is the A_p already computed in section 10.

For the complete original population take direct sums of the
actual split native sections and multiply the amplitude and
source-content factors before taking positive local parts. All
existing incidence multiplicities, anchors, four-sector factors,
and metric scalars remain. Direct sums here are only across blocks
or sectors already independent in the original family. Different
widths sharing one prefix stay in that same address space and do
not acquire independent summands. Original unserved or rank-zero scalar
ledger factors that lie outside those matrices remain outside;
this proposition adds no rows to represent them.

The constructive conclusion is therefore exact: the native shared
decoder transports the source saturation problem without inflating
it. It does not prove the affordability of its original source
content. To complete (10.12) one still needs quantitative control
of those actual B/glK tables at the required places, or a compatible
integral-image statement supplying that control. The particular
projected matching equation Gamma W=MF is not required by this
route. Nor does the splitting supply the missing identification
between the source full-chain short-row realization and the
single-lift comparison domain. These are specific remaining
arithmetic attachments, not an assertion that a native completion
is impossible or that its scalar estimate is missing.

## 12. A full-table denominator bound and a comparison using only the B integralizers

The independent X-integralizer price can be removed from the sufficient
comparison route. There are two precise statements behind this improvement.
First, the source's full determinant denominator theorem bounds all full-size
minors of the actual adjoint table K=A*Y once the B-columns have been made
integral. Second, its compressed-operator theorem permits a direct height
comparison using only the B-integralizers. The remaining inputs are the
actual B content relative to the native prime credits, the denominator and
testedness hypotheses on the actual cut, and an independently bounded
baseline in the actual source metric. None is replaced by the previously
proved native scalar estimate.

These are paper deductions from the pinned source, not additional submitted
Lean declarations. Source links in this section refer to
`lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`:

- [ComparisonForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean),
  especially `exists_comparison_forms` and
  `comparisonForm_mem_integralForms`.
- [LiftVolumeHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean),
  especially `compressedGramOp`, `norm_det_compressedGramOp_padic_le`,
  and `norm_det_compressedGramOp_arch_le`.
- [FitTwists.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean),
  for the exact `IsTested`, `DenominatorLe`, and `IsFitFamily` quantifiers.
- [Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean),
  for the fixed-witness definition of `HeightLe` and its multiplication rule.

### 12.1. One fixed full-rank adjoint comparison table

Write T for the source table space, U for the good-form domain of one
actual source lift, and V_theta for its output space. All adjoints and
Grams below use their actual source inner products, including the class
and Weyl metrics. Keep the source maps

\[
 u_\theta:U\longrightarrow V_\theta,\qquad
 gl_\theta:T\longrightarrow V_\theta,\qquad
 u_\theta^*gl_\theta=\gamma_\theta A,
\]

where A is surjective, u_theta is injective, gamma_theta is nonzero,
and the concrete source normalization has gamma_1=1. Fix the proposed
injective d-column Y in U, with d>0 for the nonempty block considered here,
and put

\[
 K=A^*Y,\qquad C_0=Y^*AA^*Y=K^*K,\qquad
 B_\theta=u_\theta Y,\qquad X_\theta=gl_\theta K,
 \qquad M_\theta=B_\theta^*B_\theta.                 \tag{12.1}
\]

Surjectivity of A makes A* injective. Thus K has rank d, C_0 is positive
definite, and B_theta has rank d. Moreover

\[
 gl_\theta^*B_\theta=\overline{\gamma_\theta}K,
 \qquad B_\theta^*X_\theta=\gamma_\theta C_0.        \tag{12.2}
\]

Consequently X_theta also has rank d. This gives one fixed table K for
every twist; it is not a collection of independently selected rank-one
coefficient witnesses. It neither makes K integral nor bounds C_0.
Algebraicity of the fixed maps and their adjusted finite coordinate tables
must be established wherever a common number-field lattice is used below.

### 12.2. The full Fock-dual family bounds the full table minors

Fix p and an embedding jmath above p, and an actual twist theta prime to p.
Set h=smallHookNumber>0 for the actual admissible Weyl weight of this source
lift. This is the positive integer hook number; the source explicitly uses
`hookNumber_pos` in the comparison-form norm proof. All divisions by h
below use that nonvanishing fact. The proof of
`norm_det_compressedGramOp_padic_le` constructs, using
`exists_mul_mem_integralAbove` at every small class representative, a finite
full Fock-dual table family f_a and a linear coordinate map Psi_p on T.
Its displayed identity is

\[
 \langle f_a,\zeta\rangle=h\,\Psi_p(\zeta)_a,
 \qquad
 \Psi_p(\zeta)_a=
 \overline{\operatorname{weightRep}(\delta_{a_1.2})
                         (\overline{\zeta_{a_1}})_{a_2}}.
                                                               \tag{12.3}
\]

Here the source's weight, zero determinant exponent, class representative,
and coordinate indices are retained. Psi_p is the adjusted table coordinate
map, not the unadjusted vector of entries. The full coordinate family is
injective. Its relation to the source gauges is exactly the one used in
that proof: the inequalities |jmath Psi_p(zeta)_a|<=1 for all a imply the
conjugate Weyl-gauge hypothesis for `gl_theta zeta` to be integral at jmath.
The conjugation in (12.3) is necessary: the source input gauge evaluates
star(zeta) at jmath composed with conjugation.

The same proof shows that each gl_theta f_a is integral at **every**
embedding above p. This uses the integral Fock pairing matrix and the
actual adjusted class representatives. The table family can be fixed for
p before theta; the comparison-form integrality contract applies to every
theta prime to p.

Let L_theta=range(B_theta), so dim L_theta=d. Suppose the actual
`DenominatorLe(jmath, L_theta, beta_{p,jmath})` is available, and let W_B be
nonsingular with B_theta W_B integral at the selected place jmath. No
all-place hypothesis on this second family is needed. Every column of
B_theta W_B belongs to L_theta, so it is automatically `IsTested` relative
to L_theta-perp: every test subspace in that definition is contained in
L_theta-perp.

For every selection rho of d distinct rows of Psi_p, apply DenominatorLe
with first family gl_theta f_{rho(a)} and second family B_theta W_B.
The first family has the required all-place integrality, and projection
onto L_theta does not change the second family. By (12.2)--(12.3), its
pairing matrix is

\[
 h\overline{\gamma_\theta}
                  (\Psi_p K W_B)_\rho.
\]

Define Pi_{p,jmath}(K) to be the maximum jmath-adic absolute value of the
d-row minors of Psi_p K. It is positive, since K and Psi_p are injective.
DenominatorLe therefore proves the genuine full-minor inequality

\[
 \boxed{
 |\jmath(h\overline{\gamma_\theta})|^d
      \Pi_{p,\jmath}(K W_B)
       \le \exp(d r_{\rm src}\beta_{p,\jmath}).}
                                                               \tag{12.4}
\]

Right multiplication gives the exact identity
Pi_{p,jmath}(K W_B)=Pi_{p,jmath}(K)|jmath det W_B|. No claim about a
single nonzero coefficient has been substituted for a determinant.

There is an explicit integralizer. Choose a d-row minor C_p of Psi_p K W_B
attaining its maximum and put Z=C_p^{-1}. By the replacement-row form of
Cramer's rule, all entries of Psi_p K W_B Z have absolute value at most one.
Thus, with W_X=W_B Z, the actual comparison output X_theta W_X is integral
at jmath, and

\[
 \begin{split}
 |\jmath\det W_X|
  &=|\jmath\det W_B|\,\Pi_{p,\jmath}(K W_B)^{-1}\\
  &\ge |\jmath\det W_B|
       |\jmath(h\overline{\gamma_\theta})|^d
            e^{-d r_{\rm src}\beta_{p,\jmath}}.      \tag{12.5}
 \end{split}
\]

The recombining matrices need not have integral entries; the assertion is
integrality of the actual output. This local construction needs no DVR
module length and no global integer-span claim.

If the same denominator hypothesis is also supplied at jmath^c for this
**same** theta, write

\[
 \rho_B=|\jmath\det W_{B,\jmath}|
            |\jmath^c\det W_{B,\jmath^c}|.
\]

The two applications of (12.5) give the section-9 recovery content bound

\[
 \eta\ge \rho_B^2
       |\jmath(h^2\overline\gamma_\theta\gamma_\theta)|^d
       e^{-d r_{\rm src}(\beta_{p,\jmath}+
                              \beta_{p,\jmath^c})}.          \tag{12.6}
\]

The fixed gamma, hook, and B-content terms remain. Source `IsFitFamily`
does not by itself supply the additional conjugate-place denominator
claim for the same theta: it may choose a different twist at the conjugate
identification. When only one selected-place bound is available, (12.4)
and (12.5) remain valid there; (12.6) must not be asserted without its second
instance.

**Exact cut qualification.** Compact DenominatorLe bounds determinants
whose size is exactly the dimension of its stated subspace. Its full
good-lift-range instance cannot directly be used for d-row minors when
d is smaller. This would require the actual smaller-cut supplier or a
completion with its determinant cost proved. Containment of B in the full
range is not sufficient: a full determinant bound need not bound smaller
minors. For example the positive metric diag(p^{-m},p^m) on the integral
two-dimensional coordinate lattice has full determinant one, while its
first one-dimensional pairing has norm p^m. This diagnoses the proposed
deduction from that contract, not the actual NNS arithmetic family.

Applying a later paired denominator estimate to X additionally requires
its actual testedness on the chosen cut, or a valid class-based pairing
bill. It does not follow from the minor argument, whose second family was
B. Also, a full determinant pairing bound, even with zero bill, is not the
entrywise paired-integrality hypothesis of the literal
`one_determinant_paired` theorem. That distinction remains necessary if
the section-9 route is used.

### 12.3. The compressed-operator route needs no X integralizer

There is a shorter direct height comparison. Keep (12.1), and on
L_theta=range(B_theta) define the actual source endomorphism

\[
 T_\theta=h\,P_{L_\theta}gl_\theta gl_\theta^*|_{L_\theta}.
                                                               \tag{12.7}
\]

In the B_theta basis its matrix is
h |gamma_theta|^2 M_theta^{-1} C_0. Hence

\[
 \boxed{\det M_\theta\det T_\theta
    =h^d|\gamma_\theta|^{2d}\det C_0.}               \tag{12.8}
\]

This contains one power of det C_0. The section-9 paired Gram with
X_theta=gl_theta A*Y instead contains (det C_0)^2. Those are different
determinants and must not be interchanged.

The source p-adic theorem applies to (12.7) if:

1. gl_theta* is injective on L_theta;
2. gl_theta gl_theta* z is `IsTested` relative to L_theta-perp for every
   z in L_theta;
3. comparison-form integrality holds for the actual conjugate table gauges;
4. the actual d-dimensional cut has the stated DenominatorLe instance.

The first condition follows here from (12.2), injectivity of A* and Y,
and gamma_theta nonzero. The third is the supplied source comparison-form
contract. The second and fourth are supplied by the original full-range
construction when L_theta is that entire range; they are additional
requirements for a proper cut. In particular, one must not deduce smaller-
cut testedness merely from invariance under AA*: the pulled-back lift
metric u_theta* u_theta participates in projecting onto that cut.

At its actual hypotheses the source proves

\[
 \log|\jmath\det T_\theta|
                \le d r_{\rm src}\beta_{p,\jmath}.    \tag{12.9}
\]

Next choose actual B-integralizers at the conjugate pair and let rho_B be
as above. A valid bound b_{B,p,jmath} for the determinant of their actual
cross pairing gives

\[
 \log|\jmath\det M_\theta|
       \le b_{B,p,\jmath}-\log\rho_B.                \tag{12.10}
\]

This bill must include the actual class/Weyl normalization. It can be a
proved class-based bill. Alternatively, a single B-normalizer W_{B,p}
whose actual output is integral at **all** embeddings above p permits
DenominatorLe itself to prove (12.10) with
b_{B,p,jmath}=d r_src beta_{p,jmath}: use B W_{B,p} as both families.
The second family is tested because it lies in L_theta, while the first
satisfies the separate all-place condition. In this case

\[
 \rho_B=|\jmath\det W_{B,p}|
               |\jmath^c\det W_{B,p}|.              \tag{12.11}
\]

Recovery section 16.2 supplies such simultaneous saturation without an
extra determinant surcharge when the actual full-rank adjusted output
tables lie in a common conjugation-stable finite number field, and their
local gauge descriptions at all places above p describe the output
integrality required at every complex embedding above p. Start with
maximal-minor local normalizers in that field, not an arbitrary complex
single-place normalizer. The CRT construction preserves each local optimal
minor content while making the same output frame integral at all those
places. Those hypotheses must be checked for the actual B-family. This
does not transfer the full-chain B_mu index theorem to a single lift,
bound the B minor contents, or assert an Archimedean bound for the local
normalizer.

(12.9)--(12.11) use the source denominator estimate only at
the selected fitting embedding for the same theta. Unlike (12.6), they
do not require a second fit for that theta at the conjugate embedding:
the first family is already integral at all embeddings. Charge either
the valid class-based bill or this denominator bill, not both.

### 12.4. Exact remaining joint inequality and the correct baseline

Keep the original complete native determinants D_theta, baseline D_o,
complement exponent k, and complementary scalar chi. The native and source
fits must be realized on the same actual index family; their parameters
and multiplicities are not identified merely by notation. All factors
used in logarithms and reciprocal height bounds are required to be nonzero;
in particular this applies to D_theta, D_o, and chi. Throughout these
identities |gamma_theta|^2 denotes the complex product
bar(gamma_theta) gamma_theta, to which the stated field embeddings apply.
Define

\[
 F_\theta=(\mathcal D_\theta/\mathcal D_o)
                    |\gamma_\theta|^{2d},\qquad
 H=h^d\mathcal D_o\det C_0.                          \tag{12.12}
\]

Require H to be algebraic and nonzero, fixed before the prime and fitting
embedding, and to have an independently proved all-conjugate bound
|sigma H|<=exp(alpha_H). Such a bound is not the original physical-only
baseline. With gamma_1=1, (12.8) identifies it exactly as

\[
 H=\mathcal D_o\det M_1\det T_1.                    \tag{12.13}
\]

Thus valid all-conjugate bounds alpha_phys, alpha_B, alpha_T for the
three factors give alpha_H<=alpha_phys+alpha_B+alpha_T. The source
Archimedean compressed-operator theorem gives
alpha_T=2d r_src B_0 when its full-good-lift-range hypothesis is met.
For a proper cut one needs a proved extension or a separate all-conjugate
bound. Neither that hypothesis nor the actual B_1 Gram allowance can be
replaced by the physical Hasse norm without a comparison proof. The hook
is already present in T_1 and H; it is not charged a second time.

Let A_{p,jmath} be the exact complete native credit from (10.11)--(10.12),
so -2A_{p,jmath}=log|jmath(D_theta (bar chi chi)^k)|. Equations
(12.8)--(12.12) give the finite estimate

\[
 \log|\jmath(HF_\theta(\overline\chi\chi)^k)|
  \le -2A_{p,\jmath}-\log\rho_B
                  +b_{B,p,\jmath}+d r_{\rm src}\beta_{p,\jmath}.
                                                               \tag{12.14}
\]

Consequently a sufficient uniform nonnegative allowance is

\[
 \boxed{\quad e_p\ge
 \sup_{\text{required fits/embeddings over }p}
 \left(
  -\tfrac12\log\rho_B-A_{p,\jmath}
  +\tfrac12b_{B,p,\jmath}
  +\tfrac12d r_{\rm src}\beta_{p,\jmath}
 \right)_+ .\quad}                                  \tag{12.15}
\]

For the simultaneous all-place B-normalizer and the denominator bill in
(12.11), this simplifies to

\[
 e_p\ge\sup\left(
  -\tfrac12\log\rho_B+d r_{\rm src}\beta_{p,\jmath}
                     -A_{p,\jmath}\right)_+.        \tag{12.16}
\]

If these e_p satisfy the original required finite-subset bound
sum_{p in U} e_p<=delta, the definition of HeightLe applied directly to
the fixed witness H gives

\[
 \operatorname{HeightLe}(\alpha_H+2\delta+k g_\chi,F_\theta),
\]

after multiplying by the proved complementary reciprocal height. Adding
the source d-fold reciprocal gamma height then yields

\[
 \operatorname{HeightLe}(\alpha_H+2\delta+k g_\chi+d g_\gamma,
                         \mathcal D_\theta/\mathcal D_o).
                                                               \tag{12.17}
\]

The literal source definition permits H in C, requires H nonzero, bounds
all complex automorphisms of H, and evaluates H times the family at every
`PrimePadicIso`. It does not require H=1. The algebraicity requirement in
(12.12) is a stated stronger hypothesis for this arithmetic construction,
not something inferred from the formal determinant identity. With the
finite-place allowance 2e_p and alpha_H as above, the required eventual
prime-prefix inequality follows from the stronger finite-subset bound.
Thus the witness has exactly the source's allowed field and normalization.

This direct scalar-height construction uses the full determinant bounds
(12.9)--(12.10), and does not assert entrywise paired integrality or invoke
the literal `one_determinant_paired` interface with an unproved hypothesis.
All valuation notation v=-log|.| already includes log p; no second log p
factor belongs in (12.14)--(12.16).

For the complete original block population, multiply the actual D, C_0,
M, T and normalizer determinants first, add the actual source dimension
and denominator contributions, and only then take the positive part in
(12.15). Preserve the original complement count and any existing
unserved, pivot or rank-zero scalar terms. A direct-sum source construction
does not turn repeated shared-address widths into independent directions.

The remaining quantitative assertion is now about the B minor contents
in rho_B, the actual source denominator bills, and their locations relative
to the explicit native credits A. The independent X table price has been
derived or bypassed, not assumed zero. Establishing that (12.15) fits the
original native allowance, with the baseline and cut qualifications above,
is still required for native completion.

For the specific endpoint and full-copy construction in section 13,
the B normalizers can be chosen to be the identity and full-range
source theorems provide the cut hypotheses. Its explicit source
baseline and joint finite allowance still need the original-budget
comparison. The general assertions in this section do not claim
that this specialization is available for every previously fixed cut.

## 13. A fixed integral full frame at the definite endpoint

This is a proposed paper construction, not a new Lean verification
receipt. It supplies a concrete candidate for the actual single-lift
frame B at the definite endpoint j=m. Its finite-place normalization
is uniform in the twist and the place. Its explicit Archimedean price
is retained below and has not been shown to fit the original native
allowance. In particular, obtaining an integral frame is not yet the
signed cancellation estimate.

All source links in this section use commit
72fead102f663d5c7a407964a13dc0cf9d977207 of lsernau/grh-lean.

### 13.1. The actual endpoint and its lattices

Write R=D.r and n=R+D.t=6R for the source ranks. The file
[GoodIdempotent.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean)
contains the instance that D.spaceW D.m is standard definite.
The proof uses signsW=1 at j=m. Set

\[
 W=W_m,\quad K_W=K(M),\quad
 U=\mathrm{goodForms}(W_m),\quad d_{\rm src}=\dim_{\mathbb C}U .
 \tag{13.1}
\]

Assume \(d_{\rm src}>0\). This is needed both for the nonzero-input
argument below and to use d_src as the original positive row
parameter. The rank-zero case belongs to the existing separate
ledger.

K_W is the original principal level at the chosen places. It is free
by Data.classAut_eq_bot_of_le_chosenLevel in
[ChosenPlaceLevels.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/ChosenPlaceLevels.lean).
That theorem requires K_W to lie in chosenLevel and
\(R\le2D.n(D.m)\). The former is principal-level inclusion;
the latter follows directly from \(D.m\ge1\),
\(D.t=5R\), and \(D.n(D.m)=D.k+D.m(D.t+1)\).
This freeness argument does not use the stronger rank bounds for
the Archimedean kernel estimate below.
Let O_\vartheta=D.auxPair \vartheta m and
V_\vartheta=O_\vartheta.FormV. The actual map is

\[
 u_\vartheta:U\longrightarrow V_\vartheta,\qquad
 u_\vartheta=\mathrm{goodLift}(\vartheta,m).
\]

It is injective by Data.auxLift_injective.

W_m has the same rank as Y_0, but these are not the same given
space, metric, or input lattice. The rows are good forms on Y_0.
[GoodFormTransfer.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodFormTransfer.lean)
proves equality of Hecke traces, determinants and dimensions. It
does not transfer the existing short-row tuple or its integral
lattice to W_m. The construction below chooses a new fixed tuple
directly in U.

At this endpoint colsMinus is zero, so the auxiliary weight
\(\kappa=O_\vartheta.\kappa\) and all the following weights are
independent of \(\vartheta\). The input determinant exponent is
\(e_W=e_b+\kappa(R)\), where \(e_b\) is the weight of
O_\vartheta.b; the target exponent is zero. The rank condition,
FitsRanks and the parameter matching follow from
Data.fitsParams_auxPair and colsMinus=0. Thus the definite
IsLiftWeight contract has precisely these original source and
target weights.

Put

\[
 \ell=\mathrm{boxes}(\kappa,n),\qquad
 N_W=\#\mathrm{WeylIndex}(R,\kappa),\quad
 N_V=\#\mathrm{WeylIndex}(n,\kappa),\quad
 I_W=\mathrm{stdLevelIndex}(K_W).
 \tag{13.2}
\]

I_W is the positive integer principal-level index. The original
parameters supply all three size inequalities used by the
Archimedean estimate in Section 13.5:
\[
 R\le40D.k,\qquad n\le40D.k,\qquad \ell\le D.gProd.
 \tag{13.2a}
\]
Here is an explicit derivation. In
[Magnitudes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean),
r_add gives \(R+1=k+m\), and hundred_mul_m_le_k gives
\(100m\le k\). Thus \(R<2k\) and
\(n=6R<12k\le40k\); the source rank bound follows too.

For the degree bound, FitsParams at j=m gives
\(\mathrm{colsMinus}(\tau,h)=0\) for h>0 and
\(\mathrm{colsPlus}(\tau,h)=0\) for h>R. Therefore the
definition of mixedWeight in
[StackedDeterminants.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/StackedDeterminants.lean)
gives \(\kappa(\tau,h)=\mathrm{colsPlus}(\tau,h)\) for
\(1\le h<n\), with support only at \(h\le R\).
The literal Data.auxPair formula in GoodIdempotent.lean is
\[
 \mathrm{colsPlus}(\tau,h)=
 \bigl(\rho_\tau(h-1)
       -\max(\rho_\tau(h),\lfloor t/2\rfloor-w_m(\tau))-1
 \bigr)_+,
\]
where \(\rho=\mathrm{rowParameter}\), and the positive part
here is integer truncation to a natural number. Its definition in
[IndexTypes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean)
gives \(\rho_\tau(i)\le k/2\): the first branch is
\(\lfloor k/2\rfloor-1-i\), and the second is
\(h_2-w_j(\tau)\le0\). Consequently
\[
 \kappa(\tau,h)\le k/2+w_m(\tau)
        \le R/2+2b\le3b\qquad(1\le h\le R).
\]
The middle inequality uses Magnitudes.k_le_r and the literal
w_le_two_mul_b at \(j=m\le2m\) in
[Weights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Weights.lean).
The HasLogBound instances for f, R and gProd in Magnitudes.lean,
together with Data.scale and le_of_hasLogBound, give
\(3,f,R\le b\), \(b\ge1\), and \(b^{20}\le gProd\).
Since boxes counts heights strictly below n, it follows that
\[
 \ell=\sum_\tau\sum_{h=1}^{R}h\kappa(\tau,h)
 \le3fb\sum_{h=1}^{R}h
 \le3fbR^2\le b^5\le b^{20}\le gProd.
\]
This proves (13.2a) as a paper consequence of the actual source
parameters; no asymptotic order notation or additional numerical
hypothesis is used. The finite-place construction itself only
needs the freeness condition already checked.

### 13.2. Keep the scalar in the literal definite-lift identity

The definitions in
[FitTwists.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean)
make auxLift the adjoint of the auxiliary descent and goodLift its
restriction to U. This does not leave the map abstract:
[CharacterLiftNorm.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CharacterLiftNorm.lean),
AuxPair.adjoint_theta_eq_formLift, identifies it exactly with the
theta formLift using the actual datum

\[
 O_\vartheta.\mathrm{fockDatum}
       (\mathrm{highestVector}(\kappa,\mathrm{paramV})).
\]

There is no extra scalar in that adjoint-to-formLift identity.
The target factor
\(\#\mathrm{WeylIndex}(n,\kappa)\,
 \mathrm{stdLevelIndex}(O_\vartheta.\mathrm{levelGroup})\)
in the descent is already canceled by the target
class-sum/Petersson normalization. This is the factor displayed in
AuxPair.theta_eq_smul_star_lift_swap in
[AuxiliaryPair.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Forms/AuxiliaryPair.lean).

Let \(\mathcal K_\vartheta\) denote the algebraic definite lift
Kernel.lift at K_W, with the raw jet scale c=1, the actual
characters O_\vartheta.a and O_\vartheta.b, and the actual finite
datum O_\vartheta.auxDatum. The definitions are in
[BranchingPeriod.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/CompactLift/BranchingPeriod.lean).
Its entries are the jets of the integer Schur polynomials

\[
 Q_{ab}(Z)=S_\kappa(Z)_{ab},\qquad
 a\in\mathrm{WeylIndex}(n,\kappa),\
 b\in\mathrm{WeylIndex}(R,\kappa),
\]

all homogeneous of total degree ell.

Matching the actual highest harmonic with the corresponding
definite joint harmonic and applying
[RallisFormula.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/CompactLift/RallisFormula.lean),
exists_lift_ofAlgForm_eq_smul, gives one fixed scalar
\(\beta_h\ne0\) such that

\[
 \boxed{\quad
 u_\vartheta(\mathrm{ofAlgForm}\,\phi)
   =\frac{\beta_h}{N_W I_W}\,
                          \mathcal K_\vartheta\phi .
 \quad}                                               \tag{13.3}
\]

The harmonic matching is on the one-dimensional highest-harmonic
line: the actual polynomial is supplied by
AuxPair.FitsParams.exists_isJointHarmonic, and the scalar comparison
is the same joint-harmonic uniqueness used in the proof of
exists_lift_ofAlgForm_eq_smul. The latter theorem's beta includes
the factor \(N_W^{-1}\); beta_h in (13.3) has that factor displayed
separately. Its remaining harmonic/period normalization depends on
the fixed weights and the raw jet scale, not on the twist, level Q,
prime, embedding, or input phi. Injectivity of auxLift and a nonzero
input prove beta_h is nonzero. No estimate or integrality of
beta_h is being assumed.

There is a useful check on the Q-level accounting.
AuxPair.lift_auxDatum_eq_lift_modDatum gives the multiplier

\[
 G_\vartheta=\#\mathrm{TwistGL}_R
            =\prod_{w\in Q_\vartheta}\#\mathrm{GL}_R(k_w)
\]

when replacing the averaged auxDatum by levelIndicator. If that
indicator lift is written as a class sum at the finer source
principal level \(K'_W=K(MQ_\vartheta)\), then
\(I(K'_W)=I_WG_\vartheta\). Consequently
\(G_\vartheta/I(K'_W)=1/I_W\). One must not keep the numerator
G_theta and omit this measure factor. In particular,
\(p\nmid\vartheta.\mathrm{levelNorm}\) does not imply G_theta is
a p-unit: factors \(q_w^i-1\) can be divisible by p. Formula
(13.3), using the original averaged datum at K_W, retains all these
factors without asserting an additional divisibility credit.

### 13.3. One normalization serves every allowed twist and place

Apply
[MemberKernels.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MemberKernels.lean),
exists_modKernel_integral_bound, at degree ell and ranks R,n.
It supplies a single \(c_\ell\ne0\). For every allowed
\(\vartheta\), prime p, and PadicPlace iota above p, it makes
the raw kernel entries integral whenever
\(p\nmid\vartheta.\mathrm{levelNorm}\).

Here the theorem is applied to the literal original modulus
M^2 Q and resDetDatum. Its modulus condition follows from the
source norm-times-gProd-squared membership; the residue function
is zero or a product of finite-order character values, hence
integral away from the conductor. The polynomials Q_ab have
integer coefficients. Their homogeneity is what permits the same
c_ell for every entry and every twist.

The actual auxiliary datum is fixed under the original
principal source level K_W by the literal
AuxPair.pairWeil_upsilon identity in AuxiliaryPair.lean: take
\(k\in K_W\), target \(k'=1\), and \(j=1\) in auxLevel.
The chosen-place reduction of k is 1, so the hypothesis is
\(1=\mathrm{firstBlockHom}(1)\cdot1\), and the multiplier in
the conclusion is 1. Thus the integral
defining K_theta phi is a class sum at K_W for a K_W-fixed phi.
Its stabilizers are trivial. After moving the finitely many class
representatives to points integral above p, the source Weyl gauge
and the rational automorphy law give integral input coordinates.
The kernel entries, their finite sums, and hence the output are
integral. Equivalently, one applies
weylGauge_le_one_of_integralAbove after this coordinate check.
This proves the concrete implication

\[
 \left[
   \phi\text{ is integral in the original Weyl gauge at }\iota
 \right]
 \ \Longrightarrow\
 c_\ell\mathcal K_\vartheta\phi
       \in\mathrm{integralForms}_\iota
 \quad\bigl(p\nmid\vartheta.\mathrm{levelNorm}\bigr).
 \tag{13.4}
\]

This is a composition of the stated source kernel and class-sum
facts, rather than a claim that the source already has a theorem
named (13.4). In particular its K_W-invariance and weight
identifications are part of the construction to check on the
literal auxiliary datum; no IndexLe for the different forward
map B_mu is used.

### 13.4. A fixed full-rank tuple in the good endpoint space

Let \(N_E=D.\mathrm{cycloConductor}\), which the source places in
the different, and put

\[
 C_{\rm bas}=6N_E(fR)^2,\qquad
 M_W=fR+\mathrm{boxes}(\kappa,R),\qquad
 H_{\rm in}=C_{\rm bas}^{6M_W}.
 \tag{13.5}
\]

By
[ChainValuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean),
span_isShort_eq_top, the original principal-level algebraic forms
on W_m are spanned by phi that are integral at every prime and
embedding and obey

\[
 \mathrm{weylNormSq}(\sigma\phi(g))\le H_{\rm in}
 \qquad(\sigma\in\operatorname{Aut}(\mathbb C),\ g\in G_f(W_m)).
\]

Write \(\mathsf G=D.G\) and project by the actual
\(|\mathsf G|e_0\). The coefficients
\(|\mathsf G|e_0(t)\) are algebraic integers, by
Data.isCentralProj_e0.isChar.isIntegral, as used explicitly in
[MonomialCoefficientVector.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean).
The translations are by K_f elements. Therefore the projected
forms psi remain integral at every place. Their span is all of U
under algFormEquiv. Select d_src independent projected images
once and for all.

For a safe explicit size bound, every conjugate of a central
projection coefficient has modulus at most one. Thus the
coefficient l1 norm of \(|\mathsf G|e_0\) is at most
\(|\mathsf G|^2\), giving

\[
 \mathrm{weylNormSq}(\sigma\psi_i(g))
        \le |\mathsf G|^4 H_{\rm in}.                 \tag{13.6}
\]

Now choose the actual fixed input tuple

\[
 \boxed{\quad
 Y_i=\frac{c_\ell N_W I_W}{\beta_h}\,
             \mathrm{ofAlgForm}(\psi_i)\in U,
 \qquad 1\le i\le d_{\rm src}.
 \quad}                                               \tag{13.7}
\]

All factors in this definition are fixed before choosing a twist,
prime or embedding. It remains a full basis of U. Equations
(13.3)--(13.4) give

\[
 B_{\vartheta,i}=u_\vartheta Y_i
                  =c_\ell\mathcal K_\vartheta\psi_i
                  \in\mathrm{integralForms}_\iota
 \tag{13.8}
\]

simultaneously for every prime p, every iota above p, and every
allowed theta with p coprime to theta.levelNorm. The B-only
coefficient-integral normalizer may therefore be the identity:
\(W_{B,\iota}=I\), with determinant price zero. The tuple is
independent for every twist by injectivity of u_theta.

This does not prove the original unscaled input tuple has that
price. For that tuple, the scalar
\(\beta_h/(c_\ell N_WI_W)\) remains in the output and its
valuations must be charged. Here it is absorbed in a newly chosen,
fixed actual input tuple, and its resulting Archimedean output
cost is computed next.

### 13.5. The all-conjugate baseline is explicit and still must fit

Let G_W,G_V be the integral positive-definite Weyl Gram matrices
for the input and target weights. Set

\[
 a_W=\max\left(1,\max_i(G_W^{-1})_{ii}\right),\qquad
 a_V=\max\left(1,\sum_{a,b}|(G_V)_{ab}|\right).
\]

Here a_W bounds the squared coordinate-to-Gram-norm constant.
Let

\[
 L_\kappa=\max\left(1,\max_{a,b}
                 \sum_\alpha |[Z^\alpha]Q_{ab}|\right),\quad
 m_W=\#\mathrm{StdClasses}(K_W),\quad
 m_V=\#\mathrm{StdClasses}(O_1.\mathrm{levelGroup}),
 \quad g=D.gProd .
\]

For entries bounded by g^4, homogeneity gives
\(|Q_{ab}(Z)|\le L_\kappa g^{4\ell}\). At the trivial
twist the actual residue datum is an indicator, so its conjugate
bound M in exists_modKernel_integral_bound is exactly one.
That theorem therefore yields the uniform entry estimate

\[
 |\sigma(c_\ell K_{ab,1}(x,y))|
       \le e^{x_1} L_\kappa g^{4\ell}.               \tag{13.9}
\]

Use (13.6), the N_W input coordinates, and the m_W source class
terms. Then the squared Weyl norm of every value of B_1 is at most

\[
 H_{\rm val}=
 a_V\left(m_W N_W e^{x_1}L_\kappa g^{4\ell}\right)^2
          a_W|\mathsf G|^4 H_{\rm in}.
\]

The target class sum has at most m_V terms and stabilizer weights
at most one. Hence every required conjugate satisfies

\[
 (B_{1,i}).\mathrm{normSqAt}(\sigma)\le H_B,\qquad
 H_B=m_V H_{\rm val}.
 \tag{13.10}
\]

Writing \(b_B=\log H_B\), every term is

\[
 \begin{split}
 b_B={}&\log m_V+\log a_V+2\log m_W+2\log N_W
        +2x_1+2\log L_\kappa\\
      &+\boxed{8\ell\log g}
        +\log a_W+4\log|\mathsf G|
        +6M_W\log C_{\rm bas}.
 \end{split}                                          \tag{13.11}
\]

The source's covolumeSq_le in
[LevelForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean)
first gives squared covolume at most
\(\exp(d_{\rm src} b_B)\) for the full basis, at every
complex automorphism. Then norm_map_det_gram_le in the same file
gives the required bound on the actual Gram determinant:
\[
 \left|\sigma\bigl(\det\operatorname{Gram}(B_1)\bigr)\right|
       \le \exp(d_{\rm src}b_B)\qquad\text{for every }\sigma.
 \tag{13.11a}
\]
The second step is essential: a complex-field automorphism need
not commute with conjugation, so conjugated squared covolume
cannot simply be identified with the automorphism of the original
Gram determinant. These two source lemmas give the same allowance
\(\alpha_B=d_{\rm src}b_B\), without an extra factor of two.

There is no separate omitted beta_h or c_ell bill in (13.11):
equation (13.8) is the actual output of the scaled fixed tuple,
and (13.9) bounds precisely that normalized output under every
automorphism. The scalar was handled by an equality, not declared
a unit or assumed to have height zero.

This estimate is deliberately coarse. In particular the
8 ell log g term and the polynomial coefficient term remain
substantive. Nothing here shows that alpha_B, the actual
comparison-operator baseline, the denominator allowance and the
reciprocal-gamma height fit the original native budget. A zero
B-integralizer price does not allow these size terms to be omitted.

### 13.6. Full copies use the existing two sectors

For the original block-Gram product,
\(s_0=2|T||\mathrm{Top}||P|\) and \(N=s_0n_{\rm tr}\).
If n_tr is still the original free positive row parameter, one
may initially choose \(n_{\rm tr}=d_{\rm src}\). There are then

\[
 c_{\rm copy}=s_0/2=|T||\mathrm{Top}||P|,\qquad
 d=c_{\rm copy}d_{\rm src}=N/2
\]

full source copies in the B frame, and the two existing sectors
have total rank N. Taking s_0 copies and then pairing them would
incorrectly double the rank. Full-source denominator tests are
applied separately to the c_copy copies; their baseline and
finite allowances multiply by c_copy. The permutation must
transport the actual amplitudes, layer Gram matrices and sector
metric factors together.

This is a reindexing of the original product of block Gram
determinants. It does not treat overlapping shared-prefix
addresses as independent directions inside a single ambient
operator. For any already fixed positive n_tr, retain that value:
full source copies are still possible whenever d_src divides the
one-sector rank \(d=|T|n_{\rm tr}|\mathrm{Top}||P|\), using
\(d/d_{\rm src}\) copies. Only when this divisibility fails does
this particular full-copy construction leave a remainder requiring
a qualified cut or another rank construction. Empty populations
and the existing external rank-zero or unserved scalar ledger
remain as before.

Subject to the literal endpoint lemma composition detailed
above, the result is a concrete full-rank B supplier with
identity finite normalizers. The remaining issue for this
candidate is the quantitative fit of its actual size and
comparison-operator costs, with the complete native unsigned,
signed and complement factors retained. For j<m, the original
indefinite input-period/lattice transfer question is not resolved
by this endpoint construction.

### 13.7. The exact full-copy finite allowance

Use c_copy and d=c_copy d_src=N/2 from section 13.6, and the same
actual fitting twist in every copy. Bold symbols denote direct sums
of the one-copy B, M and T from section 12. Their exact identity is

\[
 \det\mathbf M_\vartheta\det\mathbf T_\vartheta
 =h^d|\gamma_\vartheta|^{2d}(\det C_0)^{c_{\rm copy}},
 \qquad C_0=Y^*AA^*Y .
 \tag{13.12}
\]

The native square amplitudes may mix these source copies. Transport
the actual amplitudes, layer Gram matrices and positive metric
factors by the same column permutation. Square column multiplication
changes a Gram determinant by the squared absolute determinant of
its coefficient matrix. The weighted paired Gram identity therefore
retains exactly the original native factor mathcal D_theta:

\[
 \det\operatorname{Gram}(\widehat{\mathbf U}_\vartheta)
 =\mathcal D_\vartheta(\det C_0)^{2c_{\rm copy}}
                             |\gamma_\vartheta|^{2d}.
 \tag{13.13}
\]

This paired Gram has two powers of det C_0 per copy, whereas the
compressed determinant (13.12) has one. Use the latter for the
direct height argument. Apply the source denominator theorem to
each full source copy before taking the product; no arbitrary mixed
subspace is submitted to it. Keep the arbitrary native amplitudes
through their separate exact determinant factor. Neither identity
asserts an isometry between source and physical frames.

Let beta_p be the actual full-range denominator allowance from
IsFitFamily.denominator_le at j=m, with its original bound

\[
 \sum_{p\in S}\beta_p\le B_0
 \quad\text{for every finite set S of primes}.
 \tag{13.14}
\]

The endpoint-normalized B is integral at every embedding above p.
At the selected fitting embedding, DenominatorLe bounds the one-copy
Gram determinant by d_src R beta_p; the source compressed-operator
theorem bounds its determinant by the same amount. Their testedness
and denominator hypotheses are the original full-range ones. Thus

\[
 \log|\jmath(\det\mathbf M_\vartheta
                         \det\mathbf T_\vartheta)|
                          \le 2dR\beta_p .
 \tag{13.15}
\]

Only the selected-place denominator instance is used: the first B
family is already integral at all embeddings. No second fit for the
same theta at the conjugate place is required. The B-normalizers are
I, and this compressed route needs no X-normalizer.

Keep the complete original native credit A_{p,jmath}, including its
metric denominators, unsigned factors and actual complement. The
exact sufficient joint allowance from section 12 becomes

\[
 \boxed{\quad
 e_p=\sup_{\text{required fits/embeddings above }p}
                  (dR\beta_p-A_{p,\jmath})_+ .
 \quad}                                                   \tag{13.16}
\]

The supremum precedes the prime sum. Native and source fits must
coexist on this same actual family; reindexing does not identify
unrelated twist parameters.

For a separated bound, let the already paid native nonnegative a_p
satisfy -A_{p,jmath}<=a_p at every fit, with all finite sums at most
delta_nat. Then

\[
 e_p\le a_p+dR(\beta_p)_+,\qquad
 \sum_{p\in S}e_p\le\delta_{\rm nat}+dRB_0 .
 \tag{13.17}
\]

For the last step apply (13.14) to the subset where beta_p>0;
no unstated nonnegativity of beta_p is needed. This is an explicit
extra allowance, not proof that the original native allowance is
unchanged. The joint expression (13.16) retains same-prime credits
before positive parts and can be sharper. These logarithmic bills
already contain log p; no additional log p factor is inserted.

### 13.8. The baseline cost survives the native normalization

The one-copy all-conjugate Gram allowance from (13.11) is d_src b_B.
The full-range source Archimedean theorem gives compressed allowance
2 d_src R B_0. Using gamma_1=1, the fixed nonzero source factor

\[
 H_{\rm src}=h^d(\det C_0)^{c_{\rm copy}}
              =\det\mathbf M_1\det\mathbf T_1
\]

therefore has all-conjugate allowance

\[
 \alpha_{\rm src}=d(b_B+2RB_0).
 \tag{13.18}
\]

The endpoint normalization is retained through its actual output
norm b_B; it is not assigned the physical Hasse norm. The hook is
already in T and H_src and is not billed again.

If delta_joint bounds all finite sums of (13.16), the legal fixed
witness H=mathcal D_o H_src and section 12 give

\[
 \operatorname{HeightLe}\left(
  \alpha_{\rm phys}+d(b_B+2RB_0)+2\delta_{\rm joint}
      +k_{\rm comp}g_\chi+d g_\gamma,\,
                 \mathcal D_\vartheta/\mathcal D_o\right).
 \tag{13.19}
\]

Here k_comp is the unchanged native complement exponent. The source
reciprocal-gamma allowance is the actual one from section 9,

\[
 g_\gamma=10m_{\rm src}x^{999}
                   +k_{\rm src}(6B_0-\mathrm{dirCost}).
\]

Neither k_src nor k_comp is the native translation-row count. The
physical baseline alpha_phys, P_M, Delta, metric numerators and
denominators, and the outside scalar ledger remain.

If delta_joint<=delta_nat+d lambda_fin, the extra source height
allowance relative to that ledger is dL, where

\[
 L=b_B+2RB_0+2\lambda_{\rm fin}+g_\gamma .
 \tag{13.20}
\]

The separated bound (13.17) permits lambda_fin=R B_0, so
L_sep=b_B+4RB_0+g_gamma. There is an exact source-only check: set
the native determinant and complement equal to one. Equations
(13.15) and (13.18) give height at most d(b_B+4RB_0) for
|gamma_theta|^(2d). Multiply by its reciprocal height d g_gamma.
The family is one, and the literal source HeightLe.nonneg gives

\[
 d(b_B+4RB_0+g_\gamma)\ge0 .
 \tag{13.21}
\]

This supplies no free negative source-only surcharge. The sharper
joint allowance (13.16) and the sharpness of the endpoint norm bound
remain quantitative questions; this is not an obstruction to the
actual native family.

Finally keep the literal liftedGx normalization, using c_nat for
the native integer scale:

\[
 k_{\rm nat}=|T|n_{\rm tr},\qquad
 G_x=\frac{6}{c_{\rm nat}k_{\rm nat}|\mathrm{Top}|}
          \sum_{\rm original\ blocks}\log R_b,\qquad
 d=k_{\rm nat}|\mathrm{Top}|\,|P|.
\]

An extra height allowance dL contributes dL/2 to the log-ratio
bound in the original recovery orientation. Its exact contribution
to the normalized Gx allowance is

\[
 \boxed{\quad
 \frac{6(dL/2)}{c_{\rm nat}k_{\rm nat}|\mathrm{Top}|}
                          =\frac{3|P|}{c_{\rm nat}}L .
 \quad}                                                   \tag{13.22}
\]

Increasing n_tr cannot dilute a per-column source cost: the same
factor occurs in d and in the original normalization. The integer
c_nat is unrelated to the kernel-clearing scalar c_ell. Existing
bare-star/angular errors and unserved, pivot and rank-zero factors
retain their separate original contributions.

Subject to the literal endpoint lemma composition above, the full
source range and identity B-normalizers are available for this
parameterized paper construction. Its rank and degree conditions
for the Archimedean estimate have been discharged in Section 13.1;
the construction has not received a new Lean verification. The remaining
assertion is the quantitative comparison of (13.16), the actual b_B,
and g_gamma in (13.20)--(13.22) with the required original native
bound. The rank and integrality steps do not by themselves prove
that comparison.

## 14. A cheaper witness controls the native ratio times the inverse lift volume

There is an exact way to remove the endpoint B-baseline from the
fixed witness. It changes the family whose height is bounded: the
result contains the inverse source lift-volume ratio. The existing
source theorem bounds that same factor, so it does not remove it
from the product. This section records the directions and costs
explicitly. It is a paper derivation from the pinned contracts, not
a new Lean verification or a proof of the native budget.

All source references use commit
72fead102f663d5c7a407964a13dc0cf9d977207 of lsernau/grh-lean.

### 14.1. The full-basis identity cancels the fixed input Gram

Use the full-source-copy construction of Section 13, at the same
actual fitting twists. Write c for its number of copies,
d=c*d_src for the one-sector rank, and R for the source rank D.r.
Let Y be the fixed full basis of the good endpoint space, with
its original source inner product, and set

\[
 B_\vartheta=u_\vartheta Y,\qquad
 M_\vartheta=\operatorname{Gram}(B_\vartheta),\qquad
 \lambda_\vartheta=\operatorname{normDet}(u_\vartheta)^2.
\]

Here lambda is the actual Data.liftVolume at j=m: the twist used
by u is the j-th power prescribed in that definition. For one
copy, ordinary full-basis change of coordinates gives

\[
 \det M_\vartheta
   =\det\operatorname{Gram}(Y)\lambda_\vartheta,
 \qquad
 \frac{\det M_\vartheta}{\det M_1}
             =\frac{\lambda_\vartheta}{\lambda_1}.
 \tag{14.1}
\]

This uses a full basis. It does not identify a proper-cut Gram
ratio with the determinant of the full lift. The source definition
is in
[RowVolume.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean),
Data.liftVolume. Its normDet_sq_eq_pow_mul_det records the same
relationship between the lift metric and its determinant.

Let bold M and T denote the c-copy products/direct sums. Keep the
actual compressed operator T from Section 12 and the concrete
normalization gamma_1=1. Define

\[
 L_\vartheta=
     \left(\frac{\lambda_1}{\lambda_\vartheta}\right)^c
     =\frac{\det\mathbf M_1}{\det\mathbf M_\vartheta},
 \qquad
 Z_\vartheta=
     \frac{\det\mathbf T_\vartheta}{\det\mathbf T_1}.
 \tag{14.2}
\]

Divide the actual determinant identity
det M_theta det T_theta = h^d |gamma_theta|^(2d) det C_0^c
by its value at the trivial twist. This proves

\[
 \boxed{\quad Z_\vartheta
      =|\gamma_\vartheta|^{2d}L_\vartheta.\quad}
 \tag{14.3}
\]

Every factor is nonzero by the original injectivity, full-rank
and comparison-map hypotheses. Here |gamma|^2 means the complex
algebraic expression bar(gamma)*gamma under the required field
embeddings. It must not be replaced by the norm at only one
embedding.

### 14.2. The cheaper witness and its exact finite allowance

Keep the complete retained native matrix ratio
\(\mathcal R_\vartheta=\mathcal D_\vartheta/\mathcal D_o\),
the complement exponent k_comp and scalar chi, and the original
native credit A defined by

\[
 -2A_{p,\jmath}=
  \log\left|\jmath\left(
    \mathcal D_\vartheta(\overline\chi\chi)^{k_{\rm comp}}
  \right)\right|.
 \tag{14.4}
\]

The physical baseline has all-conjugate allowance alpha_phys.
The full-range compressed-operator contracts in
[LiftVolumeHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean),
norm_det_compressedGramOp_arch_le and
norm_det_compressedGramOp_padic_le, give

\[
 |\sigma(\det\mathbf T_1)|\le e^{2dRB_0},\qquad
 \log|\jmath(\det\mathbf T_\vartheta)|\le dR\beta_p,
 \qquad \sum_{p\in S}\beta_p\le B_0
 \tag{14.5}
\]

for the actual fits and every finite prime set S. These require
the full source range, original testedness and comparison-table
integrality. No B-integralizer or B-baseline is used in (14.5).
Section 13 already supplies integral B frames, but that additional
fact is unnecessary for this particular witness.

Take the fixed nonzero witness

\[
 H_T=\mathcal D_o\det\mathbf T_1.
 \tag{14.6}
\]

Its all-conjugate allowance is alpha_phys+2dRB_0. The same
algebraicity qualifications as Section 12 may be imposed; the
literal source HeightLe definition itself permits a complex
nonzero witness with the stated conjugate and finite bounds.
Exactly,

\[
 \begin{aligned}
 &\log\left|\jmath\left(
 H_T\mathcal R_\vartheta Z_\vartheta
           (\overline\chi\chi)^{k_{\rm comp}}\right)\right|\\
 &\hspace{2cm}\le -2A_{p,\jmath}+dR\beta_p.
 \end{aligned}
 \tag{14.7}
\]

Thus the sufficient nonnegative finite allowance is

\[
 \boxed{\quad
 e'_p=\sup_{\text{required fits/embeddings over }p}
             \left(\frac{dR\beta_p}{2}-A_{p,\jmath}\right)_+.
 \quad}
 \tag{14.8}
\]

Native and source fits must coexist on the same actual family.
All amplitudes, metric factors, P_M and other factors actually
included in the retained native matrix determinant stay in
mathcal D, and the displayed complement stays in (14.4). External
unserved, pivot or rank-zero scalar factors are not absorbed into
mathcal D by this notation; they keep their original separate
contributions in the final ledger, as in Sections 9 and 13.
The supremum is taken before summing over primes, and log p is
already included in these logarithmic valuations.

If every finite prime sum of e'_p is at most delta', the fixed
witness and the proved complementary reciprocal height give

\[
 \operatorname{HeightLe}\left(
  \alpha_{\rm phys}+2dRB_0+2\delta'+k_{\rm comp}g_\chi,
           \mathcal R_\vartheta Z_\vartheta\right).
 \tag{14.9}
\]

Multiply by the actual d-fold reciprocal-gamma height from
Sections 9 and 13. Equation (14.3) then gives

\[
 \boxed{\quad
 \operatorname{HeightLe}\left(
  \alpha_{\rm phys}+2dRB_0+2\delta'
       +k_{\rm comp}g_\chi+d g_\gamma,
              \mathcal R_\vartheta L_\vartheta\right).
 \quad}
 \tag{14.10}
\]

This is the promised bound with no b_B term. Its measured family
is the native ratio multiplied by the inverse lift-volume ratio.

### 14.3. The supplied lift-volume bound has the same direction

The literal source theorem heightLe_liftVolume_ratio in
LiftVolumeHeight.lean proves, per full source copy,

\[
 \operatorname{HeightLe}\left(
 d_{\rm src}k_{\rm src}(\log b\,B_0-\mathrm{dirCost}),
             \frac{\lambda_1}{\lambda_\vartheta}\right).
\]

Taking c copies therefore supplies

\[
 \operatorname{HeightLe}(h_\lambda,L_\vartheta),
 \qquad
 h_\lambda=d k_{\rm src}
                   (\log b\,B_0-\mathrm{dirCost}).
 \tag{14.11}
\]

It bounds L, which is already multiplying the native ratio in
(14.10). Multiplication of (14.10) by (14.11) would bound
\(\mathcal R_\vartheta L_\vartheta^2\), not
\(\mathcal R_\vartheta\). Removing L instead requires a
height bound for \(L^{-1}=(\lambda_\vartheta/\lambda_1)^c\)
or an actual identity placing that reciprocal in the original
native measured family. Neither follows from (14.11).

In particular, one cannot divide an upper height estimate by
another upper estimate. These are varying prime-indexed families,
not a single fixed algebraic number for which one might invoke
symmetry of the usual absolute Weil height. The common input Gram
has canceled in (14.1); the remaining lift-volume quotient has
not become one.

The literal HeightLe convention already distinguishes these
directions for constant families. Take \(L=2\) and
\(\mathcal R=1/2\). Then \(\mathcal R L=1\) has
HeightLe(0,1). Also HeightLe(-log 2,2) holds: choose the fixed
witness H=1/2, whose every complex conjugate has norm 1/2;
H*L=1 has zero finite bill. Nevertheless HeightLe(0,1/2) is
impossible by the product formula; a constant 1/2 requires total
allowance at least log 2. Thus a zero-cost bound on the product
and even a negative allowance for L do not supply a zero-cost
bound on the remaining factor. This is a sanity check for the
direction of the height argument, not a counterexample to the
actual native family.

### 14.4. The M-only fallback returns the endpoint baseline

For comparison, take
\(H_M=\mathcal D_o\det\mathbf M_1\). Section 13 gives
all-conjugate allowance alpha_phys+d b_B. Its all-place-integral
B frame and the actual DenominatorLe bound give

\[
 \log|\jmath(\det\mathbf M_\vartheta)|\le dR\beta_p.
\]

Because det M_theta/det M_1=L_theta^{-1}, the same finite
allowance (14.8) now proves

\[
 \operatorname{HeightLe}\left(
   \alpha_{\rm phys}+d b_B+2\delta'+k_{\rm comp}g_\chi,
                 \mathcal R_\vartheta L_\vartheta^{-1}\right).
 \tag{14.12}
\]

Multiplying by (14.11) does recover the original target:

\[
 \operatorname{HeightLe}\left(
   \alpha_{\rm phys}+d b_B+2\delta'
              +k_{\rm comp}g_\chi+h_\lambda,
                   \mathcal R_\vartheta\right).
 \tag{14.13}
\]

The b_B term remains. This route uses the relative theorem in its
correct direction, and (14.13) retains its actual h_lambda, which
may improve on a separately estimated source allowance. It does
not provide a new cheap baseline for the actual normalized
endpoint frame.

For an explicit separated comparison, let a_p be the already paid
nonnegative native allowance from Section 13. If
-A_{p,jmath}<=a_p and all finite sums of a_p are at most delta_nat,
then
\[
 \delta'\le\delta_{\rm nat}+\tfrac12 dRB_0.
 \tag{14.14}
\]
Apply the source bound on beta to its positive subset if needed.
Retaining the unsimplified compressed-operator and reciprocal-gamma
allowances in the proof of (14.11) gives
\(d(3RB_0+g_\gamma)\) as a sufficient height allowance for L:
the T_1 baseline costs 2dRB_0 and its finite bill costs dRB_0.
Combining this with (14.12) and (14.14) yields the same separated
source surcharge as the unsimplified separated route in Section 13,

\[
 d\bigl(b_B+4RB_0+g_\gamma\bigr).
 \tag{14.15}
\]

Equation (14.15) describes that unsimplified fallback only. It
does not assert equality of all available allowances or replace a
proved sharper h_lambda in (14.13).

The cheaper T-only witness is a useful exact alternative for the
changed family in (14.10). It does not by itself complete the
original native cancellation. A sharper actual B norm or a
genuine same-family arithmetic comparison could still improve
the endpoint budget; this calculation is not a universal
obstruction.

## 15. An explicit endpoint bound from the source Schur operator estimate

The 2*x1 in Section 13 comes from applying a deliberately coarse
scalar-kernel wrapper. The source contains a more informative
operator estimate in the original Weyl norms. It gives the
following explicit alternative certificate for an actual fixed,
all-place-integral endpoint frame. No source metric is replaced,
and no period or clearing factor is assigned height zero.

This is a paper composition of contracts pinned at
72fead102f663d5c7a407964a13dc0cf9d977207. It has not received a
separate Lean verification and does not establish the final native
budget comparison.

### 15.1. Specify the actual common clearing scalar

Keep the endpoint ranks R and n=6R, the actual polynomial weight
kappa, ell=boxes(kappa,n), and the projected short basis psi_i
from Section 13. To avoid collision with prime and twist indices,
write

\[
 q_H=Rn,\quad f=\#\Phi,\quad g=D.gProd,\quad
 N_0=g^2,\quad v=P.\mathrm{vacuumScale}(s),\quad
 t=P.\mathrm{jetScale}(s),\quad
 d_0=P.d,\quad \Omega=P.\mathrm{bigOmega}(s)>0.
 \tag{15.1}
\]

Choose the explicit nonzero scalar

\[
 \boxed{\quad
 c_\ell^\sharp=N_0^{2f q_H}v^{q_H}
                           (N_0d_0t)^\ell.
 \quad}                                                   \tag{15.2}
\]

The fixed input tuple is
\[
 Y_i^\sharp=
   \frac{c_\ell^\sharp N_W I_W}{\beta_h}
                         \operatorname{ofAlgForm}(\psi_i),
 \qquad B_{\vartheta,i}^\sharp=u_\vartheta Y_i^\sharp.
 \tag{15.3}
\]
The actual beta_h identity from Section 13 gives
\(B_{\vartheta,i}^\sharp=c_\ell^\sharp\mathcal K_\vartheta\psi_i\).
Thus this specifies the previously free common normalization in
the endpoint construction. If a different opaque witness was
already selected, (15.3) is a new fixed basis of the same source
space with the same number of columns; it is not an unsupported
claim that the two witnesses are equal.

For every prime p, embedding above p and allowed twist whose
conductor norm is prime to p, the literal theorem
Parameters.smul_vacuumDatum_mem_standardData in
[CrudeModularData.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeModularData.lean)
puts
\[
 N_0^{2f q_H}v^{q_H}\mathrm{auxDatum}_\vartheta
                      \in\mathrm{standardData}_{N_0}.
 \tag{15.4}
\]
Its modulus hypothesis is the actual conductor-norm times g^2
membership in M^2Q; its residue function is integral away from
the conductor. Apply norm_jet_jetSeries_le_one in
[ConjugatesOfJets.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/ConjugatesOfJets.lean)
at scale N_0*d_0*t. The polynomial entries of the Schur matrix
are integral and homogeneous of degree ell. Hence
schurJet_jetSeries_eq_smul in
[BranchingPeriod.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/CompactLift/BranchingPeriod.lean)
identifies the resulting integral matrix with c_ell^sharp times
the raw scale-one matrix. The actual K_W invariance and free
source class sum established in Section 13 give

\[
 B_{\vartheta,i}^\sharp\in\mathrm{integralForms}_\iota
 \quad\text{for every allowed }(p,\iota,\vartheta).
 \tag{15.5}
\]

Thus the B-normalizers remain the identity. The scalar t and the
vacuum scalar v have been paid by the standard-data and jet
theorems, not declared units. The source comparison gamma and the
compressed operator are unchanged: those depend on the original
maps and their full range, not on the choice of its full basis.

### 15.2. Keep the uncompressed Schur operator bound

For each tau and 0<=i<R let
\[
 w_{\tau i}=\mathrm{diagramWeight}
                   (\mathrm{rankAt}(n),\kappa)(\tau,i).
\]
These are nonnegative integers, and FitsRanks.sum_diagramWeight_eq_boxes
in
[MemberKernels.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MemberKernels.lean)
gives \(\sum_{\tau,i}w_{\tau i}=\ell\).

At the trivial twist, the actual residue datum is an indicator.
Its values have norm at most one under every automorphism of C.
Parameters.isAdmissibleComb_vacuumDatum in CrudeModularData.lean
therefore gives admissible-combination mass J^q_H for
\(v^{q_H}\mathrm{auxDatum}_1\), where
\[
 J=\#(\mathcal O_E/M^2)=g^{2f}.
 \tag{15.6}
\]
The equality is the actual modulus cardinality formula
Data.card_𝔪 in
[CostOfSquares.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CostOfSquares.lean),
together with prod_q_chosenPlace and the trivial twist's empty Q.

Fix any positive integer L. Apply the second, Schur-operator
conclusion of Parameters.norm_jet_le_of_isAdmissibleComb in
MemberKernels.lean, with the integer scale multiplier N_0*d_0.
Because every automorphism fixes this integer, the theorem's u
is the same for all automorphisms:
\[
 u=\log\frac{(N_0d_0)^2}{\Omega}.
 \tag{15.7}
\]
For arbitrary finite adelic source and target points, and every
source Weyl vector xi, the squared-root Weyl norm of the
c_ell^sharp-cleared kernel applied to xi is at most C_L times
the squared-root source Weyl norm, after any automorphism sigma,
where

\[
 \begin{split}
 C_L={}&N_0^{2f q_H}J^{q_H}\exp\left(
 P.c\,(P.N_1(s)q_H+1)^2+f q_H\log(2L+2)\right.\\
 &\left.\hspace{2.5cm}
 +\frac12\left[
 \frac\ell L+\sum_{\tau,i}\log(w_{\tau i}!)
                              +\ell u\right]\right).
 \end{split}                                             \tag{15.8}
\]

This is the literal source operator inequality, using the actual
Schur weight and datum. The outer N_0^(2f q_H) is the integer
standard-data clearing factor from (15.4); it is not omitted.
The period t and vacuum v are already included on the left side
of the source estimate. Its semilinear conjugation theorem proves
the bound for every sigma; there is no assumption that sigma
commutes with complex conjugation.

### 15.3. The resulting all-conjugate Gram allowance

Retain m_W, m_V, G, M_W and C_bas from Section 13. The projected
short input obeys squared Weyl norm at most
\(|G|^4C_{\rm bas}^{6M_W}\), uniformly in the finite point and
every sigma. Sum the m_W source-class terms using the Weyl norm
triangle inequality and then the at-most-m_V target-class terms.
This gives

\[
 (B^\sharp_{1,i}).\mathrm{normSqAt}(\sigma)
 \le m_Vm_W^2 C_L^2 |G|^4 C_{\rm bas}^{6M_W}
                   =\exp(b_B^\sharp(L)).
 \tag{15.9}
\]

Substituting N_0=g^2 and J=g^(2f) gives every term explicitly:

\[
 \boxed{\begin{aligned}
 b_B^\sharp(L)={}&
   \log m_V+2\log m_W+4\log|G|+6M_W\log C_{\rm bas}\\
 &+12f q_H\log g+2P.c\,(P.N_1(s)q_H+1)^2
                      +2f q_H\log(2L+2)\\
 &+\frac\ell L+\sum_{\tau,i}\log(w_{\tau i}!)
          +\ell\log\frac{(g^2d_0)^2}{\Omega}.
 \end{aligned}}                                         \tag{15.10}
\]

No coordinate conversion is used, so this certificate has no
a_W, a_V, N_W-coordinate or polynomial coefficient-l1 penalties.
It also avoids replacing the explicit jet estimate by exp(x1).
The Weyl metric, input basis cost, both class counts, finite
datum clearing and the weight factorials are all retained.
L is free to optimize as a positive integer determined by the
fixed parameters; it is not chosen separately for primes or
embeddings.

Apply LevelForms.covolumeSq_le and then
LevelForms.norm_map_det_gram_le, exactly as in Section 13.
For c full source copies the actual all-conjugate Gram allowance
is \(\alpha_B^\sharp=d b_B^\sharp(L)\). Thus the valid endpoint
height expressions of Sections 13--14 may use this actual basis
and b_B^sharp(L), with the same finite denominator allowances,
native credits and gamma. All external scalar ledgers remain
separate.

This is an explicit improvement in the available analytic
certificate, not a proof that its total cost fits the native
allowance. In particular it still contains
\(\ell[4\log g+2\log d_0-\log\Omega]\), the actual
standard-data clearing and the input short-frame cost. Those
terms must be compared with the original budget; removing the
coarse 2*x1 term does not make them disappear.

## 16. The present endpoint certificates are dominated by the sharp native certificate

For the particular fit supplier and explicit endpoint bounds used in
Sections 13--15, one can compare the complete certificates without
identifying the source scales x, x1 or b with the native variable X.
The comparison is unfavorable to these chosen source additions:
they give an allowance at least as large as the native-only
certificate with its sharp finite bill. This is a statement about
the displayed upper bounds, not a lower bound on the actual frame
norms or an impossibility theorem for the original NNS construction.

All source references below are pinned to
72fead102f663d5c7a407964a13dc0cf9d977207. Keep the same completed
native determinant family, actual metrics, complement, amplitudes,
compatible fit selectors, source full-copy population and outside
scalar ledger on both sides of every comparison.

### 16.1. This actual fit supplier has a nonnegative local envelope

The constructor
[FitTwistsExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean),
exists_isFitFamily, uses

\[
 \beta_p=\operatorname{rowBudget}(D,p)\log p .
 \tag{16.1}
\]

Its rowBudget is defined in
[RibetElement.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/RibetElement.lean)
as
\[
 h_2^{27}\bigl(\operatorname{crudeUnit}(p,D)+v_p(Z)\bigr)
                  +4f\,\operatorname{loss}(D,p),
\]
with values in NNReal. Here Z is the positive-integer-data witness
used in that definition; its natural p-adic valuation is
nonnegative. The definitions
[AptTupleDefs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/AptTupleDefs.lean)
and
[DeterminantBound.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/DeterminantBound.lean)
give, respectively,
\[
 \operatorname{crudeUnit}(p,D)=v_p(D.\mathrm{chosenGroupOrder})+2^{-p},
 \qquad
 \operatorname{loss}(D,p)=10^6\frac{m}{k_{\rm src}}
       \bigl(b_1v_p(g)+\operatorname{lambdaLoss}(h_2,b_1,p)\bigr),
\]
again in NNReal. Consequently beta_p is nonnegative for every
prime p. The finite-sum supplier in exists_isFitFamily gives
sum beta_p <= B0; in particular B0>=0.

This sign conclusion concerns this actual constructor. It does not
assert that the abstract IsFitFamily contract forbids a sharper
signed local bound.

For each prime let F_p be the same nonempty collection of
compatible fits and embeddings used in Sections 13--14. Define
\[
 e_{0,p}=\sup_{\jmath\in F_p}(-A_{p,\jmath})_+,\qquad
 \delta_{\min}=\sup_{U\ {\rm finite}}\sum_{p\in U}e_{0,p}.
 \tag{16.2}
\]
Thus delta_min is the least finite-subset allowance for the
unchanged native witness on exactly that family. The native
supplier bounds it, so it is finite. Do not replace F_p on one
side by a different set of permitted twists.

Since beta_p>=0, the specific sufficient bills already obtained
in Sections 13 and 14 satisfy pointwise
\[
 \begin{split}
 e_p&=\sup_{\jmath\in F_p}(dR\beta_p-A_{p,\jmath})_+
                                              \ \ge e_{0,p},\\
 e'_p&=\sup_{\jmath\in F_p}(\tfrac12dR\beta_p-A_{p,\jmath})_+
                                              \ \ge e_{0,p}.
 \end{split}
 \tag{16.3}
\]
Every valid total delta_joint or delta_prime for those respective
bills is therefore at least delta_min. This comparison permits
all native same-prime and cross-block credits. It does not compare
against the potentially larger convenient allowance delta_Q.

### 16.2. The explicit endpoint allowance exceeds its direction credit

Write k=k_src in this subsection only, and put
\[
 S=\sum_\tau w_0(\tau)>0,\qquad G=\log g.
\]
The literal endpoint weight has the following useful degree:
\[
 \boxed{\quad
 \ell=(k-1)S+
          f\bigl[m(2R-m)R^8-3R^2\bigr]\ \ge (k-1)S .
 \quad}
 \tag{16.4}
\]
This follows directly from rowParameter in
[IndexTypes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean)
and the endpoint auxPair in
[GoodIdempotent.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean).
Indeed R+1=k+m, h2=R^8, h=2R^8 and t=5R. At each tau the
nonzero positive-column jumps are
\[
 \begin{array}{c|c}
 \text{height}&\text{column multiplicity}\\ \hline
 k-1&w_0(\tau)+R^8-k/2\\
 k,\ldots,R-1&2R^8-1\\
 R&R^8-(5R+1)/2 .
 \end{array}
\]
The other positive-column multiplicities and all negative-column
multiplicities vanish at this definite endpoint. The source gap
bounds select these branches and make the entries nonnegative.
Summing height times multiplicity gives
(k-1)w0+[R^2-(k-1)^2]R^8-3R^2, proving (16.4).
The source inequalities m>=10000, 100m<=k, R+1=k+m and R>=3
make its extra polynomial term positive.

The literal jetSize and dirCost definitions in
[AdmissibleData.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean),
the bound w0<=2b in
[Weights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Weights.lean),
and nonnegativity of primeSum imply
\[
 \mathrm{dirCost}\le
              S\bigl(\log(2b)+G-\log\Omega\bigr).
 \tag{16.5}
\]
Here log(w0!)<=w0 log(2b). The nonnegative prime terms are
subtracted in dirCost; their sign follows from
lambdaClass_nonneg_and_abs_le in
[PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean).

Every omitted term in (15.10) is nonnegative, and d0=P.d>=2.
Consequently, for every permitted positive integer L,
\[
 b_B^\sharp(L)\ge\ell(4G-\log\Omega).
 \tag{16.6}
\]
The magnitude bounds in
[Magnitudes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean)
and IndexTypes.lean give
G>=20 log b and x^(-13)<=Omega<=1. Also x>=2: m>=10000
and m<=2 sqrt(x) already suffice. The two scale inequalities
log(x1)>=10^6 log x and log b>=10^6 log(x1) then imply
log 2+13 log x<=log b. In particular log b>0 and k>=2.
Combining these bounds with (16.4)--(16.6) yields
\[
 \begin{aligned}
 b_B^\sharp(L)-k\,\mathrm{dirCost}
 &\ge S\bigl[(3k-4)G-k\log(2b)+\log\Omega\bigr]\\
 &\ge S\bigl[(3k-4)G-2k\log b\bigr]\\
 &\ge(58k-80)S\log b\\
 &\ge18kS\log b>0.
 \end{aligned}
 \tag{16.7}
\]
No native scale has been substituted into this calculation.
For the older displayed bound (13.11), its term 8 ell log g
instead gives b_B-k dirCost>=58kS log b by the same estimates.

### 16.3. Compare complete height allowances

Restore k_src in the notation, and let
\[
 H_0=\alpha_{\rm phys}
                 +k_{\rm comp}g_\chi+2\delta_{\min}
 \tag{16.8}
\]
be the native-only sharp witness allowance for the unchanged
measured family. All possibly signed physical and metric terms
are retained in H0; none are assumed nonnegative.

For the paired/compressed construction of Section 13, using the
explicit basis of Section 15, put
\[
 \begin{split}
 C_{13}&=b_B^\sharp+2RB_0+g_\gamma\\
 &=b_B^\sharp-k_{\rm src}\mathrm{dirCost}
       +(2R+6k_{\rm src})B_0+10m x^{999}>0.
 \end{split}
 \tag{16.9}
\]
The literal reciprocal-gamma allowance is
heightLe_inv_heckeValueProd_div in
[HeckeValueHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/HeckeValueHeight.lean).
Equations (13.20), (16.3) and (16.7) give the exact difference
\[
 \boxed{\quad H_{13}-H_0
       =dC_{13}+2(\delta_{\rm joint}-\delta_{\min})\ge0.\quad}
 \tag{16.10}
\]

The M-only witness followed by the actual lift-volume height in
(14.13) has instead
\[
 C_{14}=b_B^\sharp
           +k_{\rm src}(\log b\,B_0-\mathrm{dirCost})>0,
 \qquad
 H_{14}-H_0=dC_{14}+2(\delta'-\delta_{\min})\ge0.
 \tag{16.11}
\]
The positivity follows from (16.7) and B0>=0. The original
coarse endpoint certificate obeys both comparisons as well.
The T-only witness of (14.10) measures a different family,
the native ratio times L_theta, so it is not a counterexample
to these same-family comparisons.

For the restored gain fit of recovery Section 22, retain its
prescribed owner-prime unit reading and write
\[
 S_{\rm nat}=\prod_b
       \bigl(P_{M,b}Q_b^{r_b}\Delta_bR_b\bigr)>0 .
 \tag{16.12}
\]
This is a positive rational number. Its exact same-family
native bill is delta_min=log den(S_nat). For this exact choice take
alpha_phys=log(prod_b D_{o,b}), the rational physical baseline,
rather than a larger permitted upper bound. With
P_E=prod_b P_{E,b}, the sharp native forward allowance is
\[
 H_0=2\log P_E+2\log\operatorname{num}(S_{\rm nat}).
 \tag{16.13}
\]
Thus combining that particular native witness with its existing
inverse reading of height -2 log P_E yields the nonnegativity
of log num(S_nat). This is the unsigned-baseline/denominator
identity already recorded in recovery Sections 22.4--22.6.
P_M remains in S_nat: removing it changes its sharp finite
denominator bill. The present source additions are dominated by
this same sharp certificate, not merely by a comparison in which
the native metric-denominator credit has been discarded.

The comparison is unchanged after adding the same unserved,
rank-zero, pivot and conversion terms to both sides. For the
original liftedGx normalization, an extra height E>=0 worsens
the resulting lower-bound allowance by exactly
3E/(c_nat k_nat |Top|). In particular the dC portion contributes
3|P|C/c_nat, as in Section 13.8. The fixed population and its
complement count have not changed.

This proves a precise limitation of the currently chosen
certificates. It does not show that the actual endpoint Gram
is as large as b_B or b_B^sharp, that every local source
valuation requires the nonnegative beta envelope, or that a
different joint native arithmetic argument cannot give the
required estimate. It also does not reopen the already proved
source-backed native scalar bounds. What it excludes is
obtaining a stronger same-family height certificate merely by
combining these particular endpoint upper bounds, this actual
nonnegative fit envelope, and the supplied reciprocal-gamma
or inverse-lift-volume heights.

An independently proved tighter bound on delta_joint or delta_prime
could still contain useful arithmetic information: (16.3) would
then also bound delta_min. The domination calculation does not
preclude proving such a bound from further source arithmetic.

### 16.4. The algebraic-generator proposal with the same input certificate

The algebraic-generator proposal in Section 17 replaces the integer
standard-data scale in Section 15. Its explicit bound (17.8) has
the form
\[
 b_B^\pi(L)=B_{\rm other}
      +6M_W\log C_{\rm bas}
      +\sum_{\tau,i}\log(w_{\tau i}!)
      +\ell(G+2\log d_0-\log\Omega),
 \qquad B_{\rm other}\ge0.
 \tag{16.14}
\]
The remaining terms include its class counts, projector norm,
finite datum clearing, vacuum estimate and positive-L terms.
This subsection compares that displayed certificate subject to
the actual standard-data membership (17.3) and the application
of Parameters.norm_jet_le_of_isAdmissibleComb in (17.7), with
the prescribed datum and scale and all required conjugates.
It does not itself establish those normalization, finite-place
or operator-theorem hypotheses. In particular it retains the
same generic short-input allowance
M_W=fR+boxes(kappa,R) and C_bas=6N_E(fR)^2 from Section 13.

For this finer clearing factor the factorials, rather than merely
their nonnegativity, should be retained. Put
F0=sum_tau log(w0(tau)!). The definition of diagramWeight in
[ZerosCostDegree.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/Algebra/ZerosCostDegree.lean)
and the jumps in (16.4) show that the first k-1 rows at every tau
have the common weight
\[
 w_{\tau i}=w_0(\tau)+2mR^8-\frac{7R-k+1}{2}
                 \ge w_0(\tau)\qquad(0\le i<k-1).
 \tag{16.15}
\]
Thus their factorial terms contribute at least (k-1)F0.
The input degree excludes exactly the height-R contribution:
\[
 \begin{aligned}
 \mathrm{boxes}(\kappa,R)
 &=\ell-fR\left(R^8-\frac{5R+1}{2}\right)\\
 &=(k-1)S+
 f\left[(m(2R-m)-R)R^8-\frac{R(R-1)}2\right]\\
 &\ge(k-1)S.
 \end{aligned}
 \tag{16.16}
\]
The source rank and gap inequalities used in (16.4) make both
remainders nonnegative. Hence M_W>=(k-1)S.

Use the sharper form dirCost<=F0+S(G-log Omega) of (16.5).
Equations (16.14)--(16.16), ell>=(k-1)S and d0>=2 give
\[
 \begin{aligned}
 b_B^\pi-k\,\mathrm{dirCost}
 &\ge6(k-1)S\log C_{\rm bas}-F0-S(G-\log\Omega)\\
 &\ge S\left[6(k-1)\log C_{\rm bas}
                   -\log(2b)-G+\log\Omega\right]\\
 &\ge S\left[6(k-1)\log C_{\rm bas}-24\log b\right].
 \end{aligned}
 \tag{16.17}
\]
The last step uses the upper bound G<=22 log b from
Magnitudes.lean, as well as log 2+13 log x<=log b.
The actual scale condition 100 log log b<=log x implies
log b<=x^(1/100)<=sqrt(x)<=m. Since 100m<=k, it follows
that k>=100 log b. Also C_bas>=6 and k>=2, so
6(k-1)log C_bas>=3k and 24 log b<=0.24k. Therefore
\[
 \boxed{\quad b_B^\pi(L)-k\,\mathrm{dirCost}\ge2kS>0.\quad}
 \tag{16.18}
\]

Consequently the complete comparisons (16.10)--(16.11) extend to
this proposed finer certificate when it uses the same input
bound and actual nonnegative beta supplier. The finer scalar
normalization is a real reduction in the analytic allowance.
The explicit generic short-input cost nevertheless prevents
these displayed upper bounds from leaving a negative additional
source allowance. No assertion about the minimal possible norm
of this frame, a different fixed input tuple, or a sharper
arithmetic bound on its determinant follows.

## 17. Use the actual algebraic level generator in the endpoint normalization

The rational clearing in Section 15 is not forced by the source
datum. The actual auxiliary datum is a sum of integral finite
translates of a datum modulo MQ, and the source's admissible-sum
theorem accepts the algebraic generator piGBar of M. This gives a
stronger actual endpoint certificate. The short input basis and
its cost remain; no final native budget comparison is asserted.

All references are pinned to
72fead102f663d5c7a407964a13dc0cf9d977207. This is a paper
composition, not a separately checked Lean theorem.

### 17.1. The exact finite normalization

Keep R,n=6R,q_H=Rn,f,g,ell,v,t,d_0,Omega and the fixed projected
short basis psi_i from Sections 13 and 15, with
\(f=\#\Phi=\mathrm{numInfPlaces}(E)\). Let pi denote the
complex image of D.piG in the imaginary quadratic field P.K.
Its conjugate piBar maps to D.piGBar in E. Set

\[
 A_\pi=g^{f q_H},\qquad
 \boxed{\quad c_\pi=A_\pi v^{q_H}
                         (\overline\pi d_0t)^\ell.\quad}
 \tag{17.1}
\]

Every factor is fixed before choosing the prime, embedding or
twist, and is nonzero. The actual input tuple and output are

\[
 Y_i^\pi=\frac{c_\pi N_WI_W}{\beta_h}
                       \operatorname{ofAlgForm}(\psi_i),
 \qquad
 B_{\vartheta,i}^\pi=u_\vartheta Y_i^\pi
                         =c_\pi\mathcal K_\vartheta\psi_i.
 \tag{17.2}
\]

To prove its uniform finite integrality, first use
AuxPair.upsilon_eq_sum in
[AuxiliaryPair.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Forms/AuxiliaryPair.lean).
It writes the actual auxDatum, originally represented modulo
M^2Q, as the sum over TwistGL_R of the datum with levelIndicator
modulo MQ, translated by the source points twistLift(A). All
these points lie in K_f.

Apply isAdmissibleComb_name in
[IntegralVacuum.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/IntegralVacuum.lean)
to the point datum on Hom(I_R,I_n), with algebraic argument
g_alg=D.piGBar, modulus MQ and q equal to the twist conductor
norm. Its hypothesis g_alg*q in MQ follows from span_piGBar and
the conductor norm's membership in Q. The input residue function
is an indicator, so is integral away from q.

The literal conclusion has denominator
\(\operatorname{Norm}_{E/\mathbb Q}(M)^{q_H}=A_\pi\)
and translates x for which pi*x is integral away from q. The
conjugation is essential: the theorem uses star(g_alg), hence
the standard-data parameter is **piG**, not piGBar. The norm
equality is Data.absNorm_piGBar in
[PairTensorData.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/PairTensorData.lean).
The same algebraic argument is already used in
[GoodDatumExists.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean).

At every p prime to q, multiply by A_pi and use the definition
of standardData, with the vacuum normalized by v^q_H. This puts
the point datum in standardData_piG. The theorem
pairWeil_mem_standardData in
[ConjugatesOfJets.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/ConjugatesOfJets.lean)
preserves that module under each twistLift(A), since it is in K_f.
Closure under finite sums therefore gives

\[
 A_\pi v^{q_H}\mathrm{auxDatum}_\vartheta
                            \in\mathrm{standardData}_{\pi_G}
 \tag{17.3}
\]

at every required embedding. No division by the order of TwistGL
is used, so no such denominator is omitted.

Now norm_jet_jetSeries_le_one at delta=piG uses scale
star(delta)*d_0*t = piBar*d_0*t. Integral Schur coefficients and
degree-ell homogeneity identify its cleared kernel with exactly
c_pi times the raw scale-one kernel. The actual K_W invariance,
free source class sum and input gauges from Section 13 prove

\[
 B^\pi_{\vartheta,i}\in\mathrm{integralForms}_\iota
 \quad\text{for every }p,\iota,\vartheta
                    \text{ with }p\nmid q_\vartheta.
 \tag{17.4}
\]

Thus the B-normalizers are still the identity, at all the
required places simultaneously. This is another fixed basis of
the same actual good endpoint space; it preserves its original
metric and full range. The comparison gamma and compressed
operator are unchanged.

### 17.2. The trivial-twist datum has combination mass one

At the trivial twist Q is empty, TwistGL has one element, and
levelIndicator modulo M is the indicator of the inclusion matrix.
The residue maps at the chosen places identify that unique
matrix by the Chinese remainder theorem. Thus, for every
automorphism sigma,

\[
 \sum_x|\sigma(\mathrm{levelIndicator}_1(x))|=1.
 \tag{17.5}
\]

Equivalently, AuxPair.levelIndicator_support_and_normSq in
[CharacterLiftNorm.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CharacterLiftNorm.lean)
gives sum of squared values one here; all its values are zero or
one. Use the B=1 conclusion of isAdmissibleComb_name directly.
This gives admissible-combination mass one for
\(v^{q_H}\mathrm{auxDatum}_1\), before multiplying by the
finite clearing factor A_pi. Weakening its translation and
coefficient-integrality restrictions to the unrestricted
Archimedean operator contract does not change this mass.

There is also an exact all-conjugate scale identity. The theorem
Data.norm_map_star_piG_sq in
[SizeEstimates.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean)
states
\[
 |\sigma(\overline\pi)|^2=g.
\]
Thus the actual operator estimate has
\[
 u_\pi=\log\frac{g d_0^2}{\Omega},
 \tag{17.6}
\]
uniformly over sigma. This uses the source theorem on the
quadratic-field element; it does not assume arbitrary complex
automorphisms commute with conjugation.

### 17.3. The improved explicit Gram allowance

Use the same diagram rows w_(tau,i), with total weight ell, and
any fixed positive integer L. The second conclusion of
Parameters.norm_jet_le_of_isAdmissibleComb in
[MemberKernels.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MemberKernels.lean)
now gives square-root Weyl-norm multiplier

\[
 A_\pi\exp\left(
 P.c(P.N_1(s)q_H+1)^2+f q_H\log(2L+2)
 +\frac12\left[
 \frac\ell L+\sum_{\tau,i}\log(w_{\tau i}!)
                         +\ell u_\pi\right]\right).
 \tag{17.7}
\]

Sum the original m_W source classes, use the projected input
bound |G|^4 C_bas^(6M_W), and sum the at-most-m_V target classes.
Exactly as in Section 15, the actual B_1 column squared norms at
every sigma are bounded by exp(b_pi(L)), where

\[
 \boxed{\begin{aligned}
 b_\pi(L)={}&
 \log m_V+2\log m_W+4\log|G|+6M_W\log C_{\rm bas}\\
 &+2f q_H\log g+2P.c(P.N_1(s)q_H+1)^2
                      +2f q_H\log(2L+2)\\
 &+\frac\ell L+\sum_{\tau,i}\log(w_{\tau i}!)
                         +\ell\log\frac{g d_0^2}{\Omega}.
 \end{aligned}}                                        \tag{17.8}
\]

The integer norm denominator A_pi is responsible for the
2f q_H log g term. The period and vacuum scalars occur exactly
once in (17.1) and are covered by the literal semilinear operator
estimate. Neither is separately assumed to have height zero.
The input short-basis cost, its projection, both class counts,
all weight factorials and the original Weyl metric remain.

The covolumeSq_le then norm_map_det_gram_le passage gives actual
all-conjugate Gram allowance d*b_pi(L) for d columns in full
source copies. It can replace d*b_B in the corresponding valid
height comparisons, using this explicit fixed endpoint basis.
Native finite credits and external scalar contributions retain
their original scope and normalization.

Compared with the rational certificate (15.10), this algebraic
choice reduces 12f q_H log g to 2f q_H log g and the leading
weight-normalization term 4ell log g to ell log g. The separately
proved source-only sanity check still requires
b_pi(L)+4R B_0+g_gamma>=0 whenever all these contracts apply.
This section does not infer an actual norm lower bound or settle
the remaining same-family native allowance. In particular, its
retained short-basis term 6M_W log C_bas must still be paid.
