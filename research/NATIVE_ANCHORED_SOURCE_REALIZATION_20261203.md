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
closed here. No claim of full native signed closure or new Lean
verification is made.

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
