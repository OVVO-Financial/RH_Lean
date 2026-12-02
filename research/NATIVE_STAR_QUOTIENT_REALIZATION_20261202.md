# A common integral quotient for the original retained stars

## Status and scope

This proves a concrete improvement to the common realization in
`NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md`, §§12.5 and 18.3.
An original rank-r star can be mapped to r actual independent source
columns, without allocating an additional independent source column to
its anchor. The map is integral and common to the two depth profiles.
Its relative determinant is the existing all-ones-anchor reading, with
the existing angular error. Sparse rank-r projections and the cofactor
sum were already known; the new construction is the common dense
difference quotient and its Hasse realization.

The source candidate is `research/NativeStarQuotientRealization.lean`.
It has a dedicated warnings-fatal native build, dependency/axiom audit,
and fresh kernel replay in `.github/workflows/native-star-quotient.yml`.
Until that workflow passes on the exact revision, these declarations
are submitted proof source, not a Lean verification receipt.

This does not prove the full physical NNS replacement. The direct
fitted-profile route still lacks the identification of the actual
source twist with the prescribed native depth change. The alternative
in section 7 does not require that particular identification. The
checked nonterminal source construction and
the previously established source-derived scalar bounds remain intact.
No new assumed-bound endpoint or terminal RH import is used here.

## 1. An integral quotient with the exact anchored reading

For one original block, let its r+1 nonempty layers be indexed by
0,...,r. The literal `SlotProjector.starColumn` amplitudes are

\[
S_D e_j=D_j e_j-D_0e_0,\qquad 1\le j\le r,
\]

where all D_i are positive integers. Define the common integer map

\[
R:\mathbb Z^{r+1}\longrightarrow\mathbb Z^r,
\qquad (Rx)_j=x_j-x_0.
\]

It is independent of D. Its kernel is the constant layer direction,
and z -> (0,z) is an integral section. Direct multiplication gives

\[
K_D=RS_D=\operatorname{diag}(D_1,\ldots,D_r)+D_0\mathbf1\mathbf1^T.
\]

Subtract the zeroth row of the original anchored matrix [1,S_D] from
every other row. The result is block upper triangular, with upper-left
entry 1 and lower-right block K_D. The already proved
`TrueZeroSchur.amplitude_det` therefore gives

\[
\boxed{\det K_D=Q_D:=\sum_{i=0}^r\prod_{j\ne i}D_j>0.}
\]

Here Q_D is a cofactor sum, not a physical metric scalar. When r=0,
both the empty determinant and Q_D equal 1. Rank-zero arithmetic
factors still remain in their original external scalar ledger.

Thus the restriction of R to the original star is injective over the
rationals and reals. It is not generally unimodular: its determinant
is Q_D, and inversion can introduce denominators.

The exact quotient norm is sqrt(r+1) for r>=1, since
RR^T=I+11^T. Equivalently,

\[
\sum_{j=1}^r(x_j-x_0)^2
\le(r+1)\left(x_0^2+\sum_{j=1}^rx_j^2\right).
\]

The difference of the two sides is
(x_0+sum_j x_j)^2 + r sum_j x_j^2 - (sum_j x_j)^2,
which is nonnegative by Cauchy--Schwarz. This norm statement is a
paper calculation; it is not one of the new Lean roots.

## 2. The actual physical Hasse map

Keep the original address set and every layer. Let E repeat each layer
coordinate on those addresses, T be the original integer Hasse
translation, and P read one existing address in each nonempty layer.
Set J=TE and L=PT^{-1}. The existing physical inverse theorem gives
LJ=I. Both L and R are integer matrices common to every depth profile.

Choose r independent actual short source rows Y. The map

\[
\mathcal F=YRL
\]

then satisfies the exact identity

\[
\boxed{\mathcal F(JS_D)=YK_D.}
\]

The new Lean `physicalQuotient_columns` instantiates this with the
original `PhysicalJet.profile`, its actual translation by -1, and
the original `columns (bands h v) D`. `source_realization` proves the
matrix identity over every commutative ring, including the source's
complex scalar field. No geometric or height premise occurs in it.

Each column of YK_D is an integer linear combination of the same Y.
Consequently, whenever Y is selected from the actual short family,
the existing source integral-span theorem applies at its same index
allowance. This is a forward integer-recombination statement. It
does not assign that source allowance to a different native budget,
and it does not assert that K_D^{-1} preserves any integral lattice.

For a complete block population, use block-diagonal R,L,K_D and a
joint choice of N=sum_b r_b independent source rows. The previous
one-extra-source-direction-per-block overhead is absent. The actual
capacity and near-full-source dimension inequalities still have to be
met for that N. No free choice of N is made after fixing a population.
Pivots, unserved labels and rank-zero scalar terms stay in their
existing complete-population ledger.

The domain here is the direct sum indexed by the original block and
row labels. Distinct labels remain distinct summands even when their
physical address values coincide. Independent source choices for those
labels define a map on this direct sum. This does not establish one
common operator on the overlapping physical-address ambient, or a
factorization through the identification of coincident slots.

### 2.1. Keep both sectors of the original doubled observation

For the actual high-prime profiles D,E and their common maximum M,
all depth amplitudes are odd once x>4. The two integer matrices K_M
and K_D therefore agree modulo 2 entrywise: diagonal entries are even
and off-diagonal entries are odd. Consequently the literal four-sector
coefficient matrix

\[
O(K_M,K_D)=\frac12
\begin{pmatrix}K_M+K_D&K_M-K_D\\K_M-K_D&K_M+K_D\end{pmatrix}
\]

is integral, and its determinant is Q_M Q_D. Apply the same decoder
RL on both output sectors of the original observation matrix. Direct
block multiplication gives

\[
\operatorname{diag}(RL,RL)O(JS_M,JS_D)=O(K_M,K_D).
\]

Thus a doubled original block uses 2r actual source rows and the
integer coefficient matrix O(K_M,K_D). The unsigned profile M is
retained; its cofactor Q_M is included in the determinant cost. No
unpriced rational diagonalization or omitted factor of 2 is used for
finite integrality. The determinant identity can be checked over the
rationals by the usual plus/minus change of coordinates. This is a
paper extension of the nine single-star Lean roots.

## 3. Exact relative volume and the original angular price

For any fixed independent source frame Z, real or complex,

\[
\det\operatorname{Gram}(ZK_D)
=\det\operatorname{Gram}(Z)Q_D^2.
\]

Thus the source Gram cancels between two depth profiles at the same
source twist:

\[
\frac12\log\frac{\det\operatorname{Gram}(ZK_D)}
                       {\det\operatorname{Gram}(ZK_E)}
=\log Q_D-\log Q_E.
\]

This is exactly `anchorVolume S D - anchorVolume S E` in the original
counting metric. If the original layer sizes are l_i and 0<m<=l_i,
the existing `SignSchurHandoff.anchor_relative_price` yields

\[
\left|\log Q_D-\log Q_E-
 (\operatorname{logVolume}(S,D)-\operatorname{logVolume}(S,E))\right|
\le\frac12\left(\log\sum_i l_i-\log m\right).
\]

The new real-matrix Lean declarations `realized_gram_det`,
`realized_relative` and `realized_relative_price` establish these
identities and the original error payment. Their nonzero-Gram premise
expresses independence; it is not an assumed signed inequality. The
complex determinant identity follows by the same conjugate-transpose
calculation, but that extension is not claimed as a new compiled root.

## 4. A sharper source norm comparison (paper proof)

If r actual selected short rows each have squared norm at most exp(h)
at each conjugated source realization, Hadamard and the square
integer matrix K_D give

\[
\det\operatorname{Gram}_{\sigma}(\Theta_1YK_D)
\le e^{rh}Q_D^2.
\]

Put H=J^*J for the actual physical Hasse layer frame. Adding the
existing constant anchor to the star and taking its Schur complement
gives

\[
\det H\,Q_D^2
=\det\operatorname{Gram}(J[\mathbf1,S_D])
\le\|J\mathbf1\|^2\det\operatorname{Gram}(JS_D).
\]

Therefore

\[
\boxed{
\det\operatorname{Gram}_{\sigma}(\Theta_1YK_D)
\le e^{rh}\frac{\|J\mathbf1\|^2}{\det H}
                 \det\operatorname{Gram}(JS_D).}
\]

The extra logarithmic price is log||J1||^2-log det H per block,
not that price multiplied by r. For J=TE, the existing Hasse norm
bound gives ||J1||^2<=U^4 |Omega| and the positive integer Gram has
det H>=1. An upper price is consequently 4 log U+log|Omega| per block.
For original disjoint counting layers, the exact factor is
(sum_i l_i)/(prod_i l_i). A physical positive metric scalar Q still
contributes Q^{-r}; no class or factorial scalar is discarded.

This argument concerns the positive Gram in each actual conjugated
realization. It does not require an arbitrary complex automorphism to
commute with complex conjugation.

## 5. Exact price of an additional profile action (paper proof)

This is distinct from the forward integer realization above. Suppose
r>=1 and D_0,...,D_r are pairwise coprime positive integers, as for
the original distinct-prime-power depths. Let E_i be positive integers.
Consider the rational coefficient action

\[
A=K_EK_D^{-1},\qquad
P_D=\prod_{j=1}^rD_j,\qquad c_j=P_D/D_j,
\]

\[
h_j=E_0D_j-D_0E_j,\quad
g=\gcd(Q_D,h_1,\ldots,h_r),\quad q=Q_D/g.
\]

Then its exact integral preimage on the primitive coefficient lattice is

\[
\boxed{\{z\in\mathbb Z^r:Az\in\mathbb Z^r\}
=\{z:q\mid\sum_jc_jz_j\},\qquad[\mathbb Z^r:\{z:Az\in\mathbb Z^r\}]=q.}
\]

Proof: pairwise coprimality gives gcd(Q_D,D_i)=1 for every i, by
reducing the cofactor sum modulo D_i. The rank-one inverse formula gives

\[
Q_DD_i(Az)_i=E_iQ_Dz_i+h_i\sum_jc_jz_j.
\]

All denominators of A divide Q_D, since A=K_E adj(K_D)/Q_D. Hence
integrality is equivalent to Q_D dividing every h_i sum_j c_jz_j,
which is equivalent to q dividing that sum. Each c_j is coprime to
Q_D, so the map z -> sum_j c_jz_j mod q is surjective. Its kernel
has index q.

For an explicit optimal recombiner, choose a c_1=1 mod q and take
the columns q e_1 and e_j-a c_j e_1 for j>=2. Their matrix U is
integral, det U=q, and AU is integral. Thus the exact local charges
are v_p(q) log p, with total log q. This is one cyclic charge, not
an r-fold charge. When some h_i=0, the gcd formula avoids any
ambiguity about the valuation of zero.

For D=(2,3), E=(2,9), the action is [11/5] and q=5. It does not
preserve Z, but it already sends the original image 5Z into 11Z.
Accordingly, this q must not automatically be charged to the
retained image K_D Z^r: A(K_D z)=K_E z is integral without any
additional clearing. An application must identify its actual lattice.
This example is not a counterexample to the calibrated native family.

## 6. The remaining arithmetic identification

For the literal source chain, linearity gives

\[
\Theta_\vartheta(YK_D)=(\Theta_\vartheta Y)K_D.
\]

It does not change K_D into K_E. Across source twists the exact ratio is

\[
\frac{\det\operatorname{Gram}(\Theta_\vartheta YK_D)}
     {\det\operatorname{Gram}(\Theta_1YK_E)}
=\frac{\det\operatorname{Gram}(\Theta_\vartheta Y)}
       {\det\operatorname{Gram}(\Theta_1Y)}
 \left(\frac{Q_D}{Q_E}\right)^2.
\]

The source volume ratio remains present. On a proper selected span it
is a restricted ratio, not automatically the full source volume.
Defining a new map with coefficient action K_E K_D^{-1} does not prove
that it is the actual qualified source twist. Its determinant Q_E/Q_D
must also remain in both its real and finite-place accounting.

The new quotient removes a specific rank overhead and provides an
improved measured comparison. A fitted action is one possible route to
the direct physical replacement. It is not a necessary condition for
every source-derived argument: the next section applies the source
comparison directly to the quotient images instead.

## 7. Cancellation on the actual source images (paper proof)

This is an alternative witness construction for the source comparison,
not an invocation of its final scalar inequality. It retains the actual
source theta maps and does not use K_E K_D^{-1}. It still relies on the
source lower-volume theorem; it is not an independent native proof of
that theorem or an identification of its metric with the physical one.

Write d for the source row dimension, m for its lift count, H for its
main height, B for its budget, L=(log b)B, and rem for its actual
prime remainder. Let n_0 be the dimension of the selected actual
short-image span. Suppose the unchanged retained rank satisfies
(1-4/b^2)d<=n<=n_0. Choose n independent members Y of that actual
short spanning family, and put K=direct_sum_b K_{D,b},
A_D=sum_b log Q_{D,b}. For the doubled observation use the integral
coefficient blocks in section 2.1 instead, count 2r per block, and
include both log Q_M and log Q_D in A_D. The same calculation follows
from their exact determinant product.

The source upper bound and the integer-span index supplier give

\[
V_D\le n(H-m\,\mathrm{rem}+L)+2A_D,
\qquad \delta\le5d\log(1+b^2)B.
\]

The actual quotient images YK are independent because K is invertible.
The literal `Data.integral_forms_long` therefore applies to those same
images:

\[
d(H-3L)\le V_D+2\delta.
\]

Set h=H-m rem+L. The source's independently proved crude estimate is
-h<=b^2 x^99, and the quota gives d-n<=4d/b^2. Combining the two
volume inequalities, with no change of family between them, yields

\[
\boxed{m\,\mathrm{rem}
\le4L+4x^{99}+\frac{2A_D}{d}
             +10\log(1+b^2)B.}
\]

The added term is paid directly from the actual depths. At p>=sqrt(x),
c=floor(sqrt(x))<=p and
beta_p<=d_p<=floor(cx/p)<=x. Since p<=x,
log D_i<=x log x. For every r>=1, r+1<=2^r, so

\[
Q_D\le(r+1)e^{r x\log x},\qquad
\log Q_D\le r(x\log x+\log2).
\]

The same bound is zero for r=0. Summing gives
A_D<=n(x log x+log2)<=d(x log x+log2). Thus

\[
m\,\mathrm{rem}
\le4L+4x^{99}+2x\log x+2\log2+10\log(1+b^2)B.
\]

For the actual source scales log b=x^epsilon and B=f a(log b)^3
with f>=1 and a>=xb, this is eventually at most (log b)^2 B.
Indeed log(1+b^2)<=3 log b for b>=2; the logarithmic terms are
at most 34(log b)B, and the polynomial terms are at most 8x^99
for x>=2. The ratio 34/log b tends to zero, and
8x^99/((log b)^2 B)<=8x^98 exp(-x^epsilon)/(log b)^5 also
tends to zero. Each is eventually at most one half.

For families satisfying these hypotheses, this proves the same eventual
remainder scale on their actual quotient images. The known m>=sqrt(x)
normalization and the existing arithmetic
return can then be applied. The complete certificate calibration still
includes all original unserved, pivot and rank-zero scalar terms.

### 7.1. A stronger selection margin at the original source index budget

The literal enough-forms theorem by itself gives no guaranteed room
to round its attained rank to a multiple of a native block population.
The following refinement uses the source's actual extra spreading slack.

Let c_col=dim V>0, d=dim W>0, and assume IsSpread(B_s,eta/4), eta>0.
For F of codimension q, some translate enlarges F by dimension

\[
\Delta\ge c_{\rm col}\left(\frac q{2d}-\frac\eta4\right).
\]

Use exactly the source's potential
psi(F)=5d log(1+q/(eta d)), and choose a maximal span among finite
t satisfying |t|c_col+psi(span t)<=5d log(1+eta^{-1}).
The empty set is admissible with equality.

If q>2eta d, write a=eta d and q'=q-Delta. Since log u<=u-1,

\[
\psi(F')-\psi(F)
\le-\frac{5d\Delta}{q+a}
\le-c_{\rm col}\frac{5(q/2-a/4)}{q+a}
\le-c_{\rm col}.
\]

The last inequality already holds for q>=3a/2. The span grows
strictly, and the cardinal cost rises by at most c_col, contradicting
maximality. Thus one obtains, with the ORIGINAL cardinal budget,

\[
\boxed{\dim\operatorname{span}t\ge(1-2\eta)d,
\qquad |t|c_{\rm col}\le5d\log(1+\eta^{-1}).}
\]

The pinned source's exact mixed-moment theorem in
`New/Filling/Moments.lean` has error (19/2)b^{-4}.
`ramifyingOp_finrank_comap_and_short` in
`New/Columns/ChainValuation.lean` adds f/(N-1), using
`card_piPlaces=f`. For the admissible scales, f<=b eventually and
N-1>=b^9. For b>=7 their sum is at most (4b^2)^{-1}.
Apply the preceding argument with eta=b^{-2}. It gives

\[
n_0\ge(1-2/b^2)d,\qquad
|t|c_{\rm col}\le5d\log(1+b^2).
\]

There is no inflation to log(1+2b^2), and integer recombination
preserves the same original source finite-index allowance.

### 7.2. Exact scope of the native rank choice

Let s>0 be the actual retained rank per original repetition. If
s<=2d/b^2, choose the permitted original positive row parameter
n_tr=floor(n_0/s). Then n=s n_tr<=n_0, n_0-n<s, and

\[
n\ge(1-4/b^2)d,
\]

which is the literal lower-volume quota. The existing exponential
source dimension lower bound and polynomial native per-repetition
bound give s<=2d/b^2 eventually, when their parameters are matched
as stated in the earlier rank calculation.

This is a construction using the original free repetition parameter.
It does not change a previously fixed row count, and it uses the direct
sum behind the original determinant product, not the overlapping
shared-address rank. Positivity s>0 must also be established for the
chosen original population. For stars, it requires a site with at
least two partners; the exact incidence count gives the sufficient
condition |Top||P|>|occupied|. Neither repetition nor this argument
proves that condition for an arbitrary population.

Sections 7 and 7.1 establish the displayed comparison and improved
selection at paper level under their stated hypotheses. Section 7.2
supplies a permitted rank choice once s>0 and the matched source/native
parameter bounds hold. Those prerequisites have not been discharged
here for every original population. None of these source-valued
statements is included among the nine new native Lean roots. The full
physical NNS replacement in the original nominal metric remains open.
