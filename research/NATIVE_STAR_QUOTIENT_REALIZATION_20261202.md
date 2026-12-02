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

This does not prove the full physical NNS replacement. In particular,
the actual source twist has not been shown to change the native depth
profile as required. The checked nonterminal source construction and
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
improved measured comparison. A proof connecting the genuine source
arithmetic action to the calibrated native amplitude change, with the
original allowed costs and complete population, is still required.
