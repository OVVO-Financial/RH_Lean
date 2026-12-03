# Native selected capacity twists and signed saturated pairing determinants

## Result and boundary

We construct a finite selected twist family in the original native
two-sector physical rows. On the preexisting native marked layer lattice,
a fixed decoder pairing has exterior norm exactly one. Its determinant
on the saturated selected graph reads the original signed depth
difference. Restoring all omitted pivots, rank-zero blocks and unserved
prime incidences gives exactly the calibrated complete rational product.

For the complete quantity defined in section 7, the result is

\[
 \mathcal C_{\rm native}(x)
 =-\frac6c\log R_{\rm full}(x),\qquad
 |\mathcal C_{\rm native}(x)-G_z(x)|
 \le C\sqrt{x}\log x.
\]

In particular this proves the signed lower comparison
\(\mathcal C_{\rm native}(x)\ge G_z(x)-C\sqrt{x}\log x\).
It is a lower comparison with the actual calibrated reading, not an
independent small upper bound for that reading.

There is also a concrete obstruction to using this graph as the completed
forward-height supplier: section 9 proves a lower bound on its intrinsic
height containing the positive depth mass, and an exact formula showing
that this cost survives restoration of every outside factor. The economical source
theta-image estimate belongs to a different space. No identification of
these spaces, their local lattices, their fit selectors or their retained
rank has been proved. Thus the exclusive
[NNS forward-height contract](NATIVE_RETAINED_FORWARD_HEIGHT_CONTRACT.md)
remains open.

The algebraic Lean implementation is
[NativeCapacityGraphPairing.lean](NativeCapacityGraphPairing.lean).
Its exact proof revision and verification status are recorded in
[NATIVE_CAPACITY_GRAPH_PAIRING_RECEIPT_20261203.json](NATIVE_CAPACITY_GRAPH_PAIRING_RECEIPT_20261203.json).
The selected-place saturation, full incidence recombination, calibration
composition, and height lower bound below are paper proofs with independent
review. The Lean receipt must not be read as their complete formalization.

## 1. Retain the actual original arithmetic data

Work at an original sufficiently large real scale \(x\), on its actual
host and complete block population. Put
\[
 c=\lfloor\sqrt x\rfloor,\qquad m=4\lfloor x/4\rfloor,\qquad
 P^*=\{p\text{ prime}:\sqrt x\le p,\ p+1\le x\}.
\]
Use the actual calibrated split-factorial integer \(J_{\rm cal}\) from
[SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md](SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md),
sections 3--5. This is the independently calibrated integer built there,
not a scalar chosen from the desired prime discrepancy. Its formula is
\[
 J_{\rm cal}=n^c\prod_{n<k<m}k^{b_k}(m-k)^{2c-b_k},
 \quad n=m/2,\quad b_k=\lfloor cH(k)\rfloor.
\]
Equivalently,
\[
 J_{\rm cal}=(n!(n-1)!)^c
   \prod_{n<k<m}\left(\frac{k}{m-k}\right)^{b_k}.
\]
with that note's fixed calibrated profile \(H\).

For every \(p\in P^*\), including the unserved primes, retain
\[
 d_p=\lfloor cx/p\rfloor-c,\quad h_p=v_p(J_{\rm cal}),\quad
 \beta_p=d_p-\lfloor d_p/6\rfloor,\quad
 \alpha_p=d_p-\lfloor(h_p-6)_+/6\rfloor,
 \quad\delta_p=\beta_p-\alpha_p.
\]
The established capacity estimates give
\[
 d_p/2\le\alpha_p,\beta_p\le d_p,\qquad
 \alpha_p\le2\beta_p,\quad\beta_p\le2\alpha_p.
\]
Use the original profiles
\[
 D_p=p^{\beta_p},\qquad E_p=p^{\alpha_p}.
\]
The complete fixed rational certificate is
\[
 R_{\rm full}(x)=\prod_{p\in P^*}p^{\delta_p}.
 \tag{1}
\]
Negative exponents are retained.

Let \(P\subseteq P^*\) be the actual original served labels. No unserved
prime is inserted as a new physical incidence. The complete calibration
already proved in
[NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md](NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md),
section 5, and
[NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md),
section 19.2, state
\[
 G_z(x)=-\frac6c\log R_{\rm full}(x)+O(\sqrt{x}\log x).
 \tag{2}
\]
Here the source is literally
\[
 G_z(x)=\sum_{1\le n\le\lfloor x\rfloor}
 \Lambda(n)(x/n-1)-x\log x+(1+\gamma)x,
\]
the original statementOCGz, including every proper prime power and the
Euler centering. The cited calibration uses constants uniform in real
\(x\), including the original floor and cutoff endpoints.

This paper composes that supplied calibration with a new concrete native
pairing construction. It does not describe the existing source-derived
scalar bounds as missing.

## 2. Explicit finite family and place selector

For each served odd prime \(p\), take the positive roots
\[
 u_p^\pm=\frac{2p+1\pm\sqrt{4p+1}}2
\]
of
\[
 u^2-(2p+1)u+p^2=0.
\]
They are algebraic integers, their sum is \(2p+1\), and their product is
\(p^2\). In the normalized valuation \(v_\nu(p)=1\), the two valuations
at any place above \(p\) are \(0\) and \(2\): both are nonnegative; they
sum to two; and they cannot both be positive because their sum is a
unit. At a place above a different prime both roots are units.

For a root \(u\) and its companion \(u'\), set
\[
 t_D=p^{\alpha_p}u^{\beta_p-\alpha_p},\qquad
 t_E=p^{\beta_p}u^{\alpha_p-\beta_p}.
 \tag{3}
\]
These are the existing polynomial capacity fits. For example, if
\(\alpha_p>\beta_p\), the first expression means
\[
 p^{2\beta_p-\alpha_p}(u')^{\alpha_p-\beta_p}.
\]
Capacity makes every exponent nonnegative. Both expressions are
integral at every finite embedding. When \(u\) is the unit root,
\[
 v_\nu(t_D)=\alpha_p,\qquad v_\nu(t_E)=\beta_p.
 \tag{4}
\]
At the companion root their valuations are \(2\beta_p-\alpha_p\) and
\(2\alpha_p-\beta_p\), still nonnegative.

The formal capacity definitions and proofs are in
[NativePairedPositiveProfile.lean](NativePairedPositiveProfile.lean),
using the positive roots of
[NativePositiveTwist.lean](NativePositiveTwist.lean).

Choose once, at this scale,
\[
 K_x=\mathbb Q(\sqrt{4p+1}:p\in P),\qquad
 \Theta_x=\{1\}\cup\{(p,+),(p,-):p\in P\}.
 \tag{5}
\]
This is a finite normal totally real coefficient field and a finite
family. At the baseline \(1\), use \(D,E\). At \((p,\varepsilon)\), apply
(3) at every original incidence with owner \(p\), using \(u_p^\varepsilon\);
leave all other incidences unchanged.

For each embedding above \(p\in P\), select the sign making its root a
unit. Use that same selected twist in both conjugate pairing slots.
All coefficients are totally real, so the paired embedding has the
same norm on them. At \(2\) and at every prime outside \(P\), select \(1\).

All lists and choices at scale \(x\) are fixed before any later averaging
endpoint \(T\). The selector tests a root's local unit property, not the
sign of the analytic residual.

This is a native algebraic capacity family. It has not been identified
with the pinned source Hecke-character family of type IsFitFamily.
Unramifiedness of the owner quadratic at its owner prime is not a
replacement for that source conductor and testedness contract.

## 3. The actual physical graph and the four-channel extraction

In one original block let the nonempty layers be indexed by
\(0,\ldots,r\), with distinct owner primes. Write
\[
 S_a e_i=-a_0e_0+a_ie_i,\qquad 1\le i\le r.
\]
Use the actual integer physical Hasse section and its existing common
decoder,
\[
 J:\mathbb Z^{r+1}\longrightarrow\mathbb Z^U,\qquad
 L:\mathbb Z^U\longrightarrow\mathbb Z^{r+1},\qquad LJ=I.
 \tag{6}
\]
They are the declarations in
[NativeSharedBoundaryQuotient.lean](NativeSharedBoundaryQuotient.lean);
the common decoder works at every original admissible width.

Define
\[
 F_\theta=\frac12
 \begin{pmatrix}
  J(S_{t_D}+S_{t_E})\\
  J(S_{t_D}-S_{t_E})
 \end{pmatrix},\qquad W_\theta=\operatorname{range}F_\theta .
 \tag{7}
\]
There are exactly \(r\) selected columns and the original two physical
row sectors. No anchor column is added.

To check that (7) comes from the existing observations, use their literal
definition
\[
 O(M,X)=\frac12
 \begin{pmatrix}M+X&M-X\\M-X&M+X\end{pmatrix}.
\]
If \(O_1,O_2\) denote its two column blocks, then
\[
 O_1(M,X)-O_2(M,X)=\binom X{-X}.
\]
With the fixed row sign flip \(\mathcal R=\operatorname{diag}(I,-I)\),
equation (7) is precisely
\[
 \frac12\{\mathcal R[O_1(JS_M,JS_{t_D})-O_2(JS_M,JS_{t_D})]
              +[O_1(JS_M,JS_{t_E})-O_2(JS_M,JS_{t_E})]\}.
 \tag{8}
\]
The same original unsigned profile \(M\) cancels in this identity.
The physical row sign flip preserves the original marked layer plane.

The original anchored block has marked rank \(2(r+1)\); this graph selects
rank \(r\). This is valid for the volume-comparison lemma at rank \(r\).
It does not prove the source near-full-row quota on the inherited
anchored realization. Original block labels remain distinct direct-sum
summands even if their numerical addresses or widths coincide.

## 4. Saturation at every selected place, including the prime two

For one star, deleting a row \(j\) gives determinant
\[
 \det(R_jS_a)=\pm\prod_{i\ne j}a_i .
 \tag{9}
\]
At a place above an owner prime, only its own row amplitude can be
nonunit, and that amplitude is integral. Deleting that row supplies a
unit maximal minor. At every other place all row amplitudes are units.
Thus every fitted unobserved star is primitive.

The actual section preserves its full maximal-minor ideal because
\(LJ=I\). This is exactly the result of
[NativePrimitiveSectionContent.lean](NativePrimitiveSectionContent.lean).
Stacking the two stars preserves a unit minor. At an odd selected prime,
the half-sum/half-difference row map in (7) is locally unimodular.
Consequently \(F_\theta\) and \(F_1\) are primitive integral frames in
their actual saturated image lattices:
\[
 I_r(F_\theta)=I_r(F_1)=\mathcal O_\nu.
 \tag{10}
\]

Let \(t_{\nu,\theta}\) be the logarithm of the maximal exterior-coordinate
norm, and \(d_\nu(\theta)=t_{\nu,\theta}-t_{\nu,1}\). At these selected
places,
\[
 t_{\nu,\theta}=t_{\nu,1}=d_\nu(\theta)=d_{\nu j}(\theta)=0 .
 \tag{11}
\]

At \(2\), the selected twist is \(1\). It is unnecessary and generally
incorrect to assert that every odd-owner twisted half-sum is integral
there. The baseline is integral and primitive: \(D_i,E_i\) are odd, and
one of
\[
 (D_i+E_i)/2,\quad (D_i-E_i)/2
\]
is odd for each leaf \(i\), since their sum is \(D_i\). Selecting that
leaf row in its corresponding sector gives a diagonal unit minor in
the coefficient graph. The split map \(J\oplus J\) preserves the ideal.
The determinant ratio and relative contents at the baseline selector
are zero. This treats every finite prime without assuming the
half-Hadamard transform is unimodular at two.

## 5. Fixed pairing and the full prescribed native marked lattice

Fix a pivot \(j\) before choosing a prime or embedding. Let \(R_j\) delete
that coordinate and let \(E_j\) insert the other coordinates. Set
\[
 Q_j=R_jL[I,-I],\qquad P_j=Q_j^{\mathsf T}Q_j.
 \tag{12}
\]
The pairing is a fixed integer matrix built from the actual decoder.

The preexisting anchored family, described in
[NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md](NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md),
section 1, is
\[
 X_D=(J\oplus J)C_D,\qquad \det C_D=Q_MQ_D>0.
\]
Its exact marked plane is therefore \(\operatorname{range}(J\oplus J)\).
Its saturated native lattice at any finite place is
\[
 \Lambda_{\rm mark}=(J\oplus J)\mathcal O_\nu^{2(r+1)}.
 \tag{13}
\]
If a vector in this plane is integral in the original physical lattice,
applying \(L\oplus L\) proves its coefficient vector is integral. This
proves equality in (13), not just containment.

The explicit integral section
\[
 \mathcal S_j z=(JE_jz,0)
\]
lies inside (13), and
\[
 Q_j\mathcal S_j=I_r,\qquad
 \mathcal S_j^{\mathsf T}P_j\mathcal S_j=I_r.
 \tag{14}
\]
Integral Cauchy--Binet in both slots shows that the ideal of all
\(r\)-minors of the marked pairing is the unit ideal. Hence its
natural exterior pairing norm is exactly one:
\[
 \|\bigwedge^rP_j\|_{\nu,\rm mark}=1,\qquad L_{\nu,r}=0.
 \tag{15}
\]
This computes the larger marked-lattice norm, not the determinant on
the selected graph.

On a smaller integral native marked sublattice containing the graph,
restriction proves norm at most one. Choosing the allowance \(L=0\)
is still valid; equality with its natural norm requires section
containment. No source IsTested lattice is identified with (13) here.

At infinity retain the original physical metric \(G\). The comparison
form \(P_j\) does not replace that metric. Its exact operator allowance
is the logarithm of its bilinear norm in \(G\). For the original
counting metric,
\[
 \|P_j\|=\|Q_j\|^2\le2\|L\|^2\le2U^4,\qquad
 K_{\infty,j}\le\log2+4\log U.
 \tag{16}
\]
If \(G=qI\), the allowance changes by \(-\log q\). All original nominal,
class and metric factors must remain in \(G\) and in the height; a
source gauge cannot be declared the native integer lattice without a
separate comparison.

## 6. Exact determinant and signed local lower comparison

The decoder reads (7) exactly:
\[
 Q_jF_\theta=R_jS_{t_E}.
\]
Therefore the determinant of the actual pairing is
\[
 \Delta_\theta
 =\det(F_\theta^{\mathsf T}P_jF_\theta)
 =\left(\prod_{i\ne j}t_{E,i}\right)^2 .
 \tag{17}
\]
It is nonzero. The coefficients are totally real, so transpose here
also describes the conjugate-slot pairing.

If \(p=p_i\) is a nonpivot owner at the selected place, (4) gives
\[
 \log|\Delta_\theta/\Delta_1|_\nu
 =-2(\beta_p-\alpha_p)\log p .
 \tag{18}
\]
A pivot owner contributes zero; its factor is explicitly retained
outside in section 7. Other owners do not contribute at this prime.

For any frame, passing to primitive local bases subtracts its two
relative exterior contents:
\[
 \log|D^{\rm sat}_{\theta,\nu}/D^{\rm sat}_{1,\nu}|_\nu
 =\log|\Delta_\theta/\Delta_1|_\nu-d_\nu(\theta)-d_{\nu j}(\theta).
 \tag{19}
\]
Here (11) makes both terms zero. Combining (15), (18) and (19) proves
\[
 \boxed{\log|D^{\rm sat}_{\theta,\nu}/D^{\rm sat}_{1,\nu}|_\nu
             -L_{\nu,r}
       =2(\alpha_p-\beta_p)\log p.}
 \tag{20}
\]
Both signs remain. The determinant is obtained by evaluating the fixed
pairing on constructed frames; it is not assigned this value.

For a rank-positive block \(b\), let
\[
 R_{b,j}=\prod_{i\ne j}p_i^{\delta_{p_i}},\qquad
 \mathscr S_b=\sum_p\operatorname{av}_{\nu\mid p}
 \bigl[\log|D^{\rm sat}_{\theta,\nu}/D^{\rm sat}_{1,\nu}|_\nu-L_{\nu,r}\bigr].
\]
Then
\[
 \mathscr S_b=-2\log R_{b,j},\qquad
 \mathscr G_b:=\mathscr S_b/r_b=-2\log R_{b,j}/r_b.
 \tag{21}
\]
Use the unnormalized \(\mathscr S_b\) in direct sums. There is no division
by a zero rank.

## 7. Original incidence multiplicities and every outside factor

Let \(k=|T|n_{\rm tr}\) and \(K_0=k|\mathrm{Top}|>0\), exactly as in
SignSchurHandoff.originalGx and liftedGx. For each fixed served \(p\),
every original top gives its site \(s=t+g(p)\) once, and that site has
the original \(k\) row labels. Thus its total incidence multiplicity is
exactly \(K_0\).

In every rank-positive original block select its fixed pivot. Define
\[
 m_p=\sum_{b:r_b>0}\#\{i\ne j_b:p_{b,i}=p\},\qquad e_p=K_0-m_p .
\]
For served \(p\), \(e_p\) counts the omitted pivots, including the single
layer in a rank-zero block. For unserved \(p\in P^*\setminus P\),
\(m_p=0\) and \(e_p=K_0\). The exponents \(e_p\) are actual missing
incidence counts.

Define the signed outside product explicitly:
\[
 R_{\rm out}=\prod_{p\in P^*}p^{e_p\delta_p}.
 \tag{22}
\]
Equivalently this is the product of the one omitted owner factor in
every original block, including rank-zero blocks, times
\(\prod_{p\in P^*\setminus P}p^{K_0\delta_p}\).
It includes every prescribed prime; it does not add a physical row.

Writing \(R_{\rm in}=\prod_{b:r_b>0}R_{b,j_b}\), direct exponent counting
gives
\[
 R_{\rm in}R_{\rm out}=R_{\rm full}^{K_0}.
 \tag{23}
\]
Let \(N=\sum_b r_b\). On the direct sum the full order-\(N\) marked
pairing still has unit minor ideal, and its unnormalized local score
is \(\mathscr S_{\rm graph}=\sum_b\mathscr S_b\).
This also makes sense if \(N=0\), with score zero.

Now define the complete comparison using the original normalization:
\[
 \mathcal C_{\rm native}(x)
 =\frac3{cK_0}\mathscr S_{\rm graph}
  -\frac6{cK_0}\log R_{\rm out}.
 \tag{24}
\]
The factor three compensates for the squared determinant in (17).
Equations (21)--(23) yield
\[
 \boxed{\mathcal C_{\rm native}(x)=-\frac6c\log R_{\rm full}(x).}
 \tag{25}
\]
This is valid even when every block has rank zero, because then all
factors are explicitly outside.

By the supplied calibration (2), there is one fixed constant in its
original admissible range for which
\[
 \boxed{G_z(x)-C\sqrt{x}\log x
       \le\mathcal C_{\rm native}(x)
       \le G_z(x)+C\sqrt{x}\log x.}
 \tag{26}
\]
The outside product is included exactly. Its cost has not been proved
small by inclusion.

## 8. The genuine upper comparison on these same graph spaces

Let \(H_G(W_{b,1})\) be the squared arithmetic height in the actual
native metric and gauge. At a selected place, the determinant on
primitive bases is at most the full marked exterior pairing norm.
Subtract the untwisted determinant, sum, and apply the product formula
to that nonzero algebraic untwisted determinant. The archimedean
determinant bound in the original metric proves
\[
 \mathscr S_b\le H_G(W_{b,1})+r_bK_{\infty,b}.
\]
Thus
\[
 \mathcal C_{\rm native}(x)
 \le\frac3{cK_0}\sum_{b:r_b>0}
       [H_G(W_{b,1})+r_bK_{\infty,b}]
    -\frac6{cK_0}\log R_{\rm out}.
 \tag{27}
\]
This is an unconditional comparison with actual measured quantities.

The decoder allowance is economical. If \(U\le(x+1)b\), then
\[
 \frac3{cK_0}\sum_b r_bK_{\infty,b}
 \le\frac{3|P|}{c}[\log2+4\log U]
 \le6\sqrt x[\log2+4\log((x+1)b)].
 \tag{28}
\]
Here \(\sum_b r_b\le K_0|P|\), \(|P|\le x\), and
\(c\ge\sqrt x/2\) in the original large-scale range.

The remaining graph heights are not supplied by the source theta-image
height theorem. They must be the heights of these very spaces.

## 9. A necessary intrinsic height cost for this graph

The baseline frame \(F_1\) is integral and primitive at every prime by
section 4. Its columns therefore form a basis of the saturated
integer lattice in \(W_1\). Its finite wedge logarithms vanish, so for
a fixed physical metric
\[
 H_G(W_1)=\log\det(F_1^{\mathsf T}GF_1).
 \tag{29}
\]
For an embedding-dependent metric take the corresponding average.
This is intrinsic height: a rational basis change changes the
archimedean and finite terms by cancelling product-formula amounts.

Set \(Q_+=R_jL[I,0]\). Its actual reading is
\[
 Q_+F_1=R_jS_{(D+E)/2},\qquad
 |\det(Q_+F_1)|=\prod_{i\ne j}(D_i+E_i)/2.
\]
Exterior operator submultiplicativity gives, for any positive definite
original metric,
\[
 |\det(QF)|^2\le
 \det(QG^{-1}Q^{\mathsf T})\,\det(F^{\mathsf T}GF).
\]
Apply this to \(Q_+,F_1\). The result is
\[
 \boxed{H_G(W_1)\ge
   2\sum_{i\ne j}\log\frac{D_i+E_i}{2}
   -\log\det(Q_+G^{-1}Q_+^{\mathsf T}).}
 \tag{30}
\]
Every metric factor remains inside \(G\). In particular \(G=qI\)
retains its \(r\log q\) contribution.

For the original counting metric, \(\|Q_+\|^2\le U^4\), so
\[
 \boxed{H_{\rm count}(W_1)\ge
    2\sum_{i\ne j}\max(\alpha_i,\beta_i)\log p_i
     -r(2\log2+4\log U).}
 \tag{31}
\]
The positive mass equals
\[
 \sum_{i\ne j}(\alpha_i+\beta_i)\log p_i
 +\sum_{i\ne j}|\beta_i-\alpha_i|\log p_i.
\]
This is a proved lower bound on the actual height, not merely the cost
of an inefficient chosen basis.

One tempting normalization also has an exact defect. Dividing the
original sectors by their baseline depths makes the selected owner
amplitudes \(p^{-\delta},p^\delta\). At a nonpivot owner the wedge
logarithm then becomes \(|\delta|\log p\). The same second-sector
pairing produces the signed corrected summand
\[
 -2\delta\log p-2|\delta|\log p=-4(\delta)_+\log p.
 \tag{32}
\]
This loses the opposite sign's credit. Rescaling does not establish the
desired cancellation.


### Exact gap after restoring every outside factor

Let \(\mathcal U(x)\) denote the entire right-hand side of (27), with its
original metric allowance and the full outside product. There is an exact
nonnegative-remainder identity:
\[
 \boxed{\mathcal U(x)=\mathcal C_{\rm native}(x)
 +\frac6{cK_0}\sum_{p\in P^*}m_p\beta_p\log p
 +\frac3{cK_0}\sum_b(\eta_b+\zeta_b),\qquad
 \eta_b,\zeta_b\ge0.}
 \tag{33}
\]
Thus the positive retained depth cost survives the complete outside-factor
restoration. This statement is stronger than inserting a rough decoder
bound in (31).

Here is the proof with the actual metric retained. In one rank-positive
block set \(F=F_1\), \(Q=Q_j\), and
\[
 M=QG^{-1}Q^{\mathsf T},\quad V=F^{\mathsf T}GF,\quad
 Z=(QF)^{\mathsf T}M^{-1}(QF).
\]
The section of \(Q\) and the nonzero determinant of \(QF\) make these
matrices positive definite. The matrix
\[
 \Pi=G^{-1/2}Q^{\mathsf T}M^{-1}QG^{-1/2}
\]
is an orthogonal projection. Hence \(Z\preceq V\), and
\[
 \zeta_b:=\log\det V-\log\det Z\ge0.
\]
Because \(QF=R_jS_E\),
\[
 \log\det Z=2\sum_{i\ne j}\alpha_i\log p_i-\log\det M.
\]
The allowance in section 5 is the logarithm of the bilinear operator
norm of \(P=Q^{\mathsf T}Q\), or a larger allowance. Therefore
\(K_{\infty,b}\ge\log\lambda_{\max}(M)\), so
\[
 \eta_b:=r_bK_{\infty,b}-\log\det M\ge0.
\]
Baseline primitivity gives
\[
 H_G(W_{b,1})+r_bK_{\infty,b}
 =2\sum_{i\ne j_b}\alpha_i\log p_i+\eta_b+\zeta_b.
 \tag{34}
\]
For embedding-dependent metrics, take this identity at each embedding
and average its nonnegative remainders.

The outside identity (23) gives exactly
\[
 \mathcal U-\mathcal C_{\rm native}
 =\frac3{cK_0}\sum_b
   [H_G(W_{b,1})+r_bK_{\infty,b}+2\log R_{b,j_b}].
 \tag{35}
\]
Substituting (34) and using \(\alpha_p+\delta_p=\beta_p\) proves (33).
There is no uncounted pivot, rank-zero block or unserved prime in (35).
A scalar change \(G\mapsto qG\) shifts height and pairing allowance in
opposite directions, leaving this gap unchanged.

For the original counting metric, and more generally
\(G=\operatorname{diag}(G_0,G_0)\), there is a sharper inequality:
\[
 \boxed{\mathcal U-\mathcal C_{\rm native}
 \ge\frac6{cK_0}\sum_p m_p\beta_p\log p
    +\frac3{cK_0}\sum_p m_p\log(1+p^{2\delta_p}).}
 \tag{36}
\]
To prove it, put \(A=R_jL\), \(T=\operatorname{diag}(A,A)\) and
\(\lambda=\|AG_0^{-1/2}\|^2\). Then
\[
 \|TG^{-1/2}\|^2=\lambda,\qquad
 K_\infty\ge\log(2\lambda).
\]
The all-one star minor \(C_j=R_jS_{\mathbf1}\) has determinant \(\pm1\).
Consequently
\[
 TF=\frac12
 \begin{pmatrix}\operatorname{diag}(D_i+E_i)\\
                 \operatorname{diag}(D_i-E_i)\end{pmatrix}_{i\ne j}C_j,
 \qquad
 \det((TF)^{\mathsf T}(TF))
 =2^{-r}\prod_{i\ne j}(D_i^2+E_i^2).
\]
Exterior submultiplicativity now gives
\[
 H_G(W_1)+rK_\infty
 \ge\sum_{i\ne j}\log(D_i^2+E_i^2).
 \tag{37}
\]
Substitute into (35) and use
\[
 \log(p^{2\beta}+p^{2\alpha})+2(\beta-\alpha)\log p
 =2\beta\log p+\log(1+p^{2(\beta-\alpha)})
\]
to obtain (36). No decoder-size loss is needed. Equivalently, its
right-hand side is
\[
 \frac6{cK_0}\sum_p m_p[\beta_p+(\delta_p)_+]\log p
 +\frac3{cK_0}\sum_p m_p\log(1+p^{-2|\delta_p|}).
 \tag{38}
\]
The additional logarithm is strictly positive for positive selected rank.

These statements are gaps above \(\mathcal C_{\rm native}\), not
unqualified asymptotic lower bounds for \(\mathcal U\). For example, an
independently established \(\mathcal C_{\rm native}\ge-E(x)\) makes any
proposed \(\mathcal U\le B(x)\) require
\[
 \frac6{cK_0}\sum_p m_p\beta_p\log p\le B(x)+E(x).
\]
The actual retained multiplicities must still be evaluated before drawing
an asymptotic conclusion. If all selected ranks are zero, all \(m_p=0\)
and (33) reduces to \(\mathcal U=\mathcal C_{\rm native}\).

This proves precisely why the current upper comparison does not exploit
the signed lower reading: after exact restoration it is that same
reading plus positive depth mass and nonnegative volume remainders.
It does not exclude a different construction satisfying the original
contract with a proved common-main-term cancellation.

## 10. Consequence for the original acceptance cut

The selected native capacity family, its actual fixed pairing, its
saturated signed reading, its full native marked-lattice norm and its
complete outside-factor accounting are now explicit.

The graph is not a proved realization of the source retained row family.
Its inherited marked rank is \(2\sum_b(r_b+1)\), while its selected rank
is \(\sum_b r_b\). The source almost-spanning quota cannot be inferred
from this selection or from the unrelated good-input dimension estimate.
Its quadratic capacity selector is not identified with the source
IsFitFamily selector.

The companion
[NATIVE_MIXED_PAIRING_LOWER_COMPARISON_20261203.md](NATIVE_MIXED_PAIRING_LOWER_COMPARISON_20261203.md)
gives a separate paper construction on actual source endpoint images.
It removes a second table-preimage cost by a canonical integral adjoint.
It still retains the first lift-image content correction and has no
proved coefficient intertwiner with (7).

A source-to-native comparison must preserve the actual columns,
saturated lattices, pairing, original rank and outside factors, and pay
its finite and archimedean costs. Equality of final scalar readings
alone is insufficient. The current construction therefore does not
discharge ForwardHeightComparison or change the native terminal gate.

## 11. Formal proof scope

The Lean file defines the finite selector as CapacityTwist(P) =
Option(↥P × Bool), constructs selectedProfile and selectedNativeGraph, proves
integrality of every selected coefficient, and proves existence of an actual
unit root in each finite identification. The baseline and selected determinant
are specialized to these definitions.

It uses the actual common Hasse decoder and section. It proves
the generic amplitude star specializes to the existing literal star, the
observed graph decodes to the actual leaf amplitudes, the fixed native
pairing has unit exterior-minor ideal, and its determinant is the square
of the actual leaf product. Its norm-ratio theorem consumes the existing
pairedDepth_selected_norm, retaining both original depth exponents.

The accompanying receipt identifies the exact theorem list, code revision,
warnings-fatal hosted compilation, complete old-and-new type/body audit,
and fresh kernel replay. No local Lean was run. No terminal source theorem,
new axiom, weakened audit, altered original window or production acceptance
change is part of this work.
