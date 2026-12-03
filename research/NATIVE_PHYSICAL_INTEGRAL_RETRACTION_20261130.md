# An integral retraction on the original physical range

Date: 2026-11-30. Scope: the continuing #1216 physical attachment.

Status: uniform mathematical argument and hosted-verified Lean proof source in
[NativePhysicalIntegralRetraction.lean](NativePhysicalIntegralRetraction.lean).
The production Lean 4.34.1 research check passed at code commit
`9f7dbb4ca9bf76d189798506ba0ebec816694679`; section 8 records the exact
receipt. The finite diagnostics below supplement that proof. No local Lean
was executed. The source-family comparison in section 6 remains a paper
argument and is not included in this module's kernel-verification claim.
The qualified arithmetic attachment and independent signed estimate remain
open.

## 1. The new construction

Keep every original address in the physical interval `Omega=(L,U]`, its
nonempty layers `Omega_i`, the original Hasse translation `T`, and its
integer inverse `R`. Write `E` for layer repetition, so `J=TE` is the
existing common anchored layer frame. The original retained depth frame
is `B_D=T X_D=J diag(D) star`. The existing
[physical transport](NativePhysicalJetTransport.lean) proves `RT=TR=I`
and both squared real operator norms at most `U^4`.

Let `g_a` be a prescribed nonnegative clearing degree, monotone in the
genuine prime-exponent profile: if `e_a<=e_b`, then `g_a<=g_b`. This
includes the existing paired Fourier degree

    g_a = (2 e_a(t) q + e_a(t) - q)_+.

Choose an actual address `sigma_i` attaining the greatest degree in each
layer; no address is inserted or removed. Let `S_g` read these addresses
and let `C_g=E S_g` copy their values through their respective layers.
Thus `S_g E=I` and `C_g^2=C_g`. Define

    K_g = S_g R,
    Q_g = J K_g = T C_g R.

All these matrices are integral. Direct multiplication proves

    K_g J=I,   Q_g^2=Q_g,   image(Q_g)=image(J),
    Q_g B_D=B_D                                           (1)

for **every** original depth profile `D`. In particular, the construction
does not depend on the signed depth difference or the target bound.
It uses the common anchored range but leaves all original retained star
columns, their rank, and their existing anchors unchanged. One-layer
blocks are included; their separate arithmetic scalar remains in the
complete certificate.

The Lean declarations `maxAddress`, `retraction_idempotent`,
`retraction_range`, and `retraction_columns` implement these statements
on the actual `Address (bands h v)` type. The maximum is the attained
finite supremum already used by `RetainedDegree.layer_dvd_iff`.

## 2. The original weighted clearing lattice is preserved

For an integer level `N`, put

    L_g(N)={z in Z^Omega : N^(g_a) divides z_a for every a}.

Every nonzero Hasse matrix entry `T_s(a,b)` satisfies `e_a<=e_b`.
Therefore `N^(g_a)` divides each term `T_s(a,b) z_b` whenever
`z` belongs to `L_g(N)`. This holds for both `s=1` and `s=-1`, so

    T L_g(N)=L_g(N),   R L_g(N)=L_g(N).

Maximality of `sigma_i` gives `g_a<=g_(sigma_i)` for `a` in its layer.
Copying that coordinate therefore also preserves the original lattice.
Consequently

    Q_g L_g(N) = image(J) intersect L_g(N).                (2)

The reverse inclusion uses `Q_g z=z` on `image(J)`; there is no extra
denominator or finite index. This is stronger than multiplying the
orthogonal projector by its Gram discriminant. It is proved by
`translation_cleared`, `retraction_cleared`, and
`retraction_cleared_range`. The theorem `paired_retraction_cleared`
discharges monotonicity for the actual paired degree using the original
factorization profile at a genuine prime axis; it has no monotonicity
assumption left for the caller.

Equation (2) concerns the common primitive layer range. It does not
assert that every output lies in the specified retained depth lattice
`B_D Z^r`. At the original pairwise-coprime prime-power depths that
star lattice is primitive, as its existing integral left inverse proves;
the anchored full-rank amplitude lattice has its separate index.
The retained intersection with degree clearing still has the
root constraint and index established in
[NativeRetainedDegreePreimage.lean](NativeRetainedDegreePreimage.lean).
Since (1) fixes `B_D`, this construction does not change that preimage or
pay its existing index for free.

The construction uses one prescribed scalar grading. It does not imply
that one selection preserves each of several incomparable grading
lattices separately. For a finite family of requirements at the same
level, however, their intersection is exactly `L_g(N)` for the
coordinatewise maximum grading `g`; if the original gradings are
monotone, so is that maximum. Applying the construction to this maximum
therefore preserves the joint requirements without strengthening them.
No analogous conclusion about distinct individual lattices is inferred.
For the displayed paired degree the axis and number of Fourier pairs
remain exactly those of the existing preimage construction.

## 3. The full retained coefficient table survives contragredient projection

For any integral test matrix `Y`, equation (1) gives

    (Q_g^T Y)^T B_D = Y^T Q_g B_D = Y^T B_D.             (3)

This is equality of every entry of the full table, before taking its
determinant. It uses all original rows, all retained columns and their
original amplitudes. The theorem `dual_retained_pairing` proves (3).
The new tests are integral at every finite place because `Q_g` is an
integer matrix. The coefficient attachment's `rowPair_eq` then preserves
the same nominal coefficient multiplier on each of these entries,
including both character readings. No factorial, class multiplier or
determinant-rank factor is erased.

There is also a concrete full-rank integral dual at the original coprime
prime-power depths. The existing `physical_lift_left_inverse` supplies
`Y B_D=I`; replacing it by `Y Q_g` gives
`(Y Q_g) B_D=I` and `(Y Q_g) Q_g=Y Q_g`. The new theorem
`exists_retracted_integral_dual` constructs that witness, so passing to
the selected dual range loses none of the original retained directions.
The previous real norm of the integral dual is still its actual norm;
this observation does not assign it an inexpensive one.

Over the rationals, the transpose also preserves the dual graded
lattice `L_g(N)^vee=diag(N^(-g)) Z^Omega` when `N` is nonzero. Indeed,
writing `D_g=diag(N^g)`, the proven integrality of
`D_g^(-1) Q_g D_g` implies integrality of its transpose
`D_g Q_g^T D_g^(-1)`. This dual-lattice statement is a direct consequence,
not an assertion that `Q_g^T` preserves the same primal grading.

## 4. The independent real price

The copying map obeys

    ||C_g||^2 <= max_i |Omega_i| <= |Omega| <= U.

The Lean proof uses the sufficient direct bound `|Omega|`, by bounding
each copied squared coordinate by the original total energy. Together
with the existing Hasse bounds this gives

    ||Q_g||^2 <= U^4 U U^4 = U^9.                       (4)

The declaration `retraction_energy` proves (4) in the original counting
metric. The transpose has the same real Euclidean operator norm.
For a rank-`k` test frame its squared Gram determinant can therefore
increase by at most `U^(9k)`, or its logarithmic covolume by at most
`(9/2) k log U`. If its rank drops, the Gram determinant is zero;
no positive-rank theorem is inferred for arbitrary test frames.

For the retained physical frame itself the cost is exactly zero:
`Q_g B_D=B_D`, so neither its Gram matrix nor its determinant changes.
The bound in (4) is needed for transformed tests or other vectors, not
as a fictional new cost on fixed physical rows.

There is a concrete paper corollary for the locally short tests already
constructed in
[physical paired evaluation, section 3](NATIVE_PHYSICAL_PAIRED_EVALUATION_20261129.md).
At a prime `p`, choose the existing owner pivot `j(p)` and keep
`Y_p=R^T Z_D^{j(p)}`. Those tests are `p`-integral, their complete
pairing table is the nonsingular `C_j(n)`, and their squared Frobenius
norm is at most `r U^5`. Equations (3)--(4) therefore give

    (Q_g^T Y_p)^T B_D = Y_p^T B_D,
    ||Q_g^T Y_p||_F^2 <= r U^14.

The new tests remain `p`-integral and full-rank, and the original
count-determinant allowance is unchanged. This uses actual locally short
tests; it does not rely on an unbounded global Bezout dual. It supplies
no norm bound on a later map into the source arithmetic form space.

On the original incidence population, the existing bound
`sum r_block <= k |tops| |P|` would convert this particular test-norm
cost under the original factor `6/(c k |tops|)` to at most
`27 |P| log U/c`, when a common endpoint bound `U` is valid. This is
an explicit allowance, not an assertion that an unmatched source
budget has already been discharged.

## 5. Why this is not the orthogonal projector

Let `P=J(J^T J)^(-1)J^T` be the original orthogonal projector. Both
operators have the same image, hence

    P Q_g=Q_g,   Q_g P=P.

Usually `Q_g` is not symmetric. In the existing three-address example,
with addresses `1,2,3`, layers `{2,3},{1}`, and degrees `g=(0,2,0)`,
the attained maxima select addresses `2` and `1`. The new matrix is

    Q_g = [[1,1,-1], [0,1,0], [0,1,0]].

The vector `y=(0,0,1)` belongs to `L_g(7)`. Here
`Q_g y=(-1,0,0)` still belongs to that lattice, whereas the old
discriminant-cleared orthogonal output `2P y=(0,1,1)` does not.
Thus (2) resolves the weighted physical retraction problem that the
orthogonal counterexample exposed.

This does **not** license replacing an orthogonal projector inside an
arithmetic theorem that specifically requires one. The equality
`B_D^T Q_g^T Y=B_D^T Y` is the allowed replacement at the coefficient
table, and (4) is its norm price. It does not imply equality of the
ordinary Gram matrix of `Y` and that of `Q_g^T Y`, nor an isometry or
an unproved spectral bound.

## 6. The remaining arithmetic condition

The pinned source defines `AuxPair.IsTested e0 Z` by membership in an
intersection of complex orthogonal submodules: for every eligible split
place, the forbidden space is the intersection of the finite-idempotent
image, the Hecke-polynomial kernel and `Z`. Testedness is consequently
closed under complex linear combinations. At every finite place where
the original forms are integral, their integer linear combinations also
remain integral.

This gives a useful distinction. If an actual qualified arithmetic family
has already been constructed and an integer matrix recombines its **family
indices**, qualification is automatic. The coefficients may be those of
`Q_g` or `Q_g^T`; no additional invariance or commutator argument is needed.
The source-level
[`SourcePairedTestSelection`](../scripts/alpoge_forward_height/SourcePairedTestSelection.lean.in)
already proves addition for the actual `IsTested` and rank-one
`IsTestForm` predicates. Integer recombination uses their same submodule
closure. This elementary closure is not itself a missing proof mechanism.

The source also constructs the relevant tested forms. At pin
`72fead102f663d5c7a407964a13dc0cf9d977207`,
[`Data.exists_comparison_forms`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean)
produces actual maps `gl_theta`, a common surjection `A`, and nonzero
scalars `gamma_theta`. It proves

    u_theta^* gl_theta = gamma_theta A,
    gl_theta(A^* y) is tested for every actual good form y.

The testedness proof uses `tableTheta_adjoint_eq_zero`, which derives
vanishing of the actual theta periods on the forbidden space. The
integrality statement separately requires the stated local Weyl-gauge
condition and conductor coprimality; it does not say every such form is
integral without normalization. The proof of
[`norm_det_compressedGramOp_padic_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean)
constructs local integral Auerbach tables and supplies the tested images
needed by the original determinant bound. Its distinct all-place and
chosen-place integrality conditions must remain as stated.

What is still missing is the identification of the **complete physical
family** with that actual source producer, preserving its coefficient
readings, retained rank, twist scalar, measured norm and finite index.
The retraction above acts on `Address (bands h v)`; that physical index
type is not already a constructed basis of the source qualified forms.
Once the required identification is supplied, integer recombination
preserves qualification automatically. An arbitrary assignment of source
qualified forms to addresses does not supply the required pairings or
their quantitative bounds.

The existing
[`SourceShortFormIntegralSpan`](../scripts/alpoge_forward_height/SourceShortFormIntegralSpan.lean.in)
controls integer recombinations of the normalized projected-Poincare
images in `D.rows`, and integrality of their full-chain `D.Θ` outputs
with the original `IndexLe` allowance. Those are different carriers from
the single-lift comparison tests `gl_theta(A^* y)`. The theorem does not
identify their integral lattices or provide the native coordinate map.
The joint inclusion in section 22.6 of the
[theta attachment](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md)
therefore retains its original short-module index and comparison scalar.

If one instead defines an operator on the ambient arithmetic form space
and applies it there, preservation of the tested subspace must be proved;
integer entries in an unrelated physical coordinate system are
insufficient. That is an optional approach, not an extra commutator
obligation imposed on the source-family recombination route.

### 6.1. An explicit local indexing and the pairing still to match

The actual source Auerbach construction allows a common choice across
twists, as a paper deduction from its displayed functionals. Fix the
prime, chosen place and the source's adjusted class representatives.
Its Fock-dual vectors `f_(a,p)` are independent of the twist. Pulling the
functionals back to the good-form space `U_src` gives

    inner(f_(a,p),gl_theta^* u_theta y)
       =conjugate(gamma_theta) inner(f_(a,p),A^* y).

The rightmost family separates `U_src`, since `A` is surjective and
the Fock-dual table separates coordinates. Choose one Auerbach basis
`B_p` for those functionals. Then the actual range basis
`z_(theta,p)=conjugate(gamma_theta)^(-1) u_theta B_p` satisfies the
same normalized coordinate inequalities for every permitted twist.
With the unchanged source hook `H`, its second test family is

    V_(theta,p)=H gl_theta gl_theta^* z_(theta,p)
                 =H gl_theta A^* B_p,
    u_theta^* V_(theta,p)=H gamma_theta K B_p,   K=A A^*>0.

These forms are tested by the actual source producer. Their local
integrality follows from the same Fock-dual/Weyl-gauge inequalities
as in the original Auerbach proof, for twists prime to the chosen
prime. The common scalar has canceled from the table inputs before
the integral assertion. A paired Auerbach selection can likewise use
the same representatives at the two conjugate places. This does not
assert that the basis `B_p` itself is integral in the original source
row coordinates, or assign it an archimedean norm.

Suppose the complete physical common-layer rank satisfies

    d_phys <= dim(U_src).

For an injective candidate primal coordinate map `Y` with `d_phys`
columns, `Y^* K B_p` has full row rank. Choose a `d_phys`-column
subset `I` whose minor is nonzero, and use the corresponding columns
`V_(theta,p,I)` as tests. The same subset works for every twist, and

    M_p=Y^* K B_p[:,I]

is a fixed nonsingular square matrix. For a complete multi-block
population the dimension inequality concerns its total common-layer
rank; reusing the same source columns independently in several blocks
does not prove it. No such global dimension matching is asserted here.

On the physical address space define the explicit map

    Psi_(theta,p)(y)=V_(theta,p,I) J^T y,   J=TE.

Because `J` is integral, this introduces no new denominator at any
place where the selected source columns and the input are integral.
Its outputs are tested by linear closure. For the original sparse
tests, the actual Hasse inverse gives

    Psi_(theta,p)(Y_p)=V_(theta,p,I) E^T Z_D^{j(p)}.

Writing `S_D=diag(D) star`, the original nonsingular counting table
satisfies

    S_D^T E^T Z_D^{j(p)}=C_j(n).

Hence `E^T Z_D^{j(p)}` has all `r` original retained directions, and
the injectivity of the selected source test map preserves them.
The same argument is
blockwise with disjoint independent source columns on a complete
direct sum. This constructs actual qualified local test images with
no new local denominator or retained-rank loss under the stated
dimension condition.

It does not yet identify their measured pairing with the native one.
For an actual candidate source primal map `u_theta Y S_D`, its table
against these images is

    H gamma_theta S_D^* M_p E^T Z_D^{j(p)}.

The common nonscalar source determinant cancels across twists on a
fixed square matched source family. A separately varying Auerbach
normalization is therefore not an inherent obstruction. But invertible
`M_p` does not imply invertibility of this particular `r`-column sparse
compression, much less equality with its original physical reading.
For example, take the original prime depths `D=(2,3)`, counts `(1,1)`
and pivot `j=0`. Then `S_D=(-2,3)^T`, `E^T Z=(0,1/3)^T`, and
`C_j(n)=1`. The positive integral unimodular matrix
`M=[[5,3],[3,2]]` nevertheless gives `S_D^T M E^T Z=0`.
This is a counterexample to an arbitrary-matrix inference, not an
identification of the actual source `M_p` with that matrix.

The native table is `C_j(n)`. Equality with it, or a sufficient common
determinant comparison with independently priced losses, must therefore
be proved for this actual mixed matrix. The source Auerbach construction
normalizes `inner(f_a,gl_theta^* z)`, not the different physical table.
Using a square anchored family can factor the common `M_p` algebraically,
but must retain the original anchor amplitudes, index, complement count
and norm price; it cannot silently replace the star consumer. Section 6.2
constructs a fixed canonical dual and proves that the auxiliary Auerbach
basis cancels. Its actual finite and real changes must be retained jointly;
a separate inverse bound is not required when those changes cancel. The physical `r U^14` bound does not price the source synthesis
map, and the source scalar `gamma_theta` has not been identified with
the native depth reading or the original short-module inclusion.

Thus assigning source qualified forms to the local sparse tests can
be made explicit and rank-preserving. The unresolved step is the
actual measured, integral pairing comparison with the original primal
family and its original budget, not closure of qualified forms under
integer sums or a missing name for the index set.

The useful advance is an explicit integral, degree-preserving physical
retraction with a proved norm price and an unchanged complete coefficient
table. It removes a physical projection obstruction while making the
remaining qualified arithmetic compatibility precise. It proves no new
RH criterion and changes no production acceptance gate.

### 6.2. A fixed canonical dual removes the auxiliary Auerbach matrix

The matrix in section 6.1 is not an intrinsic obstruction to matching a
coefficient table. Here is a direct construction on the actual source
spaces. It also isolates what changes when the native primal frame
varies with its selected twist.

Use the baseline normalization of the mixed-pairing note, section 2:
\(A=u_1^*g_1\) and \(\gamma_1=1\). Keep that common surjection
\(A:\mathcal T\to U\), the actual lifts \(u_\theta\), comparison maps
\(g_\theta=\mathrm{gl}_\theta\), and scalars \(\gamma_\theta\ne0\), with
\[
 u_\theta^*g_\theta=\gamma_\theta A,\qquad K=AA^*>0.
\]
The source proves that \(g_\theta(A^*y)\) is tested for every \(y\in U\).
This is qualification relative to the original full lift range. It
does not automatically assert qualification for a smaller retained
cut's orthogonal complement.

Let \(W:\mathbb C^n\to U\) be a fixed injective retained coordinate
frame in that actual good-form space. This is not an assertion that an
arbitrary physical frame already has such an identification. Put
\[
 G_W=W^*KW,\qquad
 R_W=A^*W G_W^{-1},\qquad
 X_\theta=u_\theta W,\qquad
 \widehat Z_\theta=H g_\theta R_W,
 \tag{6.2.1}
\]
where \(H\) is the unchanged source hook factor. The construction uses
no locally chosen Auerbach basis. Since \(K>0\) and \(W\) is injective,
\(G_W>0\), so its inverse exists. Every column of \(\widehat Z_\theta\)
is source-tested, because \(R_W=A^*(WG_W^{-1})\) and the tested space is
a complex linear subspace. Direct multiplication proves
\[
 \boxed{X_\theta^*\widehat Z_\theta
              =H\gamma_\theta I_n,\qquad
        R_W^*R_W=G_W^{-1}.}
 \tag{6.2.2}
\]
The first identity also proves that both displayed frames have rank
\(n\). It does not identify \(n\) with a near-full source row dimension.

The anchored-source note, section 9.1, already gives a normalized table
\[
 R_0=A^*K^{-1}W(W^*W)^{-1},\qquad W^*AR_0=I_n.
\]
The choice in (6.2.1) is the minimum-norm table right inverse, in the
original source metric. More precisely, for any \(S\) with \(W^*AS=I_n\),
write \(E=S-R_W\). Then
\[
 W^*AE=0,\quad R_W^*E=G_W^{-1}W^*AE=0,\quad
 \boxed{S^*S=G_W^{-1}+E^*E\succeq G_W^{-1}.}
\]
This includes \(S=R_0\). Thus there is no benefit, in this table metric,
to an arbitrary larger right inverse. This comparison removes an
avoidable original-embedding cost; it does not by itself prove an
improvement at all conjugates or in the finite marked lattices.

In the square case of section 6.1, with \(W=Y\),
\(M_p=Y^*KB_p\) and \(V_{\theta,p}=Hg_\theta A^*B_p\), the same
construction is exactly
\[
 V_{\theta,p}M_p^{-1}
   =Hg_\theta A^*K^{-1}(Y^*)^{-1}.
 \tag{6.2.3}
\]
The auxiliary \(B_p\) cancels. Its dependence on the chosen finite place
is therefore not an unavoidable obstruction in this route.

The normalization is not a claim of integrality of the displayed
columns. Its actual finite and archimedean changes can be retained
exactly. Write \(Z_\theta=Hg_\theta A^*W\); then
\(\widehat Z_\theta=Z_\theta G_W^{-1}\). At a finite place \(v\), use
the original marked ambient lattice and let
\[
 t_v(B)=\log\max_I|\det B_I|_v
\]
be the full \(n\)-minor content of a rank-\(n\) column frame in its
actual integral coordinates. Whenever the source endpoint algebraicity
hypotheses hold, right multiplication gives
\[
 t_v(\widehat Z_\theta)
       =t_v(Z_\theta)-\log|\det G_W|_v.
 \tag{6.2.4}
\]
This follows because every maximal minor is multiplied by the same
determinant. In particular,
\[
 t_v(\widehat Z_\theta)-t_v(\widehat Z_1)
                 =t_v(Z_\theta)-t_v(Z_1).
 \tag{6.2.5}
\]
The subspace and its saturated lattice are unchanged by this invertible
column change. The full prescribed marked pairing and its norm are also
unchanged; this is not a replacement of that marking by the selected
columns.

For the endpoint frames in the mixed-pairing note, algebraicity of this
normalizer is supplied by \(G_W\) being a fixed nonzero scalar multiple
of the already algebraic mixed pairing matrix. It is not inferred from
an arbitrary complex frame. If actual integral *columns* are needed
before passing to saturation, the domain must still be computed in the
original marked lattice. For a full-rank coordinate matrix \(B\) with
normalized local invariant exponents \(s_i\), the domain
\(\{a\in\mathcal O_v^n:Ba\in\Lambda_v\}\) has normalized logarithmic index
\(\sum_i(-s_i)_+\log p\), with \(v(p)=1\). For \(\widehat Z_\theta\)
these are its actual invariant exponents, not those of an unrelated
physical matrix.

At each archimedean embedding, right multiplication gives the exact
positive-Gram identity
\[
 \det\operatorname{Gram}_\sigma(\widehat Z_\theta)
  =\frac{\det\operatorname{Gram}_\sigma(Z_\theta)}
         {|\sigma(\det G_W)|^2}.
 \tag{6.2.6}
\]
Here the Gram is formed using the actual source metric at that embedding.
The base-embedding identity \(R_W^*R_W=G_W^{-1}\) alone does not identify
its conjugates with \(\sigma(G_W)^{-1}\): arbitrary automorphisms of
\(\mathbb C\) need not commute with complex conjugation. The original
all-conjugate source norm theorem must still be used in its stated form.

Equations (6.2.4) and (6.2.6), with the product-formula weights, cancel
the contribution of this fixed algebraic determinant in the full
basis-independent arithmetic height. Thus an independent large inverse
bound must not be imposed as a necessary loss when the actual joint
ledger already cancels it. Likewise, normalization of the table does
not manufacture a new favorable height bound.

Now replace the fixed \(W\) by actual retained frames \(W_\kappa\)
that vary with the proposed native twist, and keep any independently
constructed correspondence between \(\kappa\) and \(\theta\). Define
\(G_\kappa=W_\kappa^*KW_\kappa\) and
\(Z_{\theta,\kappa}=Hg_\theta A^*W_\kappa\). The same calculation still
constructs tested identity-pairing frames, but its relative finite
content is now
\[
 \begin{split}
 t_v(\widehat Z_{\theta,\kappa})-t_v(\widehat Z_{1,1})
   ={}&t_v(Z_{\theta,\kappa})-t_v(Z_{1,1})\\
     &-\log\left|\frac{\det G_\kappa}{\det G_1}\right|_v.
 \end{split}
 \tag{6.2.7}
\]
There is the corresponding relative archimedean Gram factor from
(6.2.6). The actual selector uses \(\kappa=\kappa(v)\), so this is a
family of different algebraic determinants at different selected places.
A product formula for one fixed \(G_W\) does not cancel that family.
For each fixed twist, its saturated subspace height is still independent
of the chosen column basis; no contradiction to that invariance is being
asserted. In the selected-place comparison these terms remain in the
exact joint ledger. They may cancel against other proved contributions;
they cannot be discarded on the basis of the fixed-frame calculation.

Consequently identity matching and source qualification are explicit
elementary constructions. What remains is to identify or compare the
actual varying NNS family with these source frames and bound the
*combined* source-image contents, relative Gram factors, marked-lattice
norm and all-conjugate transport contribution within the original
allowance, including the fixed rank and every outside factor. The
source scalar \(\gamma_\theta\) has not thereby become the native
owner-dependent depth reading. The positive-depth remainder in section
9 of the selected-twist graph note survives the currently established
upper comparison.

This section is a paper proof. It changes no Lean declaration, verified
receipt, original population, metric, window, or terminal acceptance
status. It removes the auxiliary local table as a claimed obstruction;
it does not assert a new native signed upper estimate.

## 7. Exact regression

The deterministic regression
[check_native_integral_retraction.py](../scripts/research/check_native_integral_retraction.py)
uses genuine Hasse matrices on complete consecutive physical intervals,
including nonzero lower endpoints and one-layer blocks. For each actual
paired degree it checks the integral left inverse, idempotence, common
range, unchanged retained columns, transpose pairing, primal and dual
graded integrality, and the exact rational positive-semidefinite norm
bound. It also reproduces the explicit failure of orthogonal graded
projection and the successful integral retraction on the same addresses.

These finite checks do not prove an asymptotic signed bound, qualify a
source test form, or replace hosted Lean verification.

## 8. Hosted Lean receipt

The unchanged production Lean 4.34.1 research workflow compiled
`research.NativePhysicalIntegralRetraction` with warnings treated as
errors at code commit
[`9f7dbb4ca9bf76d189798506ba0ebec816694679`](https://github.com/OVVO-Financial/RH_Lean/commit/9f7dbb4ca9bf76d189798506ba0ebec816694679).
The evidence is
[run 46505088428, job 142153482763](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46505088428/job/142153482763).
The compile step completed successfully at 15:24:55 EST (20:24:55 UTC) on
November 30, 2026, with `compiled=1 cached=25`. The subsequent reuse check passed with
`compiled=0 cached=26`.

All four requested dependency printouts reported exactly
`propext`, `Classical.choice`, and `Quot.sound`:

- `retraction_cleared_range`;
- `dual_retained_pairing`;
- `retraction_energy`;
- `paired_retraction_cleared`.

The first hosted attempt exposed matrix simplification, universe, and
local-cast elaboration errors. The passing revision fixes these explicitly
using the proved matrix-vector identity, the source translation's universe,
and the unfolded endpoint cast. No axiom, admitted proof, altered physical
population, or new quantitative premise was added.

This receipt covers the finite physical retraction and its stated
specialization. It does not certify the separate source-form identification,
the signed arithmetic estimate, or terminal RH acceptance.
