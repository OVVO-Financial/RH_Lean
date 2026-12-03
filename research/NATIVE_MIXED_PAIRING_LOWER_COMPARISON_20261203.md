# Endpoint mixed pairing: an actual selected source family and its remaining image index

## Status and scope

This is a paper proof at the definite endpoint \(j=m\) of the pinned source,
[lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src).
It constructs an integral table frame by an adjoint, proves a partial
exterior pairing bound on the actual marked lattices, and gives a
signed lower comparison with explicit hook, class and image-content
costs. It has not been formalized or kernel-replayed in this attack.

The result is
\[
 \boxed{\frac{\mathcal H(X_1)}n+\frac{J_X}{2n}
 \ge\frac{k}{2}\operatorname{dirCost}-3kB_0-5mx^{999}
   -\left(\frac dn+2\right)rB_0
   -\frac{d-n}{n}\log H_V-\log A_V.}
 \tag{1}
\]
The leading coefficient is \(k/2\); it cannot be doubled without paying
the corresponding second-frame height. The actual first lift-image
content correction \(J_X\) remains.

No rank-compatible, lattice-controlled identification has been proved
between these source endpoint frames and the native capacity graph of
[NATIVE_SELECTED_TWIST_GRAPH_20261203.md](NATIVE_SELECTED_TWIST_GRAPH_20261203.md).
The exact source scalar reading does not provide that map. This note
therefore does not discharge the physical native forward-height contract.

## 1. Endpoint algebraic realization and unchanged metrics

In this note \(r,k,m,B_0\) mean the source parameters Data.r, Data.k,
Data.m and Data.B₀. They are not the native block rank or incidence count.

Let \(U\) be the actual good input space at \(W_m\), with dimension
\(d=\operatorname{rowDim}\), and let \(u_\theta:U\to V_\theta\) be the
actual good lift. Use the endpoint algebraic descent in
[NATIVE_COMPLEMENTARY_WEYL_HEIGHT_20261203.md](NATIVE_COMPLEMENTARY_WEYL_HEIGHT_20261203.md),
sections 7--8:
\[
 T_\theta=c_\pi K_\theta,\qquad
 T_\theta\phi=u_\theta\left[
   \frac{c_\pi D_WI_W}{\beta_h}\operatorname{ofAlgForm}(\phi)\right].
 \tag{2}
\]
The scalar is fixed across all twists. Its original expression is
\[
 c_\pi=A_\pi v^{Rn}(\bar\pi d_0t)^\ell,\qquad A_\pi=g^{fRn},
\]
in the notation of the anchored-source note, section 17. None of these
clearing or normalization factors is suppressed.

Choose \(n\) independent algebraic input columns, \(1\le n\le d\).
One integer \(z\) clears their coordinates in all coherent input
gauges. Put
\[
 Y=\frac{c_\pi D_WI_W}{\beta_h}\operatorname{ofAlgForm}(z\phi),
 \qquad X_\theta=u_\theta Y=c_\pi K_\theta(z\phi).
 \tag{3}
\]
The endpoint argument proves algebraicity of each actual output
class-coordinate matrix \(T_\theta\), using kernel integrality at all
identifications over a good prime. Thus \(X_\theta\) is algebraic for
each fixed \(\theta\). It does not assert that the separate scalar
\(c_\pi\) is algebraic.

The same cleared-kernel integrality argument in
[NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md](NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md),
section 17, equation (17.4), applies to the actual integral inputs
\(z\phi\): \(X_\theta\) is integral in the output gauge whenever the
prime is coprime to the twist conductor. Its finite integrality uses
the pointwise cleared kernel and the free source class sum, not a
shortness hypothesis on the input columns. Thus \(X_1\) is integral at
every prime, and every selected \(X_\theta\) is integral at its selected
prime.

The spaces and local lattices retain the source class-value Weyl gauges,
the actual class-stabilizer weights and the prescribed Weyl Gram
matrices. In particular the table input lattice at \(\iota\) means
the exact conjugate gauge predicate in ComparisonForms:
\[
 \Lambda_{{\rm tab},\iota}=
 \{\zeta:\ \forall a,\
   \operatorname{weylGauge}_{\iota\circ j}
       (0,a_2^{\rm out})(\overline{\zeta_a})\le1\}.
 \tag{3a}
\]
It is not silently replaced by an un-conjugated coordinate lattice. No physical NNS gauge is substituted for one of these source
gauges. The algebraic realization used here has been established at
\(j=m\); no arbitrary-\(j\) extension is asserted.

## 2. Comparison maps and an explicit normalization

Use the maps from
[ComparisonForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean).
Write \(g_\theta:\mathrm{Tables}\to V_\theta\) for the actual comparison
form map. The source provides a surjection \(A_{\rm src}\) and nonzero
scalars with
\[
 u_\theta^*g_\theta=\gamma_\theta^{\rm src}A_{\rm src},\qquad
 \left|\frac{\gamma_\theta^{\rm src}}{\gamma_1^{\rm src}}\right|^2
       =\frac{\Gamma(\theta)}{\Gamma(1)} .
\]
Normalize explicitly:
\[
 A=u_1^*g_1=\gamma_1^{\rm src}A_{\rm src},\qquad
 \gamma_\theta=\gamma_\theta^{\rm src}/\gamma_1^{\rm src}.
\]
Then \(A\) is surjective,
\[
 u_\theta^*g_\theta=\gamma_\theta A,\qquad
 \gamma_1=1,\qquad
 \gamma_\theta\overline{\gamma_\theta}
     =\Gamma(\theta)/\Gamma(1).
 \tag{4}
\]
This avoids assuming that an existential source statement separately
exposes a normalized untwisted scalar.

Let \(h=\mathrm{smallHookNumber}(m)>0\), the table hook number. Let
\(A_V>0\) be an integer divisible by the stabilizer orders of the
untwisted output classes. Define the concrete table and output frames
\[
 F=A_Vh\,g_1^*X_1=A_Vh\,A^*Y,\qquad Z_\theta=g_\theta F .
 \tag{5}
\]
No preimage under \(A\), inverse \(AA^*\), or target-assigned scalar is
used. Since \(A\) is surjective, \(A^*\) is injective. The determinant
identity below proves all displayed \(n\)-column frames have rank \(n\).

## 3. The adjoint is integral with its actual class factor

The Fock-dual vectors used in
[LiftVolumeHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean),
in the proof of the compressed Gram operator estimate, give
\[
 A_Vh\,g_1^*(\Lambda_{V,1,\nu})
       \subseteq\Lambda_{\rm table,\nu}.
 \tag{6}
\]
To see the factor exactly, pair against a Fock-dual table vector \(f_a\).
The internal identity in the compressed-Gram proof is
\[
 \langle f_a,\zeta\rangle
   =h\,\overline{(\operatorname{weightRep}\delta_c
                        (\overline{\zeta_b}))_i}.
\]
Applying \(\iota\) reads \(h\) times the normalized conjugate gauge
coordinate in (3a). For \(F=A_Vh\,g_1^*x\), that normalized coordinate
is \(\iota(A_V\langle g_1f_a,x\rangle)\). Its image under \(g_1\)
is integral at every identification above the prime. Multiplication
by \(A_V\) clears the actual output class-sum denominators; pairing
with an integral output vector is then integral. Thus every table
coordinate of (6) is integral.

The selected twist has conductor prime to the selected prime. The
source comparison-form integrality consequently gives
\[
 g_\theta(\Lambda_{\rm table,\nu})
       \subseteq\Lambda_{V,\theta,\nu}.
\]
For the logarithms \(t\) of exterior-coordinate norms this implies
\[
 t_{Z,\theta,\nu}\le t_{X,1,\nu}.
 \tag{7}
\]
The same assertion holds at the conjugate identification, for the
same selected twist.

At infinity put \(Q_1=hg_1g_1^*\). The source gives
\[
 h\|\sigma g_1\|^2\le e^{2rB_0}
\]
for every complex automorphism. Coordinate Gram matrices and class
weights are rational. With \(\tau=j\sigma j\), therefore,
\[
 \sigma(g_1^*)=(\tau g_1)^*,\qquad
 \|\sigma Q_1\|\le h\|\sigma g_1\|\|\tau g_1\|\le e^{2rB_0}.
\]
This does not assume that \(\sigma\) commutes with conjugation.

If
\[
 a=\operatorname{av}_\sigma
       \log\frac{\|\bigwedge^n\sigma Z_1\|}
                    {\|\bigwedge^n\sigma X_1\|},
\]
then
\[
 a\le n(\log A_V+2rB_0).
 \tag{8}
\]

## 4. The actual tested marking and a partial exterior norm estimate

Let
\[
 L_\theta=\operatorname{range}(u_\theta),\qquad
 \mathcal T_\theta=\operatorname{IsTested}(e_0,L_\theta^\perp).
\]
Since \(L_\theta\subseteq\mathcal T_\theta\), all \(X_\theta\) are tested.
The source comparison-form theorem and \(F=A_VhA^*Y\) show that all
\(Z_\theta\) are tested as well.

Use the actual projected pairing
\[
 b_\theta(x,z)=\langle x,\pi_{L_\theta}z\rangle
      \quad\text{on }\mathcal T_\theta\times\mathcal T_\theta .
 \tag{9}
\]
It is fixed by the source lift and its prescribed metric, not chosen
to have a specified determinant. Let \(\ell_{\theta,\iota,n}\) denote
the log of its \(n\)th exterior norm on the actual paired marked
lattices at \(\iota j,\iota\).

### 4.0 The tested space has an actual finite algebraic model

This descent is needed for the local norm statement; it is not an
assumption about an arbitrary analytic subspace.

The source FormV is a finite-level space on the standard definite unitary
group. Evaluation at finitely many class representatives expresses it by
stabilizer relations in a finite product of Weyl coordinate spaces.
The coefficients in those relations are algebraic: rational unitary
points have entries in the number field \(E\), their Weyl representation
matrices are algebraic, and the level character factors through a finite
residue-field group. The actual pairing is the rational Weyl Gram matrix
with rational class weights. See
[StackedDeterminants.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/StackedDeterminants.lean)
and
[WeightRepBasic.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/WeightRepBasic.lean).
The endpoint algebraicity of the full cleared lift matrix consequently
makes \(L_\theta\), its orthogonal complement and its orthogonal
projection algebraic.

The actual \(e_0\) is a finite sum of tuple idempotents. Each coefficient
of a label idempotent is
\(\chi(1)\overline{\chi(g)}/|G|\), for a genuine finite-group character.
Such character values are sums of roots of unity, hence algebraic.
Their actions on class coordinates are algebraic by the same class
transition argument. These are the definitions and character theorem in
[IndexTypes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean),
[FrobeniusOrbits.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/LocalGL/Green/FrobeniusOrbits.lean)
and
[LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/LocalGL/Shintani/LabelCharacters.lean).

Every actual Hecke test has an algebraic matrix as well. Its translations
are finite sums on class coordinates, by
[HeckeGL.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Unramified/HeckeGL.lean).
The test value in StackedDeterminants is
\[
 X_w=q_w^{\,1-n_V+r_W/2}
           \upsilon(\varpi_w)^{\,r_W-2r_-}.
\]
Here \(n_V,r_W,r_-\) are the actual auxiliary ranks and signature count.
The character value is algebraic: the source
exists_chiFin_pow_eq_prod gives a positive power of
\(\chi_f(x)\) as a product of embeddings of an element of \(E\);
and \(\chi_f(x)=\upsilon(x)|x|^{-1/2}\), with rational norm at a
uniformizer idele. See
[SplittingCharOnU1.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean),
[FiniteMultiplier.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Construction/FiniteMultiplier.lean)
and
[UniformiserScalar.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Unramified/UniformiserScalar.lean).
The Hecke polynomial uses only the coefficients
\((-X_w)^i q_w^{i(i-1)/2}\), so its matrix is algebraic.

The literal tested space is
\[
 \mathcal T_\theta=
 \bigcap_w\bigl(\operatorname{im}e_0\cap
       \ker H_w(X_w)\cap L_\theta^\perp\bigr)^\perp.
\]
Each space inside the parentheses is algebraic. Choose finitely many
of these spaces whose sum has maximal possible dimension; adding any
further one cannot increase that dimension. Their finite sum is
therefore the sum over all eligible tests. Taking its orthogonal
complement gives exactly the actual \(\mathcal T_\theta\).

Now take a finite normal field containing the ambient model, the full
cleared lift image, and those finitely many actual test matrices.
This proves the required algebraic model. It does not assume a common
coefficient field for every Hecke test in advance.

### 4.1 The ambient Weyl hook controls the positive Smith defect

Let \(H_V\) be the output Weyl hook number, distinct from the table
hook \(h\). The integral Weyl Gram relation is \(G_wF_w=H_VI\).
It implies that \(H_V\) times the integral dual lattice is represented
by an integral Weyl vector.

This remains true with the actual class-stabilizer weights. For a
class with stabilizer \(\Gamma\), extend an integral functional on the
invariant lattice to the full Weyl lattice; that invariant lattice is
saturated. Represent \(H_V\) times the extension using the Weyl identity,
and sum its \(\Gamma\)-translates. The pairing weight \(1/|\Gamma|\)
cancels the size of the sum when evaluated on an invariant vector.
Thus the actual class pairing's inverse defect is killed by \(H_V\).

No \(A_V\) factor is needed for this inverse-defect statement.
On an unrestricted class block the Gram is \(G_w/a_c\), whose inverse
is \(a_cG_w^{-1}\); the class order has the favorable sign.

First consider (9) on \(V_\theta\times\mathcal T_\theta\). Its rank is
\(d\). Its nonzero Smith exponents \(s_1\le\cdots\le s_d\) obey
\[
 s_i\le v_p(H_V).
 \tag{10}
\]
Indeed a functional in the saturated image is determined by its
restriction to \(L_\theta\). Extend this restriction from its saturated
lattice to the ambient output lattice. The inverse-defect argument
represents \(H_V\) times that extension by an integral vector. Apply
the projected pairing: it equals \(H_V\) times the original functional
on the full tested space, because the latter vanishes on the
orthogonal complement. This proves (10).

### 4.2 From the source denominator contract to local exterior norms

Use the simultaneous fit allowance from
[FitTwists.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean):
\(\beta_p\ge0\), with every finite prime sum at most \(B_0\).

DenominatorLe first requires vectors integral at all identifications
above the chosen prime. Work in the finite normal algebraic model from
section 4.0. The source
[ClassReps.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/ClassReps.lean)
provides one finite family of class representatives integral at all
\(E\)-places above \(p\), independently of the complex-to-\(p\)-adic
identification. Its weylGauge_le_one_iff identifies the actual gauges
there with coordinate integrality. Rational translation covariance and
finite-order level characters preserve the original marking exactly.
There is no assertion that an adelic representative itself is algebraic.

Thus the actual finite local lattices are
\[
 \Lambda_v=V_{K_v}\cap\mathcal O_{K_v}^{M},\qquad
 \Lambda_{\mathcal T,v}=\mathcal T_{K_v}\cap\mathcal O_{K_v}^{M}.
\]
Weak approximation in a \(K\)-basis approximates any prescribed integral
vector at one place, and zero sufficiently closely at all other places
above \(p\). The approximating global vectors are integral at every
identification above \(p\). For the Hermitian pairing, approximate the
first vector at \(\iota\circ j\) and the second at \(\iota\), using the
normal field stable under conjugation. Determinant continuity gives
the desired bound on finite local lattice bases.

This does not claim density of \(K_v\) in the full \(p\)-adic algebraic
closure or its completion. Instead extend scalars afterward: a saturated
lattice is a finite free module over the DVR \(\mathcal O_{K_v}\) and
is a kernel of integral linear equations. The larger valuation ring is
flat over that DVR, so the lattice and its defining kernel extend
exactly. Every extended integral vector is a linear combination of a
local lattice basis with integral coefficients. Multilinearity and the
ultrametric inequality preserve the determinant bound. No clearing
factor or extra stabilizer charge is introduced.

The full-rank estimate is
\[
 -\sum_{i=1}^d s_i\log p\le dr\beta_p .
\]
Using (10), for \(1\le n\le d\),
\[
 -\sum_{i=1}^n s_i\log p
 =-\sum_{i=1}^d s_i\log p+\sum_{i=n+1}^d s_i\log p
 \le dr\beta_p+(d-n)v_p(H_V)\log p .
\]
Restricting the first slot to the tested lattice decreases its exterior
norm. Hence
\[
 \ell_{\theta,\iota,n}
 \le dr\beta_p+(d-n)v_p(H_V)\log p .
 \tag{11}
\]
Only this norm bound is carried through the restriction; the positive
Smith cap itself need not survive on a smaller first-slot lattice.

The restricted pairing is Hermitian. Its matrices at \(\iota\) and
\(\iota j\), using swapped paired bases, are transposes. Consequently
\[
 \ell_{\theta,\iota j,n}=\ell_{\theta,\iota,n}
 \tag{12}
\]
for the same \(\theta\). No equivariance of the selected fit family
under complex conjugation is assumed.

The endpoint good-input dimension fraction from the earlier attack does
not independently control \(n/d\). Substituting a near-full value for
that ratio requires the actual source almost-spanning rows.

## 5. Select finitely many source twists without changing a quantifier

Fix the original
\(\Theta:\mathrm{PrimePadicIso}\to\mathrm{MFoldTwist}\)
from
[FitTwistsExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean).
Here the notation \((\Theta(\iota))^m\) denotes the source endpoint
operation powTwist applied to the lift index \(m\). At the endpoint put
\[
 q_\iota=\Gamma((\Theta(\iota))^m)/\Gamma(1).
\]
The original
[HeckeValueHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/HeckeValueHeight.lean)
gives
\[
 \operatorname{HeightLe}(C)(q^{-1}),\qquad
 C=10mx^{999}+k(6B_0-\operatorname{dirCost}).
\]
Use a witness \(\eta\ne0,\alpha,e_p\). The precise
[Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean)
quantifier gives
\[
 \log|\iota q_\iota|\ge\log|\iota\eta|-e_p,\qquad
 \alpha+\sum_{p<M}e_p\le C
 \tag{13}
\]
for all sufficiently large initial cutoffs \(M\). It does not give
this signed-error inequality for every arbitrary finite subset.

The archimedean bound for every automorphism implies that \(\eta\) is
algebraic: otherwise an automorphism could send the transcendental
\(\eta\) to \(N\eta\) for arbitrarily large integers \(N\).

Choose a finite normal reference field \(K_{\rm ref}\) containing
\(\eta\) and all untwisted frame, pairing and gauge data. Choose \(M\)
beyond the eventual threshold in (13) and every bad reference prime.
The untwisted local contents, saturated determinant and marked
exterior norms then contribute trivially outside the cutoff.

For each \(p<M\) and embedding
\(\nu:K_{\rm ref}\to\overline{\mathbb Q}_p\), choose an extension
\(\iota_\nu:\mathbb C\simeq\overline{\mathbb Q}_p\), and select
\[
 \theta_{p,\nu}=(\Theta(\iota_\nu))^m .
\]
Use the same twist at \(\iota_\nu\) and \(\iota_\nu j\). Outside the
cutoff use baseline data. This supplies a finite selected comparison
at the fixed scale; its choices precede any outer averaging endpoint.

Averaging (13) over reference embeddings and using the product formula
for \(\eta\) proves
\[
 S_\Gamma:=\sum_{p<M}\operatorname{av}_\nu
                  \log|\iota_\nu q_{\iota_\nu}|
 \ge k\operatorname{dirCost}-6kB_0-10mx^{999}.
 \tag{14}
\]
The finite reset family is not claimed to remain IsFitFamily or to
retain HeightLe globally. Equation (14) uses the original family's
eventual initial-segment inequality only.

Likewise \(K_{\rm ref}\) is not asserted to contain every selected
twisted coefficient. The chosen extensions evaluate those coefficients.
Only the untwisted reference data and \(\eta\) use product-formula
averaging. Enlarging the reference field afterward and automatically
averaging over new embeddings would require another argument.

## 6. Exact saturated determinant identity

Define
\[
 \Delta_\theta=\det b_\theta(X_\theta,Z_\theta).
\]
Since \(X_\theta=u_\theta Y\) and (4)--(5) hold,
\[
 \Delta_\theta=(A_Vh)^n\gamma_\theta^n
                  \det(Y^*AA^*Y),\qquad
 \Delta_\theta/\Delta_1=\gamma_\theta^n .
 \tag{15}
\]
The determinant is nonzero because \(A\) is surjective and \(Y\) has
independent columns.

Write \(t_{X,\theta,\iota}\) for the log of the actual exterior-coordinate
norm of the frame, and set
\[
 d_{X,\iota}(\theta)=t_{X,\theta,\iota}-t_{X,1,\iota};
\]
define \(t_Z,d_Z\) the same way. The determinant in primitive bases of
the two saturated images satisfies exactly
\[
 \log|D^{\rm sat}_{\theta,\iota}/D^{\rm sat}_{1,\iota}|
 =\log|\iota(\Delta_\theta/\Delta_1)|
       -d_{X,\iota j}(\theta)-d_{Z,\iota}(\theta).
 \tag{16}
\]
Both relative contents keep their signs.

Let
\[
 J_X=\sum_{p<M}\operatorname{av}_\nu
       [d_{X,\iota_\nu}(\theta_{p,\nu})
        +d_{X,\iota_\nu j}(\theta_{p,\nu})],
\]
and define \(J_Z\) similarly. Put
\[
 C_0=\sum_p\operatorname{av}_\nu
                  (t_{X,1,\nu}-t_{Z,1,\nu}).
\]
By (7), including the untwisted instance,
\[
 J_Z\le2C_0 .
 \tag{17}
\]

Let \(G_{\rm mix}\) be the sum of the two conjugate-slot saturated
determinant readings, minus their actual marked exterior norms, divided
by \(n\). Equations (4), (12), (15) and (16) give
\[
 G_{\rm mix}
 =S_\Gamma-\frac{J_X+J_Z}{n}
     -\frac2n\sum_{p<M}\operatorname{av}_\nu
                             \ell_{\theta_{p,\nu},\iota_\nu,n}.
 \tag{18}
\]
The product \(\gamma_\theta\overline{\gamma_\theta}\) is exactly why
the Hecke ratio appears here once.

Combining (11), (17), and the summable fit allowance yields
\[
 G_{\rm mix}\ge
 S_\Gamma-\frac{J_X+2C_0}{n}
    -\frac{2d}{n}rB_0-\frac{2(d-n)}n\log H_V.
 \tag{19}
\]

## 7. The upper comparison and cancellation of the second-frame content

Use squared arithmetic heights:
\[
 \mathcal H(X_1)=
 2\operatorname{av}_\sigma\log\|\bigwedge^n\sigma X_1\|
 +2\sum_p\operatorname{av}_\nu t_{X,1,\nu},
\]
and the analogous definition for \(Z_1\).

At each place the saturated determinant is bounded by the actual
marked exterior norm. Sum this inequality and apply the product formula
to the nonzero algebraic untwisted determinant. Since \(X_1\subset L_1\),
\[
 \Delta_1=\det\langle X_1,Z_1\rangle .
\]
This identity eliminates any need to assert that a Galois-conjugated
orthogonal projection is a contraction. With the rational Gram matrix,
\(\sigma\Delta_1\) is the mixed Gram determinant of
\((j\sigma j)X_1\) and \(\sigma Z_1\). Hadamard and permutation of the
reference embeddings therefore prove
\[
 G_{\rm mix}\le
     \frac{\mathcal H(X_1)+\mathcal H(Z_1)}n .
 \tag{20}
\]
The height definitions give the exact difference
\[
 \mathcal H(Z_1)-\mathcal H(X_1)=2a-2C_0 .
 \tag{21}
\]
Substitute (8), (14), and (19)--(21). The \(C_0\) terms cancel:
\[
 2\mathcal H(X_1)+J_X
 \ge nS_\Gamma-2drB_0
       -2(d-n)\log H_V-2a.
\]
Equivalently,
\[
 \frac{\mathcal H(X_1)}n+\frac{J_X}{2n}
 \ge \frac12 S_\Gamma-\frac dn rB_0
       -\frac{d-n}{n}\log H_V-\frac an,
\]
which is (1) after using the actual archimedean adjoint allowance.
No second table-preimage index remains.

## 8. The source arithmetic reading retains its outside terms

The leading term is the literal source direction cost:
\[
 \operatorname{dirCost}
 =\sum_\sigma \operatorname{jetSize}(w_0(\sigma))
                  -2\sum_p\operatorname{forcedPart}(p)\log p,
\]
where
\[
 \operatorname{jetSize}(n)=\log(n!)-n\log(\Omega/g)
\]
and
\[
 \operatorname{forcedPart}(p)=
 \sum_\sigma\frac{1-\chi_d(p)}2
 \sum_{\substack{e\ge1\\e\ {\rm odd}\ {\rm or}\ p=d}}
       (w(\sigma)/p^e-w(-p^e\sigma))_+ .
\]
These are the source definitions in
[AdmissibleData.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean)
and the exact definitions in
[LiveSum.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean),
with the sum conversion in
[SizeEstimates.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean). Ramified terms, proper prime
powers, Frobenius weights, nominal periods and factorial factors are
retained. They are not definitionally the native
\(\beta_p-\alpha_p\) profile.

The source's available scalar bounds may compare complete arithmetic
quantities. Such a bound does not identify the source endpoint columns,
saturated image lattices, marked tested space or selected twist
parameters with the native graph.


## 9. An explicit algebraic map and its exact comparison costs

The endpoint construction supplies a concrete map once actual source and
native frames of the same rank have been specified. It does not establish
the required rank matching or identify the two twist parameters.

Fix the actual source frames of rank \(n\) and put
\[
 C=X_1^*Z_1=A_Vh\,Y^*AA^*Y.
\]
This matrix is positive definite, and
\[
 X_\theta^*Z_\theta=\gamma_\theta C,\qquad
 Z_\theta^*X_\theta=\overline{\gamma_\theta}C.
 \tag{22}
\]
All adjoints here use the actual source metric. For an actual native graph
frame \(N_\kappa\) of that same rank define
\[
 \boxed{\mathcal T_{\theta,\kappa}
   =N_\kappa(\overline{\gamma_\theta}C)^{-1}Z_\theta^*.}
 \tag{23}
\]
Then \(\mathcal T_{\theta,\kappa}X_\theta=N_\kappa\), so its restriction
is an isomorphism of the two selected image spaces.

These matrices are algebraic. In addition to endpoint algebraicity of
\(X_\theta\), the all-automorphism bound for \(g_1\) in finite algebraic
class coordinates forces its entries to be algebraic: a transcendental
entry could be sent to arbitrarily large values. Hence the table frame
\(F=A_Vh g_1^*X_1\) is algebraic. At one prime away from a fixed twist's
conductor, clear the actual finite algebraic table gauges by an integer.
Comparison-form integrality at every identification then makes all output
coordinates of that multiple of \(Z_\theta\) bounded at every identification,
which forces algebraicity by the same universal-place argument used for
the endpoint lift. Equation (22) and invertibility of \(C\) make
\(\gamma_\theta\) algebraic as well. This does not assert algebraicity of
the separate endpoint clearing scalar \(c_\pi\).

### 9.1 The selected image index cannot be removed by choosing another inverse

Work in a finite local coefficient model as in section 4.0 and extend
its actual lattices afterward. At a selected finite place where
\(X_\theta\) is integral and \(N_\kappa\) is primitive, choose primitive
image bases and write
\[
 X_\theta=P_{\rm src}U_\theta,\qquad
 N_\kappa=P_{\rm nat}V_\kappa.
\]
Here \(U_\theta\) is integral and nonsingular, and \(V_\kappa\) is
unimodular. Every map sending the specified columns \(X_\theta\) to
\(N_\kappa\) restricts, in these bases, to
\[
 [\mathcal T_{\theta,\kappa}]=V_\kappa U_\theta^{-1}.
\]
It preserves the saturated image lattices if and only if \(U_\theta\)
is unimodular. Its exact domain of integral image is
\[
 \mathcal T_{\theta,\kappa}^{-1}(\Lambda_{\rm nat})
       \cap\Lambda_{\rm src}=X_\theta\mathcal O_\nu^n.
\]
Thus its normalized logarithmic determinant index, using \(|p|_\nu=p^{-1}\), is
\[
 e_{\theta,\nu}=-\log|\det U_\theta|_\nu
              =-t_{X,\theta,\nu}\ge0.
 \tag{24}
\]
This is the normalized index cost of a domain sublattice. Over a finite
local field, the literal logarithm of its quotient cardinality is this
quantity times the local degree over \(\mathbb Q_p\). The normalized
quantity is the one used in the embedding averages here. Clearing the
entire map by one scalar can cost more: if its Smith exponents, measured
in the same valuation units, are \(s_i\ge0\), the determinant cost is
their sum, while a scalar can cost \(n\max_i s_i\). An alternative ambient left inverse cannot change the
restriction determined by these columns.

The relative correction has the opposite sign from the paper's content
convention:
\[
 \sum_{p,\nu}\operatorname{av}
 [(e_{\theta,\nu}-e_{1,\nu})+
  (e_{\theta,\nu j}-e_{1,\nu j})]=-J_X.
 \tag{25}
\]
The absolute defect \(-t_{X,\theta,\nu}\) must not be confused with this
relative paired defect.

### 9.2 The full marked lattice requires a stronger divisibility identity

Put
\[
 \Gamma_\theta=\overline{\gamma_\theta}C,\qquad
 \mathscr R_{\theta,\nu}=Z_\theta^*(\Lambda_{\mathcal T_\theta,\nu}).
\]
This is an actual full-rank fractional lattice in the \(n\) output
coordinates. Because the integral columns \(X_\theta\) lie in the tested
space, (22) gives
\[
 \Gamma_\theta\mathcal O_\nu^n\subseteq\mathscr R_{\theta,\nu}.
\]
Equation (23) gives
\[
 \mathcal T_{\theta,\kappa}(\Lambda_{\mathcal T_\theta,\nu})
       =N_\kappa\Gamma_\theta^{-1}\mathscr R_{\theta,\nu}.
\]
Since \(N_\kappa\) is primitive, preservation of the full source marking
in the native marking is equivalent to
\[
 \boxed{\mathscr R_{\theta,\nu}
                 =\Gamma_\theta\mathcal O_\nu^n.}
 \tag{26}
\]
For a basis matrix \(B_{\mathscr R}\), the normalized logarithmic determinant index of the
necessary domain restriction is
\[
 v_\nu(\det\Gamma_\theta)-v_\nu(\det B_{\mathscr R})\ge0,
 \qquad v_\nu(a)=-\log|a|_\nu.
\]
This follows by taking the preimage of \(\Gamma_\theta\mathcal O_\nu^n\)
under the surjection onto \(\mathscr R_{\theta,\nu}\); its kernel does
not affect the index. The available pairing integrality bounds do not
prove the equality (26). Selected-image preservation alone would not
justify transporting the exterior norm on the larger marking.

### 9.3 The archimedean price is an actual volume ratio

At the baseline, restrict \(\mathcal T=\mathcal T_{1,1}\) to the selected
source image. In the original source and native metrics,
\[
 \log\|\bigwedge^n(\mathcal T|_{\operatorname{range}X_1})\|_\sigma^2
 =\log\det\operatorname{Gram}_{\rm nat,\sigma}(N_1)
  -\log\det\operatorname{Gram}_{\rm src,\sigma}(X_1).
\]
Set
\[
 \mathcal A_1=\operatorname{av}_\sigma
                   \log\|\bigwedge^n(\mathcal T|_{\operatorname{range}X_1})\|_\sigma,\qquad
 E_1=\sum_p\operatorname{av}_\nu e_{1,\nu}.
\]
With the squared-height convention and primitive native baseline,
\[
 \boxed{H_{\rm nat}(N_1)
       =H_{\rm src}(X_1)+2\mathcal A_1+2E_1.}
 \tag{27}
\]
The untwisted source frame is integral at every prime, so \(E_1\ge0\);
\(\mathcal A_1\) is a signed actual volume ratio, not an assumed
nonnegative or small allowance. Equation (27) accounts for transport,
but does not bound it economically. In particular (23) contains
\(C^{-1}\), the scalar normalization, and the actual native frame;
the short bound on \(g_1\) does not bound their combined cost.

### 9.4 One fixed scalar family cannot reproduce an owner-selective matrix family

For this single source mixed family with fixed \(Y\), the cross-Gram
matrix is \(M_\theta=\gamma_\theta C\). Any fixed invertible changes of
the two column bases leave its relative matrices scalar:
\[
 M_1^{-1}M_\theta=\gamma_\theta I.
\]
For a native block, let \(B_j=R_jS_{\mathbf1}\). It is fixed and
unimodular, and the actual native pairing matrix is
\[
 K_\kappa=B_j^*
       \operatorname{diag}(t_{E,i}^2:i\ne j)B_j.
\]
If the block has rank at least two and one nonpivot owner has
\(\delta_p\ne0\), its owner twist changes one factor while leaving the
others fixed. The eigenvalues of the relative matrix are
\[
 \operatorname{spec}(K_1^{-1}K_\kappa)
 =\{1,\ldots,1,q_p\},\qquad
 q_p=(t_{E,p}/E_p)^2=(p/u_p)^{2\delta_p}\ne1.
 \tag{28}
\]
The positive capacity root \(u_p\) is not \(p\). Fixed left and right
column changes conjugate relative matrices and cannot turn (28) into a
scalar matrix.

Consequently no fixed invertible two-slot column changes identify this
one source mixed family with the native owner-selective pairing family
under those hypotheses. This does not exclude maps varying with the
twist, ownerwise source decompositions, or a different qualified tested
space. Such constructions would still have to preserve the original
population and pay their actual lattice, rank and metric costs. The
Hasse identity \(LJ=I\) supplies none of the missing Hecke-character
coefficient identities.

## 10. Precisely what remains

The construction proves a signed lower comparison on the actual source
endpoint images, with a canonical integral partner and explicit
marked-lattice costs. It leaves \(J_X\), the relative content of the
first actual lift image.

A full-chain source IndexLe bound cannot simply be applied to one
endpoint map without proving the relevant image comparison. Similarly,
the independent source upper height cannot be transferred to the
native graph: that graph has a proved positive-depth intrinsic height
lower bound, and its inherited selected rank does not satisfy a
near-full quota.

Section 9 constructs an algebraic coefficient map for chosen equal-rank
frames and computes its necessary lattice and volume costs. It does not
prove the rank matching, the required marked-lattice divisibility, or an
economical simultaneous twist identification. No such controlled map is
supplied by the common final scalar reading. The quantitative
native attachment and terminal acceptance therefore remain open.
