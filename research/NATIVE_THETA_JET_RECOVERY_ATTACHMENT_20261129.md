# Complete theta translation recovery at the original nominal orders

## 1. The positive result and its scope

There is an actual theta identity that repairs the loss of information caused
by taking one nominal jet. It reconstructs every theta section from that same
jet of its complete family of finite translates. The recovery uses one common
scalar, not inverses to the individual translated theta values.

This note proves the resulting coefficient and physical Hasse identities on
paper. It does not report a new Lean verification. Its arithmetic theta input
is the pinned compact source at
`72fead102f663d5c7a407964a13dc0cf9d977207`:

- `Lib/Shimura/GoodReduction/ThetaOrthogonality.lean`,
  `IsAppellHumbert.sum_shift_mul_shift`;
- `Lib/Weil/Construction/FockThetaFunctions.lean`,
  `Space.exists_entireTheta_eq`;
- `Lib/Weil/Construction/ConjugateJetDefs.lean`,
  `Space.VacuumExpansion`;
- `New/Curve/FrameSections.lean`,
  `Parameters.exists_finitePart_of_isTightFrame`;
- `New/Rows/GluedFormTheta.lean`, `Data.depth_indicator_jet`.

The first four declarations use actual theta functions, their finite Weil
vectors, and their actual translation operators. The last declaration
constructs a nonzero coefficient at prescribed **total orders**. It chooses
the distribution of those orders among the twelve coordinates. It does not
assert nonvanishing of every preassigned multiindex.

The construction below preserves every physical address and composes with the
existing integral Hasse inverse. Its theta coefficient norm is the finite
Weil/Haar norm. It does not identify that norm with the arithmetic Petersson
norm, identify the complete translation pairing with a later weighted class
sum, or supply a new good-forms/Selmer projection theorem.

## 2. The actual translation identity

Let

\[
W=\Theta(B,\chi)
\]

be the source's theta space for a positive Appell--Humbert datum on a full
lattice \(L\). Write

\[
h=\dim_{\mathbb C}W=\sqrt{[L^\vee:L]}.
\]

Let \(Q\) be a nonempty complete finite population of representatives
\(a_q\in L^\vee\): translation by every element of \(L^\vee\) permutes these
representatives modulo \(L\). This is exactly the hypothesis `ha` of
`sum_shift_mul_shift`. Put \(q_0=|Q|\), and let \(U_a\) denote the source's
`RealComplexForm.thetaShift`.

The source proves, for actual \(f,g\in W\),

\[
 h\sum_{q\in Q}(U_{-a_q}g)(z)(U_{a_q}f)(w)
   =q_0 f(z)g(w).                                      \tag{2.1}
\]

Let \(\ell\) be a fixed linear differential functional at the original
point. It can include the original period scale, factorial, invariant
derivatives, and fixed gauge: these remain linear in the section. Apply
\(\ell\) in the variable \(z\) to (2.1). A finite sum commutes with this
operation, and \(g(w)\) is constant in \(z\). Thus

\[
 h\sum_{q\in Q}\ell(U_{-a_q}g)U_{a_q}f
   =q_0\ell(f)g.                                      \tag{2.2}
\]

Every differential on the left has the same original order as \(\ell\).
There is no increase in polynomial degree and no appeal to jet
surjectivity.

Define the evaluation and synthesis maps by

\[
 E_\ell(g)_q=\ell(U_{-a_q}g),\qquad
 S_f(z)=\sum_{q\in Q}z_qU_{a_q}f.
\]

For \(c=\ell(f)\), the exact identity is

\[
 hS_fE_\ell=q_0c\,I_W.                               \tag{2.3}
\]

If \(c\ne0\), \(E_\ell\) is injective. The normalized recovery is
\((h/(q_0c))S_f\). In particular, a fixed nonzero jet detects the entire
theta space when its **complete translated family** is retained.

For the minimal quotient \(Q=L^\vee/L\), \(q_0=h^2\), so

\[
 S_fE_\ell=hc\,I_W.                                  \tag{2.4}
\]

More generally, if each quotient class occurs \(s\) times, then
\(q_0=sh^2\) and the scalar in (2.4) is \(shc=(q_0/h)c\).
In fact the displayed completeness hypothesis implies this uniform
multiplicity: its permutations give bijections between any two fibers
of \(Q\to L^\vee/L\). Nonemptiness gives \(s\ge1\), hence
\(q_0>0\) and \(h\mid q_0\).
For an unspecified representative population, (2.3) retains all factors
without assuming a multiplicity formula.

The source already uses (2.1), rather than an assigned evaluation map, in
`Space.exists_entireTheta_eq`. Its output includes `VacuumExpansion` data.
That structure records a complete finite translation index, the exact
cardinality \(N^{2f n}\), integral shift denominators, a natural multiplier,
and an identity for **every** linear functional. The multiplier must be
retained when specializing that particular expansion; it is not silently
set to one.

## 3. Where the nonzero nominal jet comes from

For source parameters \(D\), prescribe total orders \(m_\sigma\) satisfying

\[
 D.\mathrm{nominalWeight}(\sigma)\le m_\sigma
 \le D.\mathrm{nominalWeight}(\sigma)+D.x^{42}.
\]

`Data.depth_indicator_jet` constructs a single \(t\ne0\), with

\[
 |\tau(t)|\le
 \exp\!\left(\frac{D.fD.m}{D.k}D.b\right)
 \quad(\tau\in\operatorname{Aut}(\mathbb C)),           \tag{3.1}
\]

and, at each prime and embedding into \(\mathbb C_p\), a multiindex
\(\alpha\) and an actual indicator datum \(x_0\), such that

\[
 \sum_i\alpha(\sigma,i,())=m_\sigma
\]

and

\[
 p^{-D.\mathrm{forcedPart}(p)}\le
 \left|\iota_p\!\left(
 \frac{\kappa_0^{12}}{t}
 \Bigl(\prod_\sigma m_\sigma!\Bigr)
 [X^\alpha]\,T\bigl(\operatorname{datum}_{x_0}\bigr)
 \right)\right|_p.                                    \tag{3.2}
\]

Here \(T\) is the source's actual `Space.jetSeries`, at its stated scale
\(\overline{\pi_G}\,\mathrm{jetScale}\), and
\(\operatorname{datum}_{x_0}\) is `modDatum` with `Pi.single x₀ 1`.
Consequently the numerator in (3.2) is nonzero. This gives an actual
\(f\) and a nonzero \(c=\ell_\alpha(f)\) for (2.3), retaining the stated
factorials and period scale. Here and in section 4, the scalar is the
full normalized numerator

\[
 c:=\kappa_0^{12}\Bigl(\prod_\sigma m_\sigma!\Bigr)
 [X^\alpha]T\bigl(\operatorname{datum}_{x_0}\bigr),
\]

so that the quantity inside the finite norm in (3.2) is exactly \(c/t\).

Three quantifiers matter:

1. The total orders \(m_\sigma\) are prescribed before the construction.
2. The theorem chooses \(\alpha\) within those totals and chooses \(x_0\).
   Both must then be shared by the two physical profiles in a comparison.
3. The choices can depend on the finite place. The theorem's \(t\) is
   uniform; its \(\alpha,x_0\) need not be. It therefore supplies local
   recovery certificates with a uniform allowance, not automatically one
   globally fixed evaluation matrix whose coefficient has (3.2) at every
   prime.

The native coefficient attachment quantifies over \(\alpha\). Selecting the
source's \(\alpha\) is legal in an application only when that quantifier
really permits selection while retaining the original factorial reading
and complete nominal population. In particular, an all-nominal sum cannot
be replaced by the one selected coefficient. For an externally fixed
\(\alpha\), (2.3) remains true, but its nonzero scalar needs its own
nonvanishing argument.

## 4. Integral recovery and its exact scalar bill

Work in an integral coefficient lattice \(\Lambda\subset W\) stable under
the required translated operators. In a finite Schrödinger presentation,
this is the actual lattice of integral functions on the finite residue
set; translations permute its basis and multiply by roots of unity.
Suppose \(f\in\Lambda\) and the chosen normalization of \(\ell\) takes
\(\Lambda\) into the local coefficient ring \(\mathcal O\). Then

\[
 E_\ell:\Lambda\longrightarrow\mathcal O^Q,
 \qquad S_f:\mathcal O^Q\longrightarrow\Lambda
\]

are integral maps. Before any division, (2.3) is the common integral
recovery

\[
 (hS_f)E_\ell=q_0c\,I_\Lambda.                       \tag{4.1}
\]

This costs exactly the local scalar \(q_0c\), not a product of the
individual translated jet values. If the complete quotient multiplicity
has been identified, use the stronger integral synthesis identity

\[
 S_fE_\ell=(q_0/h)c\,I_\Lambda.                      \tag{4.2}
\]

The scalar price in (4.2) is
\(v_p(q_0/h)+v_p(c)\). In the convention \(|p|_p=p^{-1}\), (3.2) gives

\[
 v_p(c/t)\le D.\mathrm{forcedPart}(p).
\]

If a further common clearing factor \(a\) is used to make the jets
integral, replace \(\ell,c\) by \(a\ell,ac\) everywhere. Its price is
\(v_p(a)\). The common theta multiplier, the original class/level
cardinality, and this clearing factor are not erased by calling the
recovery integral.

At primes where the level cardinality is a unit its contribution is zero.
At the other primes the actual cardinality remains in the bill, unless a
specified paired determinant normalization cancels it. Likewise, the
common scalar can cancel between equal-rank profiles, but that algebraic
cancellation is distinct from proving an unnormalized integral left
inverse.

## 5. Exact conjugate norms of the complete evaluation frame

There is also an exact coefficient norm formula. Use the same finite
Schrödinger module \(W\cong\mathbb C^B\), \(|B|=h\), with its counting
inner product. A complete finite Heisenberg orbit has
\(q_0=sh^2\) elements with multiplicity \(s\). Let

\[
 c_b=\ell(e_b)
\]

for its actual residue basis. Translations and characters act by monomial
unitary matrices. Finite character orthogonality gives

\[
 E_\ell^*E_\ell
 =\lambda_\ell I_W,\qquad
 \lambda_\ell=\frac{q_0}{h}\sum_{b\in B}|c_b|^2.       \tag{5.1}
\]

For clarity, the elementary calculation uses
\((\rho(t,\psi)v)(b)=\psi(b)v(b+t)\). Expanding the two evaluations and
summing over \(\psi\in\widehat B\) kills unequal coefficient indices;
summing over \(t\in B\) then gives
\(h(\sum_b|c_b|^2)\langle v,w\rangle\). Repeating the orbit \(s\) times
gives (5.1). This is a coefficient/Haar identity, not a Petersson identity.

This calculation is unchanged under every field automorphism \(\sigma\):
roots of unity remain roots of unity and the full character set is
permuted. On the conjugated coefficient matrix,

\[
 \sigma(E_\ell)^*\sigma(E_\ell)
 =\lambda_{\ell,\sigma}I_W,\qquad
 \lambda_{\ell,\sigma}
 =\frac{q_0}{h}\sum_b|\sigma(c_b)|^2.                  \tag{5.2}
\]

Thus an actual bound \(|\sigma(c_b)|\le M_\sigma\) implies
\(\lambda_{\ell,\sigma}\le q_0M_\sigma^2\).
If the measured pairing is the **literal average** \(q_0^{-1}\sum_q\),
its scalar is \(h^{-1}\sum_b|\sigma(c_b)|^2\le M_\sigma^2\).
The original source normalization must be checked before using that last
cancellation. The source declarations
`Parameters.norm_jet_le_of_isAdmissibleComb` and
`exists_modKernel_integral_bound` in `New/Rows/MemberKernels.lean` provide
actual conjugate bounds for the relevant normalized jet vectors; their
constants and hypotheses must be specialized, not replaced by an assigned
height.

For two scalar multiples \(z_D\ell,z_E\ell\), (5.1) becomes the exact
matrix identity
\(E_{z_D\ell}^*E_{z_E\ell}
=\overline{z_D}z_E\lambda_\ell I\).
In the native Fock convention, which is linear in its first argument, the
corresponding ordered pairing has scalar
\(z_D\overline{z_E}\lambda_\ell\). It therefore
allows the original wheel readings to remain explicit, provided both
profiles use this same nominal functional and same translation frame.

## 6. Composition with the original physical Hasse rows

Let \(\Omega\) be the original complete physical address set, and let
\(T,R\in\operatorname{GL}_{|\Omega|}(\mathbb Z)\) be its existing Hasse
translation and inverse. No address is removed. Choose an integral
coefficient embedding

\[
 B_\Omega:\mathbb Z^\Omega\longrightarrow\Lambda
\]

and an integral coordinate recovery \(C_\Omega\) with
\(C_\Omega B_\Omega=I\). Such maps are literal coordinate inclusion and
reading when the original theta residue family contains the selected
distinct labels. Its capacity \(|B|\ge|\Omega|\), or an adequate embedding
of the actual smaller physical source, must be checked on the original
parameters; it is not supplied by (2.1).

The actual theta sections attached to a physical vector \(u\) are

\[
 G(u)=B_\Omega Tu,
 \qquad \mathcal E(u)=E_\ell(B_\Omega Tu).
\]

They are actual linear combinations of theta sections with integral
physical Hasse amplitudes. Equation (2.3) gives

\[
 R C_\Omega(hS_f)\mathcal E=q_0c\,I.                 \tag{6.1}
\]

With the complete quotient multiplicity known, replace \(hS_f,q_0c\)
by \(S_f,(q_0/h)c\). This recovers the original physical coordinates on
the same rows. In particular, for the original full-rank amplitude matrix
\(X_D\), it recovers every column of \(X_D\) from \(\mathcal E X_D\)
with one common scalar.

If the chosen coefficient vectors are mutually orthogonal and have common
Haar squared norm \(\nu\), so that \(B_\Omega^*B_\Omega=\nu I\),
then (5.1) gives the exact Gram identity

\[
 (\mathcal E X_D)^*(\mathcal E X_E)
 =\nu\lambda_\ell\,X_D^*T^*TX_E.                    \tag{6.2}
\]

Consequently the existing physical estimate
\(\|Tu\|^2\le U^4\|u\|^2\) becomes

\[
 \|\mathcal E u\|^2
 \le\nu\lambda_\ell U^4\|u\|^2.                    \tag{6.3}
\]

The same equation holds at every conjugate with
\(\lambda_{\ell,\sigma}\). For an original column rank \(r\), the
determinant factor is exactly \((\nu\lambda_\ell)^r\). It cancels in
the ratio of the two equal-rank Gram determinants. The original
determinant reading inside \(X_D^*T^*TX_D\) remains unchanged.
This is an identity for that paired Gram. The forward consumer's original
complement count \(k=d-n\) and its scalar-normalization terms must still be
used; \(r\) is not substituted for that complement count.

This does not change the separate retained-lattice preimage calculation.
The monotone degree-clearing lattice is preserved by \(T\) and \(R\), as
proved in `NATIVE_COMMON_RANGE_ARITHMETIC_ATTACHMENT_20261129.md`, section 4.
The theta recovery adds its displayed common scalar bill; it does not
license replacing the original retained index by an arbitrarily chosen
theta-space dimension.

## 7. Why complete translations matter

For the rational theta series in `NativeThetaCuspSchwartz.thS`, taking a
fixed polynomial jet at \(\zeta=0\) gives, up to its retained derivative
normalization,

\[
 \Theta_P\phi(\tau)
 =\sum_x\phi(x)P(x)e^{\pi i\operatorname{tr}(x^Tx\tau)}.
\]

It factors through the Gram-fiber operator

\[
 (C_P\phi)(S)=\sum_{x^Tx=S}\phi(x)P(x).              \tag{7.1}
\]

Absolute convergence with a polynomial factor follows from the same
Gaussian domination as the native theta convergence proof. On each
support lattice the Gram fibers are finite, since their trace bounds
every coordinate, so the regrouping is legitimate. If a rational row isometry \(A\) preserves
\(P\), then \(C_P(\phi\circ A^{-1})=C_P\phi\). Thus differences of
distinct isometric coefficient functions can be killed by this single
jet operator even when their Haar norm is positive. Full Jacobi
injectivity, which retains all \(\zeta\), cannot be applied after (7.1).

Equations (2.2) and (5.1) repair this loss by retaining the original
complete translation family. They do not assert that one weighted sum
\(\sum_q w(q)E_\ell(g)_q\) is injective: that is a single linear
functional at the fixed point, and its paired Gram there has rank at most
one. This statement does not bound the rank of a global family of such
functionals as the point varies. Nor do they assert
that arbitrary weights preserve (5.1). The exact weighted paired
operator is

\[
 E_\ell^*\operatorname{diag}(w)E_\ell,               \tag{7.2}
\]

which must be computed for the actual weights. Equal unit-modulus
weights on both sides of a pairing cancel pointwise and recover (5.1);
a different weighted class operator requires its own identity.

## 8. The precise downstream projection condition

The theta coefficient attachment above precedes the arithmetic good-forms
cut. For the source comparison forms write

\[
 u_\theta^*g_\theta=\gamma_\theta A,
 \qquad C=AA^*,\quad M_\theta=u_\theta^*u_\theta.
\]

`exists_comparison_forms` proves that
\(g_\theta A^*y\) is tested relative to the orthogonal complement of the
**full** range of \(u_\theta\). For a proposed smaller coefficient
space \(K\), with inclusion \(J\), keeping the full projection gives

\[
 \operatorname{Gram}(P_{\mathrm{full}}g_\theta A^*J)
 =|\gamma_\theta|^2J^*CM_\theta^{-1}CJ.              \tag{8.1}
\]

It is bounded below by
\(|\gamma_\theta|^2 C_KM_{\theta,K}^{-1}C_K\), where
\(C_K=J^*CJ\) and \(M_{\theta,K}=J^*M_\theta J\).
This is a lower determinant inequality; two such inequalities alone do
not prove a relative determinant comparison.

The exact equality needed to inherit the smaller tested cut holds when

\[
 M_\theta^{-1}CK\subseteq K.                         \tag{8.2}
\]

Without (8.2), the component inside the full lifted range but orthogonal
to \(u_\theta K\) is a real additional Gram term. A separate bound for
that term can replace invariance in a one-sided argument, but cannot be
omitted. Moreover, the source finite-place `DenominatorLe` theorem has
the dimension of its actual tested space in its hypothesis. A full-space
bound does not automatically become a smaller-rank bound on an arbitrary
coefficient subspace. An eligible eigenlift cut with its own retained
denominator estimate is one concrete way to discharge this condition.

Accordingly, (2.3)--(6.3) are a positive, reusable theta-level construction.
Applying them to the final native determinant requires identification of
the original complete translation pairing, its coefficient capacity,
the original retained rank and index, and the actual projected tested
operator. The construction neither assumes those identifications nor
replaces them by a newly chosen height.

## 9. Canonical preconditioning removes one invariance requirement

There is a constructive improvement to the cut in section 8. Keep the actual
source maps

\[
 u_\theta:U\longrightarrow V_\theta,\qquad
 g_\theta:\mathcal T\longrightarrow V_\theta,\qquad
 A:\mathcal T\twoheadrightarrow U,
 \qquad u_\theta^*g_\theta=\gamma_\theta A,
\]

where \(\mathcal T\) is the original `Data.Tables`, with its original Weyl
metric and local integral lattices. Since \(C=AA^*>0\), define the common
right inverse

\[
 S=A^*C^{-1},\qquad AS=I,\qquad
 f_\theta=g_\theta S.
                                                               \tag{9.1}
\]

Then \(u_\theta^*f_\theta=\gamma_\theta I\), and every
\(f_\theta y=g_\theta A^*(C^{-1}y)\) has the source's full-range
testedness. If a fixed subspace \(K\subset U\) is invariant under every
relevant \(M_\theta=u_\theta^*u_\theta\), then

\[
 P_{\mathrm{full}}f_\theta K
   =\gamma_\theta u_\theta M_\theta^{-1}K
   \subseteq u_\theta K.                                      \tag{9.2}
\]

Here invariance under the positive invertible \(M_\theta\) also gives
invariance under its inverse. The decomposition of each Hecke test space
into its full-lift part and its orthogonal complement now transfers
testedness to \(u_\theta K\). Thus this construction needs
\(M_\theta K\subseteq K\), rather than the stronger
\(M_\theta^{-1}CK\subseteq K\) in (8.2). It does **not** need
\(C\) to commute with the Hecke operators.

The source's `Data.exists_common_hecke_rallis`, as used in
`New/Rows/RowVolume.lean`, realizes the lift Gram operators through actual
Hecke operators. This gives a concrete reason to examine common invariant
eigenlift cuts. The additional hypothesis of `denominatorLe_rowBudget`
must still hold for the selected cut: it must be spanned by its own
eligible lifted eigenvectors with the stated Selmer-controlled rows.
Neither an arbitrary rational subspace nor a desired dimension supplies
that hypothesis.

### 9.1. The metric is exact, but the integral lattice must be retained

The actual table subspace attached to the preconditioned cut is

\[
 \mathcal D_K=SK\subset\mathcal T,
 \qquad S^*S=C^{-1}.
                                                               \tag{9.3}
\]

Thus \(S\) is an isometry from \(U\) with metric \(C^{-1}\) to its
image in the original table space. Restricting \(g_\theta\) to
\(\mathcal D_K\) preserves the original archimedean operator bound in
that inherited metric; no estimate of \(\|C^{-1}\|\) in the original
metric is being assumed. All vectors in this restricted image have the
smaller-cut testedness from (9.2).

However, its finite lattice is the **intersection with the actual table
lattice**, not a freely assigned copy of \(\mathbb Z^d\). In the source
proof of `norm_det_compressedGramOp_padic_le`, the integral Fock-dual test
vectors live in the full table space. Their projections to
\(\mathcal D_K\) need not be integral. This is the remaining restriction
cost, even though the preconditioned adjoint identity is exact.

The following calculation makes that cost explicit. Suppose that
\(\mathcal D_K\) has a rational coefficient realization in the actual
table coordinates, and fix a rational basis matrix \(Z\) for it. This is
an additional condition: rationality of \(K\) in some other coordinates
does not establish rationality of \(SK\) in the source tables. Write

\[
 d=\dim K,\qquad Q=Z^*WZ>0,\qquad
 q=\det Q\in\mathbb Q_{>0},\qquad
 H=\operatorname{smallHookNumber}(j),
                                                               \tag{9.4}
\]

where \(W\) is the original integral Weyl Gram matrix, repeated over the
actual table classes and members. The symbol \(H\) here is the source
hook number, not the theta dimension \(h\) of section 2. Choose an
orthonormal inclusion \(i:K\hookrightarrow U\) and write \(AZ=iB\),
where \(B\) is invertible. With

\[
 G_\theta=(g_\theta Z)^*P_{u_\theta K}(g_\theta Z),
 \qquad
 E_\theta=H^d\frac{\det G_\theta}{q},
\]

the original dimensions give the exact identities

\[
 \det M_{\theta,K}\,E_\theta
   =H^d|\gamma_\theta|^{2d}\frac{|\det B|^2}{q},
 \qquad
 \frac{\det M_{1,K}}{\det M_{\theta,K}}
   =\left|\frac{\gamma_1}{\gamma_\theta}\right|^{2d}
      \frac{E_\theta}{E_1}.
                                                               \tag{9.5}
\]

The common metric and recovery determinants cancel in (9.5), before any
inequality. This is a genuine cancellation; it does not identify the
intersection lattice or prove its index bound.

### 9.2. Exact archimedean and finite prices

Put \(\beta_\infty=2rB_0\), the actual comparison-form allowance. Rationality
of \(Z\), the source all-conjugate norm bound, and smaller-cut tested
projection imply, for every \(\sigma\in\operatorname{Aut}(\mathbb C)\),

\[
 |\sigma(\det G_1)|\le e^{d\beta_\infty}\frac{q}{H^d},
 \qquad |\sigma(E_1)|\le e^{d\beta_\infty}.
                                                               \tag{9.6}
\]

For each prime \(\ell\), retain clearing matrices
\(L_\ell,R_{\ell,\iota}\) satisfying the two distinct integrality
requirements of `DenominatorLe`: the first family is integral at every
embedding above \(\ell\), and the second at the specified embedding and
is tested. These matrices must clear the actual tables \(Z\), uniformly
for the relevant fit family. If

\[
 e_\ell\ge
  -\log|\iota(\overline{\det L_\ell})|_\ell
  -\log|\iota(\det R_{\ell,\iota})|_\ell,
\]

and the selected cut has `DenominatorLe` allowance \(\beta_\ell\), then
the determinant of the cleared pairing gives

\[
 \log|\iota(E_\theta)|_\ell
 \le dr\beta_\ell+e_\ell
       +d\log|H|_\ell-\log|q|_\ell.
                                                               \tag{9.7}
\]

The two conjugate clearing determinants have not been replaced by a square
unless their norms are known equal. For rational common clearing matrices
\(L_\ell=R_{\ell,\iota}\), their contribution is
\(-2\log|\det L_\ell|_\ell\).

Consequently, assuming the displayed local costs are summable, the extra
cost beyond the original \(d\beta_\infty+dr\sum_\ell\beta_\ell\) is

\[
 \boxed{\ \log q+\sum_\ell e_\ell-d\log H\ }.      \tag{9.8}
\]

This is the signed cost in a `HeightLe` certificate. In the ordinary
integral-coordinate case, if \(Z\) already lies in all the required table
lattices, one may take both clearing matrices to be the identity, leaving
\(\log q-d\log H\). The actual class-dependent `weylGauge` conditions
must be checked before making that specialization.

The product formula makes (9.8) independent of a rational change of basis
\(Z\mapsto ZR\); it does not make it vanish. Indeed, \(q\) acquires the
factor \(|\det R|^2\), while the clearing matrices acquire \(R^{-1}\),
and their summed determinant costs change by the opposite amount. Moving
\(q\) between the archimedean normalization and the finite bounds merely
moves the same cost between places.

If the actual subspace \(\mathcal D_K\), its metric and its integral
intersection lattice are identified with the existing physical anchored
frame, the previously proved Gram/discriminant estimate can pay this
cost. In ordinary physical coordinates that estimate is
\(\log\det(J^TJ)\le5d\log U\); any Weyl weights and the displayed hook
normalization must still be included. Canonical preconditioning alone
does not establish this identification, a short basis, or the original
physical retained index.

The source inputs for this section are `exists_comparison_forms`,
`normSqAt_comparisonForm_le`, `det_compressedGramOp`,
`norm_det_compressedGramOp_padic_le`, `AuxPair.normSqAt_starProjection_le`,
`denominatorLe_rowBudget`, and `weylGram_mul_fockPairing`, at the pinned
commit in section 1. The separate auxiliary
[`SourceForwardHeightConstruction`](../scripts/alpoge_forward_height/SourceForwardHeightConstruction.lean.in)
applies the finite determinant theorem to the **original source rows**,
with their retained rank and full complement. This new restriction
calculation changes neither that construction nor its verification
status, and it is not a replacement for the physical Hasse attachment.
