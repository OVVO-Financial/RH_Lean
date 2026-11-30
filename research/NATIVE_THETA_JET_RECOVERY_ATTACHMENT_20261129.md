# Complete theta translation recovery at the original nominal orders

## 1. The positive result and its scope

There is an actual theta identity that repairs the loss of information caused
by taking one nominal jet. It reconstructs every theta section from that same
jet of its complete family of finite translates. The recovery uses one common
scalar, not inverses to the individual translated theta values.

This note proves the resulting coefficient and physical Hasse identities on
paper. The native paired-choice lemmas used in section 11 are separately
hosted-verified in `NativePairedCoefficientChoice.lean`, blob
`589507aecffb96bdd878c2c1d32fea29e958fab2`, at branch commit
`8eb60a8d02b856321d404d5f8750441a100c5dbe`:
[warnings-fatal research job 141601664408](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46343833085/job/141601664408).
This receipt does not certify the other paper constructions or the pending
isolated source modules. The arithmetic theta input is the pinned compact source at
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

## 10. Integral orbit homothety restricts without adding retained rank

The next theorem in the same pinned ThetaOrthogonality file,
IsAppellHumbert.exists_proportional_orbit_lattice, is stronger than
complex irreducibility. Fix a valuation ring \(\mathcal O\subset\mathbb C\)
with fraction field \(\mathbb C\). Its hypotheses are an integer \(N\)
with \(NL^\vee\subset L\), \(N\in\mathcal O^\times\), and multipliers
\(\eta(a)\) satisfying
\(\eta(a)\eta(-a)\in\mathcal O^\times\) for every \(a\in L^\vee\).
It compares submodules stable under the actual operators
\(\eta(a)U_a\). For pure theta shifts one takes \(\eta=1\).
At a \(p\)-adic place, additive valuations below are normalized by
\(v(p)=1\).

### 10.1. Exact restriction and the content bound

Let \(\Lambda\subset W\) be an actual finite free, full-rank
\(\mathcal O\)-lattice stable under these operators, and let
\(0\ne f\in\Lambda\). Write \(\Lambda_f\) for the smallest stable
\(\mathcal O\)-submodule containing \(f\). Then the cited theorem gives

\[
 \Lambda_f=a\Lambda,\qquad a\ne0.                    \tag{10.1}
\]

Indeed, apply it to a basis of \(\Lambda\) and the singleton \(f\).
Its equivalence holds for every stable submodule. Taking that submodule
first to be \(\Lambda_f\), and then \(a\Lambda\), gives both inclusions.
Since \(f\in\Lambda\), \(a\Lambda\subseteq\Lambda\), so \(v(a)\ge0\).
If \(\ell(\Lambda)\subseteq\mathcal O\) and \(c=\ell(f)\ne0\), then

\[
 0\le v(a)\le v(c).                                  \tag{10.2}
\]

To see the upper bound, write \(f=ax\), \(x\in\Lambda\), and use
\(c=a\ell(x)\). In particular \(c\Lambda\subseteq\Lambda_f\).
For the original complete quotient orbit with its unit central
multipliers, the stable module uses that same complete orbit; no new
translation labels are required.

Crucially, a fixed complex subspace \(K\subset W\) need not itself be
translation-stable. Since multiplication by \(a\ne0\) preserves \(K\),

\[
 \Lambda_f\cap K=a(\Lambda\cap K).                    \tag{10.3}
\]

Thus, for an intersection lattice of rank \(d_K\), the relative local
determinant valuation is exactly \(d_Kv(a)\), bounded by \(d_Kv(c)\);
the logarithmic index price includes the factor \(\log p\).
The exponent is the retained rank \(d_K\), not the ambient theta
dimension. For the original injective physical column map
\(Y=B_\Omega TX\) of section 6, this also reads
\(Y^{-1}(\Lambda_f)=aY^{-1}(\Lambda)\), on its same retained
coefficient domain. Also, for any one common complex-linear map \(F\),

\[
 F(\Lambda_f)=aF(\Lambda),\qquad
 F(\Lambda_f)\cap K'=a\bigl(F(\Lambda)\cap K'\bigr).   \tag{10.4}
\]

No equivariance of \(F\) is required for (10.4) after (10.1) has been
established. An identified common pushforward can therefore avoid
constructing a separate inverse-table basis. The required equality
with the *actual* arithmetic lattice must still be proved.

### 10.2. The original level, jet factors and conjugate places

The finite theta chart used in the source's
Space.exists_entireTheta_eq and FrameSections has the displayed
dual-lattice exponent \(N\). In the depth-indicator construction its
choice is \(N=G:=D.gProd\), with \(\delta=\pi_G\) and
\(\pi_G\overline{\pi_G}=G\). Its existing translation population has
cardinality \(q_0=G^{24D.f}\) for the twelve-coordinate space.
Consequently the unit hypothesis and unit level factor hold at
\(p\nmid G\). This argument supplies no such conclusion at \(p\mid G\).

The finite Weil phases have unit norm at every finite embedding:
Parameters.norm_map_psi₀ and
IsAppellHumbert.valuation_exp_riemannForm give the relevant unit
statements. In the source's geometric section realization,
exists_sections_of_translation_stable in
ThetaGroup/ComplexComparison proves the more general
\(\eta(a)\eta(-a)\)-unit condition from its actual translation lifts.
That proof does not assert translation stability for Data.Tables.

The jet normalization also has an explicit source check. Put
\(M=\sum_\sigma m_\sigma\), let \(f_0\) be the indicator datum scaled
by \(\kappa_0^{12}\), and let
\(\ell_0=\bigl(\prod_\sigma m_\sigma!\bigr)[X^\alpha]T\) at the
original scale \(\overline{\pi_G}\,\mathrm{jetScale}\). Thus
\(\ell_0(f_0)=c\) is exactly section 3's numerator. The quotient
\(\prod_\sigma m_\sigma!/\prod_{\sigma,i}\alpha(\sigma,i,())!\)
is an integer, so changing from the normalized monomial derivative
to this total-order factorial introduces no denominator.

Use isAdmissibleComb_name with its actual algebraic generator
\(g=D.\mathrm{piGBar}\), denominator parameter \(q=1\), and the
indicator datum. Its denominator is
\(\operatorname{absNorm}((\overline{\pi_G}))^{12}=G^{12D.f}\),
by absNorm_piGBar. Its translations satisfy \(\pi_G x\) integral,
so IsAdmissibleComb.smul_mem gives
\(bf_0\in\mathrm{standardData}_{\pi_G}\) with \(b=G^{12D.f}\).
This is sharper than substituting the natural generator \(G\) into
smul_vacuumDatum_mem_standardData. Next,
norm_jet_jetSeries_le_one makes the jet at scale
\(\overline{\pi_G}\,P.d\,\mathrm{jetScale}\) integral on this module.
By homogeneity, that functional is \(a_m\ell_0\), where

\[
 a_m=(P.d)^M,\quad b=G^{12D.f},\quad
 c_{\rm int}=a_mbc,\quad t_{\rm int}=a_mbt.           \tag{10.5}
\]

These are stated source-module clearings. Applying (10.2) to a
particular finite theta chart requires its lattice to contain
\(bf_0\) and to lie in that standard-data module under the actual
chart identification; membership in standard data alone does not
identify an arbitrary chosen coefficient lattice.
At \(p\nmid P.d\,G\), both displayed clearing factors are units.
In general the depth-indicator estimate gives the exact safe bound

\[
 v_j(c_{\rm int}/t)
 \le D.\mathrm{forcedPart}(p)
    +12D.f\,v_p(G)+M v_p(P.d),\qquad
 \frac{c_{\rm int}}{t_{\rm int}}=\frac ct.           \tag{10.6}
\]

The corrected \(t_{\rm int}\) is still independent of the local choice
of \(\alpha,x_0\), since \(M\) is fixed by the prescribed total orders.
Its additional all-conjugate log-size is exactly
\(M\log(P.d)+12D.f\log G\). Keeping this term is necessary; the
homothety theorem does not declare it to lie within a particular
forward-height budget.

The source proves finHeisOp_mem_standardData, so the necessary
translation stability is available before the arithmetic projection.
It does not erase (10.5). At \(p\mid G\), use the complete recovery
(4.2), when its lattice-integrality hypotheses are met, with its
additional \(v_p(q_0/h)\), rather than applying the unit-level
homothety theorem. This keeps the original population.

For a conjugate pairing, apply the lattice statement at both \(j\)
and \(j\circ\mathrm{conj}\) using the actual conjugate identification.
Its determinant clearing cost is the sum of the two local costs,
not automatically twice either one. The explicit corrections are
rational and satisfy

\[
 a_m\overline{a_m}=(P.d)^{2M},
 \qquad b\overline b=G^{24D.f}.                     \tag{10.7}
\]

The jet value \(c\) need not be real. A single selected-place bound
does not bound its conjugate at the same place; section 3's possibly
different local choices must be checked against the original paired
family. Equal-rank cancellation is valid when both profiles use the
same established scalar and conjugate lattice identifications.

### 10.3. What the actual period map supplies

The exact source identity inner_adjoint_comparisonForm determines
each component of \(A^*F\) through the periods

\[
 \int \overline{F(g)\,f^{\natural}_i(g)}
                 \,\mathrm{tableTheta}(\zeta_i)(g)\,dg ,
                                                               \tag{10.8}
\]

with its displayed congruence-group cardinality, \(G^{\mathrm{loss}}\),
lineScale, glued-lattice Weil scalar and \(\kappa\) factors.
The definition of tableTheta is the class sum with the fixed
inclusion-matrix residue datum and the original Weyl polynomial.
Equation (10.8) is an adjoint-period identity. It does not identify
the table coefficient lattice, or its intersection with \(SK\), with
the image of the complete translated-jet lattice.

Likewise, tableTheta_adjoint_eq_zero gives the specific annihilation
of unwanted Hecke-tested components used in exists_comparison_forms.
It gives no integral surjectivity or lattice equality for (10.8).
The missing applicability condition for (10.4) is therefore precise:
one must identify the original table intersection
\(\Lambda_{\mathcal T}\cap SK\) as the indicated common image or
intersection of the stable theta lattices, in the original Weyl
gauges, with the period factors in (10.8) included.

Even an established (10.3) controls the *relative orbit content*.
It leaves the inherited determinant of \(\Lambda\cap K\) itself
in place. Thus it does not by itself pay the absolute signed
lattice degree \(\log q+\sum_\ell e_\ell-d\log H\) in (9.8).
It does remove the unnecessary demand that a retained subspace be
Heisenberg-invariant when the ambient lattice identification is
already available. This is a paper consequence of the cited
source theorem, with no new Lean verification claimed.

## 11. One integral choice serves a place and its conjugate

The two local witnesses in section 10 can be combined without a field
extension, including at the prime 2. More strongly, the same selection
applies directly to the source's qualified rank-one test forms. It
introduces no additional finite-place allowance in that application.

### 11.1. The three-choice lemma

Let an additive group carry two nonarchimedean magnitudes
\(n_1,n_2\): they are unchanged by negation and satisfy
\(n_i(u+v)\le\max(n_i(u),n_i(v))\). For any \(u,v\), one of

\[
 w\in\{u,v,u+v\}
 \quad\text{satisfies}\quad
 n_i(w)=\max(n_i(u),n_i(v))\quad(i=1,2).             \tag{11.1}
\]

For either magnitude, at least two of the three labeled candidates
attain the maximum. If the two input magnitudes agree, the inputs
themselves do; if they differ, the larger input and their sum do.
The last assertion follows by applying the ultrametric inequality
also to \(u=(u+v)-v\), or to \(v=(u+v)-u\).
Two subsets of a three-element label set, each of size at least two,
intersect. This proves (11.1), even when some candidates coincide.
Only the integer coefficients 0 and 1 occur. In particular, there
is no residue-field cardinality condition and no exception at 2.

### 11.2. Apply it twice to the actual depth-indicator witnesses

Fix the original totals \(m_\sigma\), modulus and prime, and the pair
of embeddings \(j\) and \(j\circ\mathrm{conj}\). Section 3 supplies
two witnesses \((\ell_1,f_1)\) and \((\ell_2,f_2)\), with the same
nonzero \(t\), such that, writing \(F_p=D.\mathrm{forcedPart}(p)\),

\[
 |j(\ell_1(f_1)/t)|_p\ge p^{-F_p},\qquad
 |j(\overline{\ell_2(f_2)/t})|_p\ge p^{-F_p}.        \tag{11.2}
\]

Here \(f_i\) is the actual indicator datum scaled by
\(\kappa_0^{12}\), and \(\ell_i\) includes
\(\prod_\sigma m_\sigma!\) and the original jet scale. Both chosen
multiindices have precisely the same prescribed totals.

First apply (11.1) on the datum space to the magnitudes
\(|j(\ell_1(-)/t)|_p\) and
\(|j(\overline{\ell_2(-)/t})|_p\). It selects
\(f\in\{f_1,f_2,f_1+f_2\}\) preserving both lower bounds in
(11.2). Next apply it on the functional space to
\(|j((-)(f)/t)|_p\) and \(|j(\overline{(-)(f)/t})|_p\).
It selects \(\ell\in\{\ell_1,\ell_2,\ell_1+\ell_2\}\).
Thus, among at most nine pairs, one has \(c=\ell(f)\) with

\[
 |j(c/t)|_p\ge p^{-F_p},\qquad
 |j(\overline{c/t})|_p\ge p^{-F_p},\qquad
 \left|j\left(\frac{\overline c c}{\overline t t}\right)\right|_p
       \ge p^{-2F_p}.                               \tag{11.3}
\]

The chosen pair may depend on \(p,j\); the original \(t\) remains
uniform. This does not assert one coefficient good at every finite
embedding simultaneously.

The normalized maps \(bf\) and \(a_m\ell\) use exactly (10.5).
The common factors work for both original witnesses and their sums:
standard data is a module, the jet is additive, and every multiindex
has the same total order \(M\). In particular
\(c_{\rm int}=a_mbc\), \(t_{\rm int}=a_mbt\) still satisfy
\(c_{\rm int}/t_{\rm int}=c/t\); no factor of 2 enters this local
bound. The sum of the two monomial functionals is a polynomial jet
with the same prescribed totals. The source's
norm_jet_jetSeries_le_one permits arbitrary integral polynomial jets,
so it does not require that sum to be a single monomial. Applicability
to a specified coefficient lattice still has exactly the chart and
lattice conditions stated in section 10.

### 11.3. Keep the complete population and its actual metric

Both indicators and both coefficient rows already belong to their
original complete populations. Keep all of those entries; the chosen
reading can simply be used as an auxiliary integer combination. If
one wants it to be a displayed coordinate, a permutation or a single
integral unimodular shear inserts the selected row or column. Duplicate
witness labels need no extra coordinate. These operations preserve the
complete coefficient lattice, rank, full square determinant up to sign,
and all determinantal ideals in a rectangular presentation. They do not
discard the other nominal coefficients or the other indicator data.

There is a necessary metric qualification. Distinct multiindices with
the same total orders can have different individual factorials
\(\alpha!\). Their common \(\prod_\sigma m_\sigma!\) jet
normalization does not make their Fock or Weyl weights equal.
Under a coordinate shear \(y'=Py\), retain the original metric by
\(W'=P^{-*}WP^{-1}\). Then \(\det W'=\det W\) for unimodular
\(P\), so the full factorial metric determinant is unchanged.
Keeping the old diagonal matrix after shearing would instead change
the metric, and is not justified. Likewise, a selected sum cannot be
assigned one of its summands' individual factorial weights.

For a measured dual norm, the safe statement is
\(\|\ell_1+\ell_2\|\le\|\ell_1\|+\|\ell_2\|\),
with the actual two norms; the analogous statement holds for the
sections. There is no asserted uniform bound relative to an arbitrarily
chosen first factorial weight. For the unchanged complete translation
frame, (5.1) applies to the selected functional itself:
\(E_\ell^*E_\ell=\lambda_\ell I\). Its same scalar
\(\lambda_\ell^r\) cancels between equal-rank profiles whenever
the common-frame hypotheses of section 6 hold. This cancellation is
an exact identity, not an estimate obtained by ignoring the weights.

### 11.4. A direct application to the original qualified test forms

There is also an actual-source application which does not require a
new identification of a residue lattice with the table lattice.
FitTwists.lean defines

\[
 \mathrm{IsTestForm}_p(\Xi)
 \iff \bigl(\forall\text{ PadicPlace }v,
                    \ \Xi\in\mathrm{integralForms}_v\bigr)
       \ \land\ \mathrm{IsTested}(\Xi).             \tag{11.4}
\]

The first condition is membership in valuation-ring submodules; the
second is membership in the specified orthogonal subspaces in
AuxPair.IsTested. Both are closed under addition. Hence (11.1) preserves
this literal qualification.

In heightLe_inv_ratio, its local assertion \(K\) fixes
\(\iota:\mathrm{PrimePadicIso}\) and the twist
\(\vartheta=(\theta\iota)^j\), while allowing the PadicPlace
instance to vary. Put

\[
 F=\mathrm{Pair.trivialLift}(H,\vartheta),\quad
 \rho=q_2.\mathrm{ratio}(\vartheta),\quad
 a(\Xi)=\frac{N^2\langle\Xi,F\rangle}{\rho},       \tag{11.5}
\]

where \(N\) is the source's U(1) class number. The original proof
invokes this same \(K\) at an embedding \(\jmath\) and at
\(\jmath\circ\mathrm{conj}\). Its two witnesses therefore have
the same target \(F\), ratio \(\rho\), qualification and nonzero
normalizer \(V\). The map \(a\) is additive, including with the
source's conjugate-linear first inner-product argument. One use of
(11.1) gives a single qualified
\(\Xi\in\{\Xi_1,\Xi_2,\Xi_1+\Xi_2\}\) with

\[
 |\jmath(a(\Xi))|_p\ge|\jmath(V)|_p p^{-F_p},\qquad
 |\jmath(\overline{a(\Xi)})|_p
       \ge|\jmath(\overline V)|_p p^{-F_p}.          \tag{11.6}
\]

DenominatorLe.rank_one_bound allows these same two test forms to
coincide. With \(P_F\) the projection onto \(\mathbb C F\), it gives

\[
 |\jmath(N\langle\Xi,P_F\Xi\rangle)|_p\le e^\beta.
                                                               \tag{11.7}
\]

Using the nonzero original \(F\) and \(\rho\), the exact identity is

\[
 \overline{a(\Xi)}a(\Xi)
 =\frac{N^4\|F\|^2}{\overline\rho\rho}
       \langle\Xi,P_F\Xi\rangle.                  \tag{11.8}
\]

Consequently (11.6)--(11.7) retain precisely the original finite bill,

\[
 |\jmath(\overline VV)|_p p^{-2F_p}
 \le e^\beta
       \left|\jmath\left(
          \frac{N^3\|F\|^2}{\overline\rho\rho}\right)\right|_p.
                                                               \tag{11.9}
\]

The source proves \(\rho\) real, so its displayed \(\rho^2\)
normalization is unchanged. The denominator contract requires
integrality and testedness, not an additional archimedean bound on
\(\Xi\); thus this selection adds no test-form norm price to that
contract. The original conjugate bound for \(V\) is unchanged too.
This establishes a common, quantitatively nonzero actual qualified
test for the original rank-one projected line, at every prime.

The source locations are FitTwists.lean, AuxPair.IsTested and
AuxPair.IsTestForm; HeckeValueHeight.lean, the local \(K\) in
heightLe_inv_ratio; RankOneDenominator.lean,
DenominatorLe.rank_one_bound; and LevelForms.lean, integralForms.
This is a paper consequence of those exact contracts. It resolves
paired choice for that source test without proving the distinct
equality of the complete physical Hasse/table lattices, their full
determinants, or the arithmetic maps required in sections 6 and 9.
It neither changes the retained rank nor replaces the original
complement exponent in the forward determinant theorem.

## 12. Controlled inclusions suffice; the canonical inverse is optional

Section 9 studies one construction for a prescribed smaller cut. Its
table-intersection cost (9.8) is not a universal prerequisite for a
forward determinant comparison. The full source proof uses a different
construction which avoids that cost altogether.

### 12.1. Keep the full comparison table and cancel its common determinant

For the full good-form space \(U\), put \(d=\dim U\),
\(L_\vartheta=\operatorname{range}(u_\vartheta)\), and

\[
 F_\vartheta=
 \det\left(H P_{L_\vartheta}g_\vartheta
                         g_\vartheta^*|_{L_\vartheta}\right),
 \qquad H=\operatorname{smallHookNumber}(j).
\]

Use \(g_\vartheta\) on the original **full** Data.Tables, without
restricting its domain to \(SK\). The actual common-map identity gives

\[
 \det(u_\vartheta^*u_\vartheta)F_\vartheta
   =H^d|\gamma_\vartheta|^{2d}\det(AA^*),\qquad
 \frac{\det(u_1^*u_1)}{\det(u_\vartheta^*u_\vartheta)}
   =\left|\frac{\gamma_1}{\gamma_\vartheta}\right|^{2d}
      \frac{F_\vartheta}{F_1}.                       \tag{12.1}
\]

LiftVolumeHeight.lean proves these determinant identities in
det_compressedGramOp. Its norm_det_compressedGramOp_padic_le uses the
full integral Fock-dual table family and a local Auerbach choice; its
norm_det_compressedGramOp_arch_le supplies the conjugate bound. Together
with ComparisonForms.lean, exists_comparison_forms, these are the
actual inputs used by heightLe_liftVolume_ratio. They require neither
a basis of \(\Lambda_{\mathcal T}\cap\operatorname{range}(A^*)\)
nor an estimate for \(C^{-1}\). The common determinant in (12.1)
cancels before either inequality. Thus exact equality with a physical
lattice, a whole-space isometry, and payment of (9.8) are not necessary
conditions for every possible attachment.

### 12.2. An actual adjoint inclusion can replace lattice equality

There is also a useful controlled inclusion when short vectors in a
specific lifted range are available. Let \(v_1,\ldots,v_d\) be
independent actual forms, integral at every finite embedding, with
\(\|v_i\|_\sigma^2\le e^B\). Let \(a_{\rm cls}>0\) be an integer
divisible by the relevant class-stabilizer orders, and put

\[
 z_i=a_{\rm cls}H g_1^*v_i.                         \tag{12.2}
\]

The local Fock-dual vectors in norm_det_compressedGramOp_padic_le
read \(H\) times the actual translated table coordinates. Pairing
their integral images under \(g_1\) with \(v_i\), and applying
LevelForms.lean, norm_inner_le_one with \(a_{\rm cls}\), proves
integrality of (12.2) in those same table lattices. The hook identity
used here is weylGram_mul_fockPairing. If the \(v_i\) span
\(L_1\), then \(g_1^*u_1=\overline{\gamma_1}A^*\) shows that
the \(z_i\) span \(\operatorname{range}(A^*)\).
For a smaller range \(L'\), they span \(g_1^*L'\); this need not
be the canonical subspace \(SK\).

The actual comparison-form operator bound gives

\[
 \|z_i\|_\sigma^2
 \le a_{\rm cls}^2H\exp(2rB_0+B).                  \tag{12.3}
\]

For the all-conjugate assertion, use the finite class-value realization:
its Weyl matrices and class weights are rational. Conjugating an
adjoint by \(\sigma\) gives the adjoint of the operator conjugated
by \(\mathrm{conj}\circ\sigma\circ\mathrm{conj}\); one does not
assume that \(\sigma\) commutes with complex conjugation. The source
bound holds for this automorphism too.

This produces an integral frame inside the actual intersection lattice,
which is sufficient for an upper determinant bound; equality of the
lattices is unnecessary. In the rational realization of (9.4),
Hadamard's inequality yields

\[
 \log q+\sum_\ell e_\ell-d\log H
 \le d\bigl(2\log a_{\rm cls}+2rB_0+B\bigr),       \tag{12.4}
\]

with no further clearing for the displayed integral frame. The hook
factor cancels. For algebraic coefficient realizations, retain the
all-conjugate determinant bounds and local integral inclusions instead
of silently treating \(q\) as rational. The class factor remains in
(12.4); choosing it from card_classAut_dvd_chosenGroupOrder requires
that declaration's actual rank hypotheses. This calculation does not
assert the required short spanning family in every smaller lifted range.

### 12.3. The source really pays its path and projection factors

CrudeRows.lean supplies the onto, twist-independent path map and its
period identity in exists_isTidy_integral_eq_gridPeriod. The same file
supplies one \(N\le\exp(x^{99}b^2)\) in
exists_mul_endPeriod_mem_embValRing and the archimedean estimate in
endPeriod_le. DualWeights.lean, exists_dual_pairing_of_isHCParam,
proves the integral dual identity \(CM_{\rm dual}=h_{\rm aux}I\)
and the matching norm duality. Thus crude_rows obtains actual spanning
forms with scalar-normalized integral twisted chains. Its common
\(h_{\rm aux}N\) scaling is included in the archimedean estimate;
the finite cancellation \(h_{\rm aux}\zeta_i\in
h_{\rm aux}\mathcal O\Rightarrow\zeta_i\in\mathcal O\)
is valid even at primes dividing \(h_{\rm aux}\).

MonomialCoefficientVector.lean, goodProjTranslate_mem_integralForms
and normSqAt_goodProjTranslate_le, then supplies the integral good
projection with its stated norm cost. These are the inputs to
SourceForwardHeightConstruction.exists_integral_completion. Writing

\[
 B_{\rm aux}=D.x^{99}+D.x_1^2D.b^2,\qquad
 C_\gamma=(2D.m^2)(2D.tD.x^{999}),
\]

the original quota and budget pay precisely
\(k(B_{\rm aux}+C_\gamma)\le D.\mathrm{rowDim}\,D.b\)
for \(k=D.\mathrm{rowDim}-n\). The source proof therefore already
has controlled spanning and integrality for its own completion; it
does not depend on the canonical table construction in section 9.

### 12.4. The weaker physical transfer still to establish

For the original physical retained family, let \(y_i\) be its proposed
actual images in \(D.\mathrm{rows}\). The forward application only
needs an upper comparison and a retained arithmetic inclusion:

\[
 \operatorname{covolumeSq}(\Theta_1y)_\sigma
       \le \exp(V_{\rm phys}+\varepsilon_\infty)
       \quad\text{for every }\sigma,
 \qquad
 D.\mathrm{IndexLe}(y,\delta_{\rm phys}+\varepsilon_{\rm ind}).
                                                               \tag{12.5}
\]

The second statement means the literal ShortAndEnough.lean contract:
at every \(\ell,\iota\), and every twist \(\vartheta\) prime to
\(\ell\), integral recombination matrices of the stated determinant
lower bound must send these \(y_i\) to rows whose
\(\Theta_\vartheta\)-images lie in integralForms. A controlled
extra determinant loss is permitted and belongs in
\(\varepsilon_{\rm ind}\). No lower-Gram estimate is required.
With actual independence, \(d=D.\mathrm{rowDim}\),
\(n\ge(1-4/D.b^2)d\), and the original \(k=d-n\), the source
construction gives the allowance

\[
 V_{\rm phys}+2\delta_{\rm phys}
       +\varepsilon_\infty+2\varepsilon_{\rm ind}+dD.b.
                                                               \tag{12.6}
\]

These conditions suffice for that forward application on the actual
source family. The attachment to the original physical certificate must
also retain its determinant reading for the fitted family and its complete
original population, including pivot, unserved and rank-zero factors.
An untwisted Gram upper comparison does not identify two different
twist-dependent determinant families. No such identification is silently
included in (12.5).

The integral Hasse inverse recovers physical coefficient coordinates;
it does not yet prove the arithmetic inclusion in (12.5). A transplant
using only the crude spanning family has a concrete larger cost. For
\(d>0\), choose \(d\) independent crude source vectors, and let
\(B\) send the coordinate basis to their untwisted lifts. Then
\(\|B\|^2\le d e^{B_{\rm aux}}\), so for any rank-\(n\)
coordinate matrix \(X\),

\[
 \det(X^*B^*BX)
 \le \exp\bigl(n(B_{\rm aux}+\log d)\bigr)
       \det(X^*X).                                  \tag{12.7}
\]

This coordinate comparison precedes any separately paid Hasse metric
price. It charges the crude allowance on the retained \(n\) directions,
whereas the original budget only pays it on \(k=d-n\). Further,
crude_rows gives \(\gamma(\vartheta)\Theta_\vartheta z\) integral;
its CostsSquares bound on the selected fit family does not itself give
the uniform-in-all-twists retained IndexLe of (12.5).

This is a limitation of the crude-path transplant, not of all source
embeddings. ShortAndEnough.lean, Data.short_forms, supplies the actual
maps \(B_s=q\,D.\mathrm{projectedPoincare}(s)\), with one positive
rational \(q\), and a spanning subset
\(S\subset D.\mathrm{integralRamified}\) for which

\[
 \|(\Theta_1B_s\phi)\|_\sigma^2
 \le\exp(D.\mathrm{mainHeight}-D.mD.\mathrm{remainder}
                         +D.\mathrm{logB}\,D.\mathrm{budget})
 \quad(\phi\in S).
\]

For every finite \(t\subset D.G\), every finite family in
\(\{B_s\phi:s\in t,\ \phi\in D.\mathrm{integralRamified}\}\)
has IndexLe at most
\(|t|\dim_{\mathbb C}(D.\mathrm{Column})D.\mathrm{budget}\).
The norm assertion is for the displayed spanning subset; the index
assertion applies to the larger integral image family. Identifying the
original physical family with this actual projected-Poincare family,
with its rank and determinant comparison, is therefore another
concrete sufficient route to (12.5). It is distinct from applying the
already source-derived analytic return without a physical attachment.

Common full-frame determinants remain available: for invertible square
\(X_D,X_E\), the factor \(\det(B^*B)\) cancels exactly from their
Gram ratio. That cancellation requires no isometry. It does not alone
establish the retained arithmetic inclusion or a comparison of the
original \(n\)-column Grams. Establishing (12.5) with the original
ranks and acceptable losses is a weaker, adequate target. This section
adds a paper construction and corrects the scope of (9.8); it adds no
conditional Lean interface or native closure claim.

### 12.5. An actual short-image realization by integral Hasse recovery

There is a constructive improvement to the last paragraph of 12.4:
the physical integer amplitude columns can be realized in the actual
short source span, with a proved upper Gram comparison and the source's
uniform retained index. This uses a choice of actual short forms rather
than an assertion that the physical coefficient coordinates already
are the source's column coordinates.

Keep the dimensions separate. Write \(d_{\rm src}=D.\mathrm{rowDim}\),
\(M=|\Omega|\) for the original physical address count,
\(m=|I|\) for the original nonempty physical bands, and \(n\) for
the original retained rank. The following construction is for \(m>0\).
Let \(E:\mathbb Z^I\to\mathbb Z^\Omega\) repeat a band coordinate
on every address in that band. Let \(T\) and \(R\) be the existing
integral physical Hasse translation and its inverse, and put \(J=TE\).
Choose one existing address in each band and let \(P\) read those
coordinates. Then

\[
 PE=I_m,\qquad L:=PR\in M_{m\times M}(\mathbb Z),\qquad
 LJ=I_m,\qquad \|L\|^2\le U^4.                  \tag{12.8}
\]

Here \(\|P\|\le1\), and the last inequality is the original
physical_energy bound for \(R\). NativePhysicalJetTransport.lean,
physical_inverse and physical_decode, supply the inverse identity.
Reading one representative is a coordinate decoder, not deletion of
physical rows: the Gram on the right below still sums over **all**
\(M\) original addresses. In particular this decoder introduces no
count denominator. All original nonempty bands are retained.

Choose the actual \(q,B,S\) from Data.short_forms and the actual
finite \(t\) from Data.enough_forms. Define

\[
\begin{split}
 H_{\rm short}&=D.\mathrm{mainHeight}-D.mD.\mathrm{remainder}
                         +D.\mathrm{logB}\,D.\mathrm{budget},\\
 W_t&=\sum_{s\in t}\operatorname{range}(B_s),\qquad
 r_t=\dim_{\mathbb C}W_t,\\
 \delta_{\rm src}&=|t|\dim_{\mathbb C}(D.\mathrm{Column})
                                      D.\mathrm{budget}\\
 &\le5d_{\rm src}\log(1+D.b^2)D.\mathrm{budget}.
\end{split}                                                    \tag{12.9}
\]

Since \(S\) spans the ramified columns and \(q>0\), the actual
vectors \(B_s\phi\), \(s\in t,\phi\in S\), span \(W_t\).
If \(m\le r_t\), choose \(m\) independent such vectors
\(y_i=B_{s_i}\phi_i\) and write \(Y e_i=y_i\). The same chosen
\(Y\) is used for both signed profiles and for every twist. Put

\[
 \mathcal F=YL,\qquad X_D=EA_D,\qquad
 \mathcal F(TX_D)=YA_D,\quad A_D\in M_{m\times n}(\mathbb Z).
                                                               \tag{12.10}
\]

These are actual source rows. Explicitly, their \(j\)-th column is

\[
 (YA_D)_j=\sum_{s\in t}B_s
       \left(\sum_{i:s_i=s}(A_D)_{ij}\phi_i\right),             \tag{12.11}
\]

and each parenthesized vector belongs to the actual
integralRamified module. Formula (12.11) also applies to any other
integer amplitude profile on these same bands, without changing
\(Y,L,q,t\), or the source's arithmetic maps.

**Uniform finite-place bound.** The index part of Data.short_forms is
stated for individual members of the union of images, but its proof
proves more: ModuleIndex.lean, IndexDvd.sup, controls the entire
valuation-ring span of those images. Its target module is the inverse
image of integralForms under the actual \(\Theta_\vartheta\).
Every integer coefficient in (12.11) belongs to every valuation ring.
Replacing the final subset_span step of the short_forms proof by
closure under these finite integer sums therefore gives

\[
                D.\mathrm{IndexLe}(YA_D,\delta_{\rm src}).       \tag{12.12}
\]

This has the original quantifiers over every prime, every embedding,
and every twist of level prime to that prime. It is independent of
the sizes of the entries of \(A_D\); \(L\) adds no finite loss.
It does **not** identify \(\delta_{\rm src}\) with the native
physical index \(\delta_{\rm phys}\). For the notation of (12.5),
one valid extra allowance is
\(\varepsilon_{\rm ind}=(\delta_{\rm src}-\delta_{\rm phys})_+\).
The upper bound in (12.9) is the original cheap source scale. A
comparison with a particular physical allowance still requires the
actual parameter and normalizer comparison; integer recombination
alone proves no inequality between those two allowances.

**All-conjugate upper Gram bound.** The actual short_forms bound and
Cauchy--Schwarz give, for the conjugated operator at every \(\sigma\),
\(\|(\Theta_1Y)_\sigma a\|^2\le
m e^{H_{\rm short}}\|a\|^2\). All entries of \(L,A_D,J\)
are integers, so they are unchanged by \(\sigma\). Thus

\[
 \operatorname{Gram}_\sigma(\Theta_1YA_D)
 \ \preceq\ m e^{H_{\rm short}}A_D^*A_D
 \ \preceq\ m e^{H_{\rm short}}U^4 A_D^*J^*JA_D,
\]

\[
 \det\operatorname{Gram}_\sigma(\Theta_1YA_D)
 \le e^{\,n(H_{\rm short}+\log m+4\log U)}
                      \det(A_D^*J^*JA_D).                       \tag{12.13}
\]

Here \(\operatorname{Gram}_\sigma\) is the positive Gram of the
coordinatewise \(\sigma\)-conjugated level-form values, with the
source's rational Weyl metric and class weights: its determinant is
the actual LevelForm.covolumeSq. It is not entrywise application of
\(\sigma\) to the original Hermitian Gram. The source lemma
norm_map_det_gram_le transfers the bound for every \(\sigma\) to
the required \(|\sigma(\det G)|\) bound, using both \(\sigma\)
and \(\mathrm{conj}\circ\sigma\circ\mathrm{conj}\). No
commutation of an arbitrary automorphism with conjugation is assumed.

For a full-column-rank \(A_D\), independence of \(Y\) preserves
exactly the original retained rank \(n\). The source chain is
injective, so its lifts preserve that rank too. No lower Gram bound
or isometry is used. The factor \(nH_{\rm short}\) is the source's
cheap retained allowance, not the crude complement allowance in
(12.7). It is not an unpaid \(nB_{\rm aux}\) transplant.
If the original positive native scalar gives
\(G_{\rm native}=Q_{\rm phys}A_D^*J^*JA_D\), then (12.13),
expressed relative to that Gram, has extra log determinant allowance
\(n(H_{\rm short}+\log m+4\log U-\log Q_{\rm phys})\).
The source rational \(q\) is already included in (12.9)--(12.13);
it is not silently identified with \(Q_{\rm phys}\) or a nominal
factorial normalizer.

**What the determinant already reads.** For the original full anchored
amplitude matrices \(\widehat A_D,\widehat A_E\in GL_m(\mathbb Q)\),
at any one fixed source twist \(\vartheta\),

\[
 \frac{\det\operatorname{Gram}(\Theta_\vartheta Y\widehat A_D)}
      {\det\operatorname{Gram}(\Theta_\vartheta Y\widehat A_E)}
 =\left|\frac{\det\widehat A_D}{\det\widehat A_E}\right|^2
 =\frac{\det(\widehat A_D^*J^*J\widehat A_D)}
       {\det(\widehat A_E^*J^*J\widehat A_E)}.                   \tag{12.14}
\]

The common source Gram cancels exactly. The same cancellation holds
for each conjugated realization. The original anchor determinants
are those of NativeTrueZeroSchurFit.amplitude_det; they are not
assigned new values. Applying (12.14) to the complete original list
of nondegenerate blocks retains its actual pivots, anchors and count
weights. Original unserved, rank-zero and scalar factors must still
be carried separately with their original multiplicities. A common
nonzero scalar cancels only between equal-rank matching factors.
The construction neither manufactures extra blocks nor discards a
zero scalar block. Empty retained determinants retain their value
one and do not account for a separate scalar factor.

Changing the twist is a different identity. On the selected span put

\[
 \zeta_Y(\vartheta)=
  \frac{\det\operatorname{Gram}(\Theta_\vartheta Y)}
       {\det\operatorname{Gram}(\Theta_1Y)}.
\]

Then the exact cross-twist ratio is

\[
 \frac{\det\operatorname{Gram}(\Theta_\vartheta Y\widehat A_E)}
      {\det\operatorname{Gram}(\Theta_1Y\widehat A_D)}
 =\zeta_Y(\vartheta)
          \left|\frac{\det\widehat A_E}{\det\widehat A_D}\right|^2.
                                                               \tag{12.15}
\]

If \(m=d_{\rm src}\), so \(Y\) spans all rows, then
\(\zeta_Y(\vartheta)=D.\mathfrak z(\vartheta)/D.\mathfrak z(1)\).
For a smaller span this identification does not follow. Completing
to an actual source basis
\(B=[Y,Z]\) and replacing \(\widehat A_D\) by
\(\operatorname{diag}(\widehat A_D,I_{d_{\rm src}-m})\)
gives the full source ratio in (12.15), with \(Y\) replaced by
\(B\). Such a completion is inside the original source row space;
every added direction is counted in the source complement. It is
not a new physical population or an assertion that the source's
complementary vectors are the original physical anchors.

For the original forward contract one still needs the actual quota

\[
 (1-4/D.b^2)d_{\rm src}\le n\le m\le r_t\le d_{\rm src},
 \qquad k_{\rm src}=d_{\rm src}-n,                              \tag{12.16}
\]

not merely the capacity \(m\le r_t\). The physical anchor count
is \(m-n\); it cannot replace \(k_{\rm src}\) unless
\(m=d_{\rm src}\). If (12.16) holds, (12.12)--(12.13) give a
valid source forward allowance

\[
 \log\det(A_D^*J^*JA_D)
 +n(H_{\rm short}+\log m+4\log U)
 +2\delta_{\rm src}+d_{\rm src}D.b.                            \tag{12.17}
\]

The source construction pays its own original complement in this
formula. What remains for the prescribed physical fitted determinant
is an equality, or a sufficiently controlled determinant comparison,
between this source twist action and the native fitted diagonal or
\(U_\vartheta\) on the same complete amplitude family, with its
actual scalar and factorial normalizers. Building the untwisted rows
\(YA_D\) and proving (12.14) does not prove that intertwining.
Equations (12.12)--(12.17) establish a concrete arithmetic realization
and its price; they do not identify two twist families by their
dimensions or by a common untwisted determinant.
