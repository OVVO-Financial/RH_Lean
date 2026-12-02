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
The isolated source theta recovery, qualified paired-test selection,
short-form integral span, paired-determinant primitive, and source-derived
native return subsequently passed together at
`b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`:
[complete hosted replay 141669815364](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46365150738/job/141669815364).
The [source proof receipt](SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129.md)
records exact source blobs, closure counts and scope. These receipts do not
certify the other paper constructions or the remaining physical/source
lattice inclusion. The arithmetic theta input is the pinned compact source at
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

### 12.6. One paired Auerbach basis for the actual finite table

The two-place selection extends to determinants and gives a useful
strengthening of the source's local Auerbach construction. This is a
paper proof. The additive three-choice lemma in
NativePairedCoefficientChoice.lean has the hosted receipt in section 1;
the determinant induction and this full source specialization have not
been compiled in a new Lean module.
In the finite lemma below \(n=\dim L\); this is not an identification
with the physical retained rank in 12.5.

**Finite determinant selection.** Let \(L\) be an \(n\)-dimensional
complex vector space, let \(Y:\mathbb C^n\to L\) be a basis, and let
\((\ell_a)_{a\in A}\) be a finite separating family of complex-linear
functionals. Fix two embeddings \(j_1,j_2\) into nonarchimedean fields
whose absolute values are at most one on integers. For each \(\nu=1,2\),
put

\[
 P_\nu=\max_{(a_1,\ldots,a_n)\in A^n}
       \left|j_\nu\det\bigl(\ell_{a_i}(Ye_k)\bigr)_{i,k}\right|.
                                                               \tag{12.18}
\]

Separation gives \(P_\nu>0\). Choose maximizing row families
\((a_i)\) and \((b_i)\) at the two places. Construct rows
\(\phi_i\in\{\ell_{a_i},\ell_{b_i},
\ell_{a_i}+\ell_{b_i}\}\) successively. At step \(i\), keep
the common already selected prefix. In the first determinant keep
the remaining \(a\)-suffix; in the second keep the remaining
\(b\)-suffix. Each determinant is additive in the current row.
Applying (11.1) to these two additive readings chooses \(\phi_i\)
without decreasing either current determinant norm. Induction gives

\[
 \left|j_\nu\det(\Phi Y)\right|\ge P_\nu,
 \qquad \Phi v=(\phi_i(v))_i.                       \tag{12.19}
\]

Each row of \(\Phi\) is an integer combination of the original
finite family. Multilinear determinant expansion, equivalently
integral Cauchy--Binet, expresses \(\det(\Phi Y)\) as an integer
combination of the original minors. The ultrametric inequality gives
the reverse inequality in (12.19). Thus one and the same row family
satisfies

\[
              \left|j_\nu\det(\Phi Y)\right|=P_\nu
              \quad(\nu=1,2).                       \tag{12.20}
\]

This includes residue characteristic two. Any qualification of the
witness rows closed under addition is preserved. The rank remains
\(n\). The integer row combinations need not extend to a unimodular
basis of the entire table; no such assertion is used. They are test
vectors inside the original complete table, whose other coordinates
and nominal factors are retained. For \(n=0\) the assertion is the
empty determinant identity with value one.

**A common normalized basis and all coordinate bounds.** Set

\[
                 Z=Y(\Phi Y)^{-1},\qquad \Phi Z=I_n.             \tag{12.21}
\]

For every original \(a\in A\) and every \(k\), Cramer's rule
expresses \(\ell_a(Ze_k)\) as the determinant obtained from
\(\Phi Y\) by replacing row \(k\) by \(\ell_aY\), divided
by \(\det(\Phi Y)\). That numerator is again an integer
combination of the original minors, so its norm at place \(\nu\)
is at most \(P_\nu\). Equation (12.20) proves

\[
               |j_\nu(\ell_a(Ze_k))|\le1
               \quad\text{for every }a,k,\nu.                  \tag{12.22}
\]

Both the selected coordinate identities and the bounds for **all**
original coordinates therefore hold in a single basis at the two
places. No numerical lower bound for \(P_\nu\) was needed. In a
basis-independent endomorphism determinant, changing from \(Y\)
to \(Z\) is conjugation, and its two determinant factors cancel.
This route has no separate absolute Pluecker-content allowance.
For the determinant of a prescribed frame itself, those factors do
not automatically cancel; (12.21) is not an unpriced change of its
original lattice or its original IndexLe.

**The literal source specialization.** In
LiftVolumeHeight.lean, norm_det_compressedGramOp_padic_le, the
finite functionals are

\[
 \ell_a(v)=\langle f_a,g_\vartheta^*v\rangle,
 \qquad v\in L,\qquad H=\operatorname{smallHookNumber}(j).
                                                               \tag{12.23}
\]

The \(f_a\) are precisely the source's Fock-dual table vectors,
with its chosen integral adjustments \(\delta_c\) of every
SmallClasses representative. The local identity called \(Y\) in
that proof reads \(H\) times the actual Weyl-gauge coordinate,
using weylGram_mul_fockPairing. Injectivity of \(g_\vartheta^*|_L\)
is exactly its hypothesis sep and supplies separation. The choices
\(\delta_c\) depend on the prime and can be kept fixed for
\(j_1=j_p\) and \(j_2=j_p\circ\mathrm{conj}\).

Apply (12.18)--(12.22) to this finite family. Since integer scalars
are real, the selected \(\phi_i\) are represented by the same
integer combinations \(f'_i\) of the \(f_a\). The original
integrality argument proves \(g_\vartheta f'_i\) integral at
every embedding above that prime. The bounds (12.22), through the
unchanged Weyl-gauge identity, prove that

\[
              g_\vartheta g_\vartheta^*(HZe_k)
\]

is integral at both selected places. The testedness hypothesis tst
in the source lemma gives the required IsTested condition for these
vectors, using \(HZe_k\in L\). This does not assert that every
Fock-dual first test is itself tested: the two families retain the
different roles required by DenominatorLe.

The projected pairing matrix of the first family
\(g_\vartheta f'_i\) with this second family is exactly the matrix
in basis \(Z\) of

\[
                H P_Lg_\vartheta g_\vartheta^*|_L.              \tag{12.24}
\]

Indeed, move \(g_\vartheta\) across the pairing and use
\(\phi_i(Ze_k)=\delta_{ik}\). Consequently, wherever the
original DenominatorLe hypothesis with allowance \(\beta\) holds,
its bound remains exactly
\(\exp(nD.r\beta)\), with \(n=\dim L\). The common basis
does not supply a DenominatorLe hypothesis at a second place where
one was not already known. The source's archimedean estimate is for
the same operator (12.24), independently of this basis, so it also
retains its original allowance. There is no additional factor for
adding test rows. All hook, class, Weyl-gauge and rank factors remain
those of the original proof; \(H\) has not been divided out at a
prime dividing \(H\).

For \(L=\operatorname{range}(\mathrm{goodLift}_\vartheta)\),
exists_comparison_forms and the argument in heightLe_liftVolume_ratio
provide sep, tst and the actual integral comparison map. The source
fit family supplies its stated DenominatorLe. The paired construction
therefore applies to that actual source situation. For a smaller
physical cut, it requires the same hypotheses for that cut: in
particular \(g_\vartheta g_\vartheta^*L\) must be tested against
\(L^\perp\), and the cut must have the appropriate DenominatorLe.
Full-lift testedness does not establish these smaller-cut conditions.

**What an integral theta recovery adds.** At any place where the
actually cleared matrices \(C,E\) are integral and satisfy
\(CE=sI\), let \(\mathcal P_j(Y)\) denote the largest norm of
an \(n\)-minor of a full-column-rank matrix \(Y\). Integral
Cauchy--Binet gives the two bounds

\[
 |j(s)|^n\mathcal P_j(Y)
       \le\mathcal P_j(EY)\le\mathcal P_j(Y).                  \tag{12.25}
\]

Thus the recovery adds at most \(n v_j(s)\) to the minimum
minor valuation, relative to the original \(Y\). The scalar may
be specialized to \((|Q|/h)a_mbc\) only when the synthesis
\(S_{bf_0}\) itself and the scaled evaluation are proved integral
in the relevant lattices. If only \(hS_{bf_0}\) is known integral,
retain \(|Q|a_mbc\); if further clearings are used, retain their
product in \(s\). This distinction remains at bad primes.
No division by \(h\), a class factor or a clearing scalar is
justified merely by the complex recovery identity. The paired
selection preserves whatever witness bounds (12.25) actually gives;
it does not improve the original frame's minor content.

Finally, this common paired basis changes neither the fixed-twist
anchored cancellation (12.14) nor the cross-twist identity (12.15).
The factor \(\zeta_Y(\vartheta)\) remains the volume ratio on
the specified span. It is the full source \(\mathfrak z\)-ratio
when that span is all source rows; it is not thereby the native
fitted diagonal. The result removes a simultaneous-basis-choice
condition for an already eligible arithmetic cut. It does not
replace the physical rank quota, alter the original complement
\(d_{\rm src}-n_{\rm ret}\), where \(n_{\rm ret}\) is the original
retained rank, or prove the remaining fitted determinant
comparison.

## 13. An actual source line at the original physical rank

There is a native-rank construction that does not embed the physical
bands into the source's entire row space. It places one fixed actual
source lift in each existing physical address. The resulting determinant
theorem keeps the original \(d,n,k=d-n\); its exact scalar and retained
prices are computed below. This is a paper construction. It does not
identify the fitted physical determinant with the source L-value ratio.

### 13.1. The actual line, class factor and unchanged addresses

Fix source data \(\mathscr D\), a source lift index \(j_0\), a pair
\(p_0=(\nu,z)\) with \(p_0.\mathrm{IsRankOne}(j_0)\), and an actual
IsFitFamily \(\theta\). Write \(\vartheta_\iota=(\theta\iota)^{j_0}\).
Use the normalized form in Data.Pair.trivialLift:

\[
 F_\vartheta
 =\kappa_0^{2z}(\overline{\pi_G}\,\mathrm{per})^{\deg}
     Y_\vartheta.\mathrm{trivialLift},
 \qquad
 \deg=\sum_\tau(c_\tau-z),\qquad Q_\vartheta=\|F_\vartheta\|^2>0.
                                                               \tag{13.1}
\]

The fixed gauge and factorial conventions of that source form have
not been removed. Let

\[
 b=p_0.\mathrm{denomBound}
   =G^{4fz}(G\,P.d)^{\deg},\quad
 M=\mathscr D.\mathrm{chosenGroupOrder},\quad C=b\sqrt M.
                                                               \tag{13.2}
\]

These are the definitions in AlgebraicPartDefs.lean. The declarations
trivialLift_apply, weylGauge_pointKernel_le_one and
isIntegralMeasure_intAlgPart in TriangleLevelExponent.lean prove that
\(C^2Q_\vartheta\) is integral at every embedding above a prime coprime
to \(\vartheta.\mathrm{levelNorm}\). The fit supplies that coprimality
at the prime indexing \(\vartheta_\iota\). In particular the conclusion
holds for every \(j\) above that prime, including \(j\circ\mathrm{conj}\).
The positive real \(\sqrt M\) is the actual class normalization, not a
replacement of \(M\) by one.

In one original physical block retain \(\Omega,T,E,J=TE\) and a
completed baseline \(JA_D\) of rank \(d\), with \(n\) retained columns
and the original \(k=d-n\) complementary columns. Let
\(q\in\mathbb Q_{>0}\) be the actual established physical Gram scalar
on this fixed nominal row: its physical coefficient pairing is
\(q\sum_a\overline{v_a}w_a\). A class multiplier belongs in \(q\)
only if it is actually in this metric. A mixed tested reading such as
\(h\rho z\overline{z'}/F\) is not automatically this positive scalar.

Tensor that physical map with the same \(F_\vartheta\) at every
existing address. Denote the resulting map by \(\Phi_\vartheta\).
At the address level it is \(v\mapsto(v_aF_\vartheta)_a\), and

\[
 \Phi_\vartheta T=(T\otimes 1)\Phi_\vartheta,\qquad
 \operatorname{Gram}(\Phi_\vartheta X)
       =qQ_\vartheta X^*X.                                    \tag{13.3}
\]

This uses one common line; different address-dependent multipliers
would not generally commute with \(T\). No address or retained
direction has been added. For fitted amplitude matrices \(A_\vartheta\)
on this same completed basis,

\[
 \frac{\det\operatorname{Gram}(\Phi_\vartheta JA_\vartheta)}
      {\det\operatorname{Gram}(\Phi_1 JA_D)}
 =\left(\frac{Q_\vartheta}{Q_1}\right)^d
      \left|\frac{\det A_\vartheta}{\det A_D}\right|^2.
                                                               \tag{13.4}
\]

The original \(q\), Hasse range determinant and address counts cancel
in this relative identity. At a fixed twist, the same identity
cancels \(Q_\vartheta\) between the D and E profiles.

### 13.2. Full recombination with the original complement exponent

Assume the fitted physical columns \(JA_{\vartheta_\iota}\) are
integral at every embedding above the indexed prime. The positive
capacity fit in NATIVE_POSITIVE_TWIST_FULL_RECOMBINATION_20261129.md
has this property. Its alternative gain fit has selected-place poles
and needs its additional retained correction; that correction is not
included in the following integral-column calculation.

Put \(s=C^2/q\), \(K=\sqrt{s}>0\), and use the actual paired sets

\[
       \Lambda_{\iota,j}
            =K\Phi_{\vartheta_\iota}(\mathcal O_j^\Omega).
                                                               \tag{13.5}
\]

Their cross pairing at \(j\circ\mathrm{conj}\) and \(j\) is integral:
its scalar is \(K^2qQ_{\vartheta_\iota}=C^2Q_{\vartheta_\iota}\).
Thus they satisfy the all-embedding paired-integrality hypothesis of
one_determinant. Take the full recombination matrix \(K I_d\), but
keep its actual complementary exponent \(k=d-n\). With
\(v_\ell(\ell)=1\), set

\[
 e_\ell=n(v_\ell K)_+\log\ell,\qquad
 \delta=\frac n2\log\operatorname{num}(s),\qquad
 \gamma_\iota=K,\qquad g=\log s.                              \tag{13.6}
\]

Here numerator and denominator are in lowest positive terms.
Then every finite sum of \(e_\ell\) is at most \(\delta\), and
\[
 |\det(KI_d)|_j\ge
      \exp(-e_\ell)|jK|^{\,k}.
\]
Also HeightLe \(g\) of the constant family \(|K|^{-2}\) follows
with the rational multiplier \(s\). For \(q=1\) this is exactly
\(\delta=n\log C\), \(g=\log C^2\). The \(n\) retained directions
are therefore paid; the argument does not replace \(k\) by \(d\).
These are explicit native lattice allowances, not an identification
with Data.IndexLe or a claim that they fit an already specified
smaller native budget.

Let
\[
 V_{\rm count}=\log\det\operatorname{Gram}(JA_D),\qquad
          |\sigma Q_1|\le\exp(A_F)\quad
          \text{for every }\sigma\in\operatorname{Aut}(\mathbb C).
                                                               \tag{13.7}
\]
The second bound is a required genuine all-conjugate upper bound.
The signed lemma heightLe_norm_trivialLift_sq does not supply
\(A_F\): its height witness uses a nontrivial multiplier.

The baseline allowance is
\(\alpha=V_{\rm count}+d(\log q+A_F)\). Applying one_determinant
to (13.4) gives the exact allowance

\[
 \begin{aligned}
 \alpha+2\delta+kg
  &=V_{\rm count}+d(\log q+A_F)
        +n\log\operatorname{num}(s)+k\log s\\
  &=V_{\rm count}+d(A_F+\log C^2)
        +n\log\operatorname{den}(C^2/q).
 \end{aligned}                                                \tag{13.8}
\]

Thus the old positive physical scalar, including its nominal
factorial, is retained in the calculation. The displayed simplified
denominator is the result of its cancellation, not an assumption
that \(q=1\).

\(V_{\rm count}\) includes the actual completed physical basis.
If only a retained allowance \(V_{\rm ret}\) is supplied, use
\(V_{\rm count}\le V_{\rm ret}+\sum_{\rm complement}\log\|z_i\|^2\).
For an existing sparse anchor \(Je_a\), the paid norm is at most
\(4\log U+\log|\Omega_a|\); a restored anchor \(D_aJe_a\)
also contributes \(2\log D_a\). These old complement costs remain.

### 13.3. The source reciprocal and the literal scalar residual

The actual source identity ratio_eq_intAlgPart_div gives

\[
 \frac{Q_\vartheta}{Q_1}
   =\vartheta.\mathrm{levelNorm}^{\,2z-1}\rho_{p_0}(\vartheta).
                                                               \tag{13.9}
\]

The conductor power is a unit at each indexed place. Therefore
heightLe_inv_ratio and IsFitFamily.heightLe_of_eq_zpow_mul give
HeightLe \(g_{\rm inv}\) of \(Q_1/Q_{\vartheta_\iota}\), where
\[
             g_{\rm inv}=6\mathscr D.B_0-\mathscr D.\mathrm{dirCost}.
\]
Combining its \(d\)-th power with (13.8) leaves HeightLe

\[
 V_{\rm count}+dC_F+n\log\operatorname{den}(C^2/q)
 \quad\text{of}\quad
 \left|\frac{\det A_{\vartheta_\iota}}{\det A_D}\right|^2,
 \qquad C_F=A_F+\log C^2+g_{\rm inv}.                          \tag{13.10}
\]

For every valid bound (13.7), \(C_F\ge0\). Indeed the scalar line
alone has HeightLe \(A_F+\log C^2\) of \(Q_{\vartheta_\iota}/Q_1\):
take multiplier \(C^2Q_1\), using its all-conjugate bound and the
integrality of \(C^2Q_{\vartheta_\iota}\). Multiply by the actual
inverse height. This gives HeightLe \(C_F\) of the constant family
one, and Heights.lean::HeightLe.nonneg proves the assertion.
Thus this uniform-line construction cannot spend the negative
inverse height as an independent physical gain while omitting its
corresponding scalar forward price.

For example, with fixed \(A_\vartheta=A_E\), put
\(a_D=\det A_D>0\), \(a_E=\det A_E>0\), and
\(\Delta=\det(J^*J)\). Since
\(V_{\rm count}=\log\Delta+2\log a_D\), applying the product
formula to the constant determinant family in (13.10) gives

\[
 0\le\log\Delta+2\log a_E+dC_F
                      +n\log\operatorname{den}(C^2/q).         \tag{13.11}
\]

The D baseline has canceled. This is an absolute volume inequality,
not a small signed D/E estimate. With a genuine native fitted
family, (13.10) instead retains that family's exact native
determinant reading. In particular the capacity fit still has the
signed reciprocal calculated in the positive-fit note.

A further uniform normalization \(c_\vartheta F_\vartheta\)
changes (13.4) by
\(|c_\vartheta/c_1|^{2d}\). Its actual normalization theorem and
finite corrections must accompany that \(d\)-th power. The source
identity cosetKernelSum_eq_fNatural concerns its specified kernel
sum and does not identify an arbitrary copied lift with a native
fitted diagonal.

### 13.4. What the common paired test does transfer

There is also an exact projected-test bound at the original
physical rank. Let \(P_J=J(J^*J)^{-1}J^*\), and let \(P_F\)
project onto the actual source line. The orthogonal projector
on the copied physical range is \(P_J\otimes P_F\), also for
the common positive metric scalar \(q\).

Take integral physical test matrices \(A,B\) with \(h\) columns,
and the same actual qualified source tests \(\Xi,\Xi'\) at every
address. Their projected pairing matrix is
\[
       \mathcal M
       =q\langle\Xi,P_F\Xi'\rangle\,A^*P_JB.
\]
The common-range block determinant identity proves
\(\Delta\det(A^*P_JB)\in\mathbb Z\). Hence the actual
DenominatorLe.rank_one_bound, with allowance \(\beta\), implies

\[
 |\iota(\det\mathcal M)|
   \le \exp(h\beta)\,
       |\iota(q/N_{\rm cls})|^h\,|\iota\Delta|^{-1},
 \quad
 N_{\rm cls}=|\mathrm{StdClasses}(Y_\vartheta.\mathrm{chosenLevel})|.
                                                               \tag{13.12}
\]

The physical determinant pays \(\Delta\) once; the source class
factor occurs \(h\) times. \(N_{\rm cls}\) is not silently
identified with \(M\). The common-test selection of section 11
preserves the actual tests' all-place integrality and their two
local nonvanishing readings. Formula (13.12) holds at a place
with the stated source DenominatorLe; selection does not create
that hypothesis at every other embedding.

This proves a projected-test determinant bound, not a retained
primal inclusion. Recovering \(F_\vartheta\) from a projected
test divides by its actual coefficient
\(\langle F_\vartheta,\Xi\rangle/Q_\vartheta\).
The source inverse-height proof already retains the jet, flat-ratio
and class normalizers in that calculation. Neither the nonzero
test nor the once-only \(\Delta\) supplies them for free in the
paired sets (13.5).

Finally these constructions may be multiplied only over the original
blocks, with their original \(d,n,k,q\) and incidence multiplicities.
They leave the old pivot, unserved-prime and rank-zero scalar ledger
in place. The source row-space dimension never enters this
native-rank construction, but summing (13.10) likewise does not
remove its nonnegative scalar residual or supply the remaining
native fitted determinant estimate.

## 14. Nonconstant source kernels and direct arithmetic cuts

The uniform-line calculation does not prohibit nonconstant kernels.
There is an explicit construction using different actual source lines
and the existing integral inverse Hasse map. There is also a direct
source denominator theorem for suitable proper cuts. The following
calculations separate these valid constructions from two incorrect
inferences about operator compatibility.

### 14.1. Different actual lines, without changing the physical addresses

Keep the same source data \(\mathscr D\) and one actual fit family.
For each original band \(i\), choose an eligible source pair \(p_i\)
and lift index \(j_i\), with \(p_i.\mathrm{IsRankOne}(j_i)\).
Repetitions are allowed. Let \(F_{i,\vartheta}\) be its normalized
Pair.trivialLift at the corresponding power of the twist, and
\(Q_{i,\vartheta}=\|F_{i,\vartheta}\|^2>0\). Retain their original
gauges, characters, factorials, denominator \(b_i\) and common
class integer \(M=\mathscr D.\mathrm{chosenGroupOrder}\).

On the original physical address space define

\[
 \Psi_\vartheta(v)_a=(Rv)_aF_{i(a),\vartheta},
 \qquad R=T^{-1}\in M_\Omega(\mathbb Z).
                                                               \tag{14.1}
\]

Thus the different source form spaces occupy the already existing
address summands; no new address or retained column is introduced.
With the same actual positive physical scalar \(q\) as in section 13,
the pulled-back kernel is

\[
       qR^*\operatorname{diag}
                  (Q_{i(a),\vartheta})R.
\]

It is generally nonconstant. The existing physical_inverse and
physical_decode identities give, for the original full anchored
amplitude matrix \(A_\vartheta\),

\[
 \operatorname{Gram}(\Psi_\vartheta JA_\vartheta)
       =qA_\vartheta^*
                \operatorname{diag}(n_iQ_{i,\vartheta})A_\vartheta,
 \qquad n_i=|\Omega_i|.
                                                               \tag{14.2}
\]

Consequently the exact cross-twist ratio is

\[
 \frac{\det\operatorname{Gram}(\Psi_\vartheta JA_\vartheta)}
      {\det\operatorname{Gram}(\Psi_1 JA_D)}
   =\prod_{i=1}^{d}\frac{Q_{i,\vartheta}}{Q_{i,1}}
           \left|\frac{\det A_\vartheta}{\det A_D}\right|^2.
                                                               \tag{14.3}
\]

Each original band occurs once in the source norm product, not
\(n_i\) times. All \(n_i\) remain in the baseline determinant.
No commutation of a nonuniform diagonal with \(T\) was used.
Both paid Hasse energy bounds imply

\[
 U^{-4}\operatorname{diag}(n_i)
       \preceq J^*J\preceq U^4\operatorname{diag}(n_i).
                                                               \tag{14.4}
\]

Hence replacing the full counting Gram \(J^*J\) by
\(\operatorname{diag}(n_i)\) changes its log determinant by at
most \(4d\log U\). This is a controlled comparison with the old
metric, not an unpriced change of metric.

Here is one explicit finite price; it is not claimed optimal.
Take \(b_*=\operatorname{lcm}_i b_i\),
\(C_*=\sqrt M\,b_*\), and \(s_*=C_*^2/q\). Then every
\(C_*^2Q_{i,\vartheta}\) is integral at every required embedding.
For integral fitted amplitude columns, the construction of
(13.5)--(13.8) works with this common clearing and the unchanged
\(k=d-n\). If the genuine bounds
\(|\sigma Q_{i,1}|\le e^{A_i}\) are supplied, its forward allowance
is at most

\[
 V_{\rm count}+4d\log U
   +\sum_i(A_i+\log C_*^2)
   +n\log\operatorname{den}(s_*).
                                                               \tag{14.5}
\]

The individual source inverse heights remove exactly the product
of norm ratios in (14.3). Each remaining scalar
\(A_i+\log C_*^2+g_{{\rm inv},i}\) is nonnegative by the same
scalar product-formula argument as in section 13. Thus this
particular factorized construction gives a real nonconstant
kernel and an explicit price, but no independent native gain
from the source norm product alone.

These \(p_i\) are actual source choices, not arbitrary new forms.
Nevertheless choosing them does not identify their jet orders
and characters with the prescribed native coefficient family.
In particular a native block with one fixed nominal multiindex
\(\alpha\) has not thereby acquired different \(\alpha_i\) in
different bands. Formula (14.3) still contains the source norm
product and the native fitted amplitude determinant as separate
factors. Its source norm factors are the L-value/conductor ratios
of (13.9); no cited identity identifies them with the native
quadratic-root capacity multipliers.

### 14.2. Separation restricts automatically; testedness has an exact condition

For the actual comparison forms put
\[
 u=u_\vartheta,\quad G_\vartheta=u^*u,\quad
 u^*\mathrm{gl}_\vartheta=\gamma_\vartheta\mathcal A,\quad
 \mathcal C=\mathcal A\mathcal A^*,
\]
where \(\mathcal A\) is the fixed surjection returned by
exists_comparison_forms. For any injective \(Y\) into the source
row space, \(\mathrm{gl}_\vartheta^*uY
=\overline{\gamma_\vartheta}\mathcal A^*Y\). This proves
separation on \(L_\vartheta=\operatorname{range}(uY)\) directly.
No new isometry or lower Gram estimate is needed for that step.

Let \(L_0=\operatorname{range}u\) and \(W=\operatorname{range}Y\).
The same identities give

\[
 P_{L_0}\mathrm{gl}_\vartheta\mathrm{gl}_\vartheta^*uY
       =|\gamma_\vartheta|^2uG_\vartheta^{-1}\mathcal C Y.
                                                               \tag{14.6}
\]

The source supplies testedness against \(L_0^\perp\).
Its range_goodLift_le and the lifted Hecke-polynomial identity
put \(L_0\) in each relevant test-kernel space. Testedness against
the larger space \(L_\vartheta^\perp\) therefore additionally
requires

\[
        G_\vartheta^{-1}\mathcal C W\subseteq W,
        \quad\text{equivalently }\mathcal C W\subseteq G_\vartheta W.
                                                               \tag{14.7}
\]

Together with the existing full-range testedness, this condition
also suffices: decompose a vector in a relevant test kernel and
\(L_\vartheta^\perp\) into its \(L_0\) projection and its
\(L_0^\perp\) component. The first is annihilated by (14.7),
and the second by the original testedness.

The condition is not implied by the adjoint identity. For a
two-dimensional linear-algebra example take
\[
 u=\operatorname{diag}(1,\sqrt2),\quad
 \mathrm{gl}=\operatorname{diag}(1,1/\sqrt2),\quad
 \mathcal A=I,\quad Y=(1,1)^{\mathsf T}.
\]
Then \(u^*\mathrm{gl}=I\), but
\(G^{-1}\mathcal CY=(1,1/2)^{\mathsf T}\notin\mathbb CY\).
Explicitly \(z=u(2,-1)^{\mathsf T}\) is orthogonal to \(uY\),
while \(\langle z,\mathrm{gl}\mathrm{gl}^*uY\rangle=1\).
This refutes that inference; it is not a counterexample to a
proved property of the actual source maps.

### 14.3. The exact price of restriction by an integral completion

Suppose the smaller tests really are eligible. For their second
family \(y'\), the stronger testedness gives
\(P_{L_0}y'=P_Ly'\). Complete the test pairing to the full
source dimension \(d_{\rm src}\), using an integral first
complement orthogonal to \(L\) and an eligible integral second
complement whose projections are in \(L_0\cap L^\perp\).
The full pairing matrix is block triangular, with diagonal
blocks the desired pairing \(B_L\) and the actual complementary
pairing \(B_c\). Hence the full DenominatorLe bound gives exactly

\[
 |\iota\det B_L|
       \le \exp(d_{\rm src}\,r\beta)\,
                                    |\iota\det B_c|^{-1}.
                                                               \tag{14.8}
\]

This retains the full exponent and the signed additional term
\(-\log|\iota\det B_c|\). To see the Gram that occurs, write
an actual source completion as \([uY,uZ]\), with Gram
\[
 \begin{pmatrix}G_{11}&G_{12}\\G_{12}^*&G_{22}\end{pmatrix}.
\]
The orthogonal complement vectors have Gram
\[
 S_c=G_{22}-G_{12}^*G_{11}^{-1}G_{12},\qquad
      \det S_c=\frac{\det G_{\rm full}}{\det G_{11}}.
                                                               \tag{14.9}
\]
If the actual first and second clearing matrices are \(C_L,C_R\),
then \(B_c=C_L^*S_cC_R\). Their determinants, as well as every
class, hook and metric factor already in \(S_c\), remain in
(14.8). Integral completion by itself supplies no upper bound on
the positive valuation of this complementary determinant.
The original physical \(\Delta=\det(J^*J)\) does not bound it
without a comparison with this actual source Gram.

This distinction persists even with an integral positive ambient
Gram. At the prime 5 take the metric
\(\operatorname{diag}(5,1,1)\), integral lattice \(\mathbb Z^3\),
\(L_0=\operatorname{span}(e_1,v)\), \(v=(0,1,2)\), and let the
tested Hecke-kernel space be \(L_0\). All rank-two minors of
the full projected pairing are integral, so its full determinant
bound has allowance zero. For \(L=\mathbb Cv\), the correctly
tested second vectors are orthogonal to \(e_1\); thus \(e_2\)
is eligible. Its projected self-pairing is \(1/5\).
The missing complementary pairing is exactly
\(\langle e_1,e_1\rangle=5\). Here \(v\)'s own counting Gram is
also 5; an actually identified physical projector would retain
that discriminant. The example only disproves automatic
restriction of the full determinant contract. It does not
invalidate the once-only physical-\(\Delta\) lemma.

### 14.4. The stronger direct source supplier bypasses that Schur division

The preceding completion price is not a universal requirement for
proper cuts. DenominatorBound.lean::denominatorLe_rowBudget
already applies to any \(Z\) spanned by vectors in \(Z\) with the
actual apt-label, lift, HasRow and SelmerLengthLe witnesses.
Its conclusion uses \(\dim Z\), not the dimension of a larger
space containing \(Z\).

For the specific twist family constructed in FitTwistsExist.lean,
the proof chooses the row and Selmer witnesses simultaneously
for every occurring good Hecke eigensystem. Fix such a system
\(\eta\) and one good tuple of labels \(c\). On
\[
 W_{\eta,c}
   =\mathrm{goodForms}\cap\mathrm{eigenPart}(\eta)
                         \cap\operatorname{range}(\mathrm{tupleIdem}(c)),
                                                               \tag{14.10}
\]
every vector has the same eligible label and lifted system.
The exact inputs are RowsExist.exists_hasRow_auxPair,
CharacterLiftNorm.lifts_auxLift, RowVolume.groupAlgAction_auxLift,
and the witnesses used in FitTwistsExist's application of
denominatorLe_rowBudget. Thus the lift of any subspace of
\(W_{\eta,c}\) satisfies that theorem's spanning hypothesis.
It receives the smaller-dimensional denominator bound directly,
without (14.8) or an inverse complementary Gram.

This strengthening uses the concrete constructed family and its
witnesses. It is not an additional field already present in the
abstract IsFitFamily record. For the physical construction one
must still choose enough actual vectors in such eligible
components with the required norm/index allowance, and verify
(14.7) for the comparison tests on their span.

The source Rallis results do identify \(G_\vartheta\) with a
scalar times an actual Hecke-algebra operator:
auxLift_injective_and_hasSum_inner and
exists_common_hecke_rallis supply this, while
auxLift_principalRep supplies equivariance at the chosen finite
group. They do not assert that the fixed comparison operator
\(\mathcal C=\mathcal A\mathcal A^*\) is scalar on
\(W_{\eta,c}\), or that it preserves this component. An isotypic
label alone does not justify Schur's lemma on a space with
multiplicity. No such scalar or preservation assertion is used
in the construction above.

Finally, direct identification of a nontrivial Hasse operator with
a finite theta translation would be a stronger and different
claim. If \(FT=U_aF\) with \(F\) injective and \(U_a^m=\lambda I\),
unipotence forces \(T^m=\lambda I\), hence \(\lambda=1\) and
\(T=I\) in characteristic zero. A unitary \(U_a\) on the
finite-dimensional image gives the same conclusion. This only
rules out that operator identity when \(T\ne I\); it says nothing
against (14.1), controlled Gram comparisons, or common-table
determinant cancellation. All original physical population,
nominal-order and scalar factors still have to be preserved in
any of those routes.

## 15. Repairing testedness and pricing the actual relative table

There is a constructive way to remove condition (14.7). It uses the
actual comparison maps, keeps the chosen number of columns, and admits
a fixed normalized preconditioner on one eligible Hecke component.
The finite estimate then involves a relative minor content, rather
than an absolute lower bound for either table. This section is a paper
proof. NativePairedDeterminantChoice.lean has the hosted verification
recorded with fee495b; NativePairedAuerbach.lean, which implements the
common inverse and all-coordinate conclusion of section 12.6, passed
warnings-fatal hosted Lean 4.34.1 at
`834563f6f2415304f92891dfb546e6138bb85945`,
[run 46353623011 / job 141632745707](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46353623011/job/141632745707).
The verified blob is `dc77c481bf477b48e95766a55cd7640e07a5d55d`;
both final axiom lists contain only `propext`, `Classical.choice` and
`Quot.sound`. The source specialization below has not been compiled
in a new module.

### 15.1. An actual preconditioner repairs the smaller-cut tests

Keep the source maps and inner products of section 14.2, and put
\[
 G_\vartheta=u_\vartheta^*u_\vartheta,\qquad
 \mathcal C=\mathcal A\mathcal A^*,\qquad
 \mathcal S=\mathcal A^*\mathcal C^{-1}.
\]
Surjectivity of \(\mathcal A\) gives
\(\mathcal A\mathcal S=I\). Let \(Y\) be injective with \(m\)
columns and set \(L_\vartheta=\operatorname{range}(u_\vartheta Y)\).
The number \(m\) may be the specified physical cut rank; no additional
column, source row or physical address is introduced. For the arithmetic
estimate assume this actual cut has the apt-label, lift, row and Selmer
witnesses of denominatorLe_rowBudget, as in section 14.4.

Define the actual table input and comparison map
\[
 K_\vartheta=\mathcal S G_\vartheta Y,\qquad
 \widehat g_\vartheta=\mathrm{gl}_\vartheta K_\vartheta.
\]
The adjoint identity gives
\[
 u_\vartheta^*\widehat g_\vartheta
       =\gamma_\vartheta G_\vartheta Y,\qquad
 P_{\operatorname{range}u_\vartheta}\widehat g_\vartheta
       =\gamma_\vartheta u_\vartheta Y.                       \tag{15.1}
\]
Every column of \(\widehat g_\vartheta\) is an original
\(\mathrm{gl}_\vartheta\mathcal A^*\) vector and therefore has
the source's full-range testedness. Its projection in (15.1) lies
in \(L_\vartheta\). Decomposing each relevant test-kernel vector
into its full-range projection and orthogonal component, exactly
as in section 14.2, proves testedness against \(L_\vartheta^\perp\).
Thus this construction really supplies the missing smaller-cut
testedness; it does not assume that \(\mathcal C\) preserves
\(\operatorname{range}Y\).

With the standard metric on the \(m\) input coordinates and
\(h=\operatorname{smallHookNumber}(j)\), (15.1) also gives
\[
 \det\!\left(hP_{L_\vartheta}
        \widehat g_\vartheta\widehat g_\vartheta^*|_{L_\vartheta}\right)
   =h^m(\overline{\gamma_\vartheta}\gamma_\vartheta)^m
                         \det(Y^*G_\vartheta Y).              \tag{15.2}
\]
Right-multiplying \(\widehat g_\vartheta\) by
\((Y^*G_\vartheta Y)^{-1}\) changes the last factor to
\(\det(Y^*G_\vartheta Y)^{-1}\). This normalization is explicit;
its arithmetic lattice is not declared integral merely because
the complex formula holds.

### 15.2. On one eligible eigensystem the normalized table is fixed

On a subspace of one actual Hecke eigensystem the source Rallis
operator gives
\[
             G_\vartheta Y=\lambda_\vartheta Y,
             \qquad \lambda_\vartheta>0.
\]
Here the scalar statement concerns \(G_\vartheta\), not
\(\mathcal C\). It follows that
\[
 \mathcal S G_\vartheta Y(Y^*G_\vartheta Y)^{-1}
       =\mathcal S Y(Y^*Y)^{-1}=:K_0.                        \tag{15.3}
\]
The normalized preconditioner is independent of the twist.
For arithmetic coordinates it is convenient to use the fixed
unnormalized frames
\[
       \mathsf P=\mathcal A^*Y,\qquad
       \mathsf Q=\mathcal S Y.
\]
Both have rank \(m\). Their projections and mixed pairings will
retain precisely the factor
\(\overline{\gamma_\vartheta}\gamma_\vartheta/\lambda_\vartheta\).
Changing from \(\mathsf Q\) to \(K_0\) is a common domain change;
the relative minor content below is unchanged.

### 15.3. Mixed Fock-dual tests give the exact finite bound

Fix a prime and the source's actual adjusted representatives
\(\delta_c\) from norm_det_compressedGramOp_padic_le. Use the
same representatives at \(\iota\) and
\(\iota^\dagger=\iota\circ\mathrm{conj}\). Write \(\mathsf E\)
for the resulting linear coordinate map on Tables. The literal
Fock-dual identity in that proof is
\[
 \langle f_a,\zeta\rangle=h(\mathsf E\zeta)_a,\qquad
 (\mathsf E\zeta)_a
   =\overline{\mathrm{weightRep}(\delta_{a.1.2})
                                   (\overline{\zeta_{a.1}})_{a.2}}.
                                                               \tag{15.4}
\]
The weights and representations here are the original source ones.
In particular the \(f_a\) are its actual integral Fock-dual tests,
not a replacement Euclidean dual basis.

For a full-column-rank matrix \(B\), let
\(\Pi_\iota(B)\) be the maximum \(\iota\)-norm of its \(m\)-minors.
Apply the paired Auerbach construction to \(\mathsf E\mathsf Q\).
It gives one invertible \(B_\iota\) such that every coordinate
of \(\mathsf E\mathsf Q B_\iota\) is integral at both places and
\[
       |\iota(\det B_\iota)|
                        =\Pi_\iota(\mathsf E\mathsf Q)^{-1}.
\]
Consequently \(\mathrm{gl}_\vartheta\mathsf Q B_\iota\)
is integral at the selected place and its conjugate, whenever
the source comparison-form integrality hypothesis holds.
Its columns have the repaired smaller-cut testedness.

Independently select the maximizing paired row family of
\(\mathsf E\mathsf P\). Its rows are represented by integer
sums of the original \(f_a\); the first comparison-form tests
remain integral at every embedding above the prime, as required
by DenominatorLe. The first tests do not need to have the second
family's testedness. The exact mixed pairing is
\[
 \left\langle\mathrm{gl}_\vartheta f_a,\,
       P_{L_\vartheta}\mathrm{gl}_\vartheta\mathsf Q z\right\rangle
   ={h\,\overline{\gamma_\vartheta}\gamma_\vartheta
            \over\lambda_\vartheta}
                                  (\mathsf E\mathsf Pz)_a.
                                                               \tag{15.5}
\]
Taking its determinant and applying the direct cut denominator
bound therefore proves
\[
 \boxed{\quad
 \left|\iota\!\left(
       {h\,\overline{\gamma_\vartheta}\gamma_\vartheta
            \over\lambda_\vartheta}\right)\right|^m
       {\Pi_\iota(\mathsf E\mathcal A^*Y)
        \over\Pi_\iota(\mathsf E\mathcal S Y)}
       \ \le\ \exp(mD.r\,\beta_\ell).
       \quad}                                                \tag{15.6}
\]
The hook \(h\), adjusted class gauges and source rank \(D.r\)
have not been divided away. In particular
\(|\iota(\overline\gamma\gamma)|\) is not silently replaced
by \(|\iota\gamma|^2\). This assertion is made only at places
where the actual cut's DenominatorLe and integrality hypotheses
hold, including their conductor exclusions.

Before the eigensystem specialization the same proof gives
\[
 |\,\iota(h\overline{\gamma_\vartheta}\gamma_\vartheta)\,|^m
   {\Pi_\iota(\mathsf E\mathcal A^*Y)
    \over\Pi_\iota(\mathsf E\mathcal S G_\vartheta Y)}
       \le \exp(mD.r\,\beta_\ell).                            \tag{15.7}
\]
These are basis-invariant ratios: replacing \(Y\) by \(YD\)
multiplies numerator and denominator by the same
\(|\iota\det D|\). There is no separate absolute Pluecker
allowance. If \(Y\) spans all source rows, then
\(\mathcal A^*Y=\mathcal S Y(Y^{-1}\mathcal C Y)\);
the ratio in (15.6) is exactly \(|\iota\det\mathcal C|\).
At smaller rank it is the actual relative content of two fixed
table subspaces. The same common-table cancellation remains
available wherever those subspaces and their integral structures
permit it.

### 15.4. A rational specialization has a signed relative contribution

The following simplification requires a rational realization with
the ordinary coefficient lattice and ordinary table metric.
It is not an identification of the actual source class gauges
with that lattice. In particular \(\mathsf P,\mathsf Q,H_Y\)
have rational entries in the fixed coordinates, and the displayed
coefficient norm is the actual table norm. Let
\(c_{\mathsf P},c_{\mathsf Q}>0\) be the
rational contents of the maximal minors of the two frames, and put
\[
 r_0={c_{\mathsf P}\over c_{\mathsf Q}},\qquad
 H_Y=Y^*Y,\qquad D_Q=Y^*\mathcal C^{-1}Y=\mathsf Q^*\mathsf Q.
\]
Then the finite ratio is \(|\iota r_0|\). With the actual
all-conjugate projection estimate and comparison-form size bound
\[
 h\|\mathrm{gl}_1\zeta\|_\sigma^2
          \le e^{\beta_\infty}\|\zeta\|_\sigma^2,
\]
the projected pairing of \(\mathrm{gl}_1\mathsf Q\) gives, at
every conjugate, the determinant estimate
\[
 \left|\sigma\!\left(
        {h\,\overline{\gamma_1}\gamma_1\over\lambda_1}
                       \right)\right|^m
       \le e^{m\beta_\infty}{\det D_Q\over\det H_Y}.            \tag{15.8}
\]
Here is the exact conjugate argument. The leaf
AuxPair.normSqAt_starProjection_le in FitTwists.lean applies to
any \(Z'\) contained in the range of the central idempotent and
the relevant Hecke-polynomial kernel, provided its input is tested
against \(Z'^\perp\). It does not require \(Z'\) to be the full
good-lift range. For \(Z'=L_1\), its range/kernel hypothesis is
the restriction of range_goodLift_le; (15.1) supplies testedness.
Choose one split place off the source levels as in the source
proof, and put
\(\sigma^\dagger=\mathrm{conj}\circ\sigma\circ\mathrm{conj}\).
For rational \(a\), set \(F_a=\mathrm{gl}_1\mathsf Q a\).
The source norm_map_inner_le and the projection inequality give
\[
 \begin{split}
 |\sigma\langle F_a,P_{L_1}F_a\rangle|
 &\le
 \sqrt{\|P_{L_1}F_a\|_\sigma^2
                     \|F_a\|_{\sigma^\dagger}^2}\\
 &\le {e^{\beta_\infty}\over h}\,a^{\mathsf T}D_Qa .
 \end{split}
\]
The final step uses the original comparison-form bound at both
\(\sigma\) and \(\sigma^\dagger\), and rationality of
\(\mathsf Q a\). On the other hand the actual complex pairing is
\(\langle F_a,P_{L_1}F_a\rangle
=\rho_1 a^{\mathsf T}H_Ya\), where
\(\rho_1=\overline{\gamma_1}\gamma_1/\lambda_1\).
Its rational quadratic-form factor is fixed by \(\sigma\).
Thus
\[
      |\sigma(h\rho_1)|\,H_Y
                       \preceq e^{\beta_\infty}D_Q,
\]
first on rational vectors and then by continuity on all real
vectors. Taking determinants proves (15.8). No commutation of
\(\sigma\) with complex conjugation is assumed, and no
identity-embedding bound is substituted for the two actual
conjugate bounds.

Set \(\rho_\vartheta=
\overline{\gamma_\vartheta}\gamma_\vartheta/\lambda_\vartheta\).
For the family
\((\rho_{\vartheta_\iota}/\rho_1)^m\), the fixed multiplier
\(r_0(h\rho_1)^m\) combines (15.6) and (15.8). Its extra
contribution beyond \(m\beta_\infty+
mD.r\sum_\ell\beta_\ell\) is exactly
\[
              \log\kappa_Y,\qquad
 \kappa_Y=r_0\,{\det(Y^*\mathcal C^{-1}Y)\over\det(Y^*Y)}.
                                                               \tag{15.9}
\]
This is a signed relative contribution, not an unavoidable
nonnegative loss. For example,
\(\mathcal A=\operatorname{diag}(2,3,5)\) and
\(Y=(1,1,1)^{\mathsf T}\) give
\[
 \mathsf P=(2,3,5)^{\mathsf T},\quad
 \mathsf Q=(1/2,1/3,1/5)^{\mathsf T},\quad
 c_{\mathsf P}=1,\quad c_{\mathsf Q}=1/30,\quad
 \kappa_Y=361/90>1.
\]
In contrast \(\mathcal A=\operatorname{diag}(2,1)\) and
\(Y=(2,1)^{\mathsf T}\) give
\[
 \mathsf P=(4,1)^{\mathsf T},\quad
 \mathsf Q=(1,1)^{\mathsf T},\quad
 c_{\mathsf P}=c_{\mathsf Q}=1,\quad
 D_Q=2,\quad H_Y=5,\quad \kappa_Y=2/5<1.
\]
These examples establish the sign possibilities of the exact
coefficient-lattice expression. They are not counterexamples
to the actual source hypotheses. For the source itself,
(15.6), with its actual gauges, is the default statement;
the corresponding arithmetic degree must be computed in
those lattices. No identity in this calculation identifies it
with the original physical projector discriminant \(\Delta\).

### 15.5. Actual output integrality can improve the coefficient inference

Poles in \(\mathsf Q\) are not by themselves an obstruction.
The source's forward integrality theorem proves the inclusion
\[
 \{z:\mathsf Qz\text{ is in the source coefficient lattice}\}
 \ \subseteq\
 \{z:\mathrm{gl}_\vartheta\mathsf Qz
                         \in\mathrm{integralForms}_\iota\}.
                                                               \tag{15.10}
\]
It need not be equality. For example an integral diagonal
output map can cancel poles of its input frame.

Write the actual finite class-value and gauge conditions on the
right of (15.10) as the output coordinate matrix
\(\mathcal O_{\vartheta,\ell}\). Its gauges and any required
clearing scalars are retained in that matrix. Use the complete
finite class table, with representatives adjusted above the
rational prime so that the same coordinate tests characterize
the original integralForms conditions at both places. This is a
qualification on the chosen output table, not permission to use
an arbitrary partial evaluation. The table separates forms, and
\[
       u_\vartheta^*\mathrm{gl}_\vartheta\mathsf Q
                             =\gamma_\vartheta Y
\]
proves \(\mathrm{gl}_\vartheta\mathsf Q\) injective. Consequently
\(\mathcal O_{\vartheta,\ell}\) has full column rank \(m\), as
required for paired Auerbach. All its resulting second-form
combinations retain the repaired testedness. Their integrality
is needed only at the selected place; the unchanged Fock-dual
first family still satisfies the separate all-place requirement.
Paired Auerbach
applied to this actual output table supplies integral second
forms directly. The numerator of (15.6) is unchanged; its
denominator becomes
\(\Pi_\iota(\mathcal O_{\vartheta,\ell})\).
Inclusion (15.10) implies this output content is at most the
coefficient content: evaluate the output table on the normalized
coefficient basis and use integral Cauchy--Binet. This refinement
can therefore strengthen the finite bound without changing rank.
It does not assert that the output lattice or its degree is
independent of the twist.

The decomposition behind this possible improvement is
\[
 \mathrm{gl}_\vartheta\mathcal S Y
      ={\gamma_\vartheta\over\lambda_\vartheta}u_\vartheta Y
            +e_\vartheta,\qquad
                 e_\vartheta\perp\operatorname{range}u_\vartheta.
                                                               \tag{15.11}
\]
The source proves the orthogonality and testedness used here.
Its comparisonForm_mem_integralForms theorem proves the forward
inclusion (15.10), not an equality describing cancellation between
the two terms in (15.11). Thus a sharper actual output-lattice
calculation remains a legitimate constructive route; no
coefficient-pole impossibility is claimed.

### 15.6. Completing the local theta frame leaves the global period map

There are two precise frame identities. Appending unitary input
translations \(\mathcal A U_a\) gives
\[
       \sum_a(\mathcal A U_a)(\mathcal A U_a)^*
                        =|Q|\,\mathcal C.                    \tag{15.12}
\]
It multiplies the existing operator by the charged group scalar.
For an actual complete local theta coefficient frame
\(E_\ell^*E_\ell=\lambda_\ell I\), followed by a global period
map \(P_{\rm per}\), the corresponding identity is
\[
 (P_{\rm per}E_\ell^*)(P_{\rm per}E_\ell^*)^*
                  =\lambda_\ell P_{\rm per}P_{\rm per}^*.
                                                               \tag{15.13}
\]
All hook, group and class factors belong to the actual
\(\lambda_\ell\); none is declared a unit at a bad prime.

In inner_adjoint_comparisonForm the relevant period map is given
by the integrals of
\(\overline{F(g)f_i^\natural(g)}\,\mathrm{tableTheta}(\zeta_i)(g)\),
with the source congruence cardinality, \(G^{\mathrm{loss}}\),
lineScale and glued Weil scalars. That identity, the surjectivity
argument and the comparison-form upper bound do not state that
\(P_{\rm per}P_{\rm per}^*\) is scalar on the selected row span.
Local theta tightness alone therefore gives (15.13), not an
additional global period isometry.

Equations (15.1)--(15.7) are concrete constructions on actual
source maps at the chosen rank. They remove the earlier
restricted-testedness condition and isolate a potentially
cancellable signed relative table contribution. They do not
identify the chosen source eigencomponent with the complete
native nominal coefficient family, identify
\((\rho_\vartheta/\rho_1)^m\) with its native fitted determinant,
or prove the required final budget. Any physical application
retains the original \(d,n,k=d-n\), the full old population,
and its pivot, unserved-prime, rank-zero and scalar factors.

## 16. Saturating the actual output lattice on both sides

The following finite-dimensional arguments strengthen the output-lattice
route of §15.5. They are paper proofs, separate from the hosted checks of
the finite paired-selection lemmas. All adjoints below use the actual
source metrics. A transpose replaces an adjoint only in the explicitly
rational, ordinary-metric examples.

### 16.1. The two-output-family determinant has no coefficient inverse

Keep an eligible cut \(Y\) of rank \(m\) on which
\(G_\vartheta Y=\lambda_\vartheta Y\), and put
\[
 F_\vartheta=\mathrm{gl}_\vartheta\mathsf Q,
 \qquad \mathsf Q=\mathcal A^*\mathcal C^{-1}Y,
 \qquad H_Y=Y^*Y,
 \qquad \rho_\vartheta=
       \overline{\gamma_\vartheta}\gamma_\vartheta/
                                      \lambda_\vartheta.
\]
The repair in §15.1 gives smaller-cut testedness for every vector in
\(\operatorname{range}F_\vartheta\), and gives exactly
\[
 F_\vartheta^*P_{L_\vartheta}F_\vartheta
                  =\rho_\vartheta H_Y.                       \tag{16.1}
\]
Indeed \(P_{L_\vartheta}F_\vartheta
=(\gamma_\vartheta/\lambda_\vartheta)u_\vartheta Y\) and
\(Y^*G_\vartheta Y=\lambda_\vartheta H_Y\).

Suppose an invertible matrix \(B\) makes every column of
\(F_\vartheta B\) integral at **every** place above the chosen prime.
Use this same family as both arguments of the actual DenominatorLe
pairing. Its first-family integrality and second-family testedness now
hold, and its determinant is
\[
 \det\bigl((F_\vartheta B)^*P_{L_\vartheta}
                         (F_\vartheta B)\bigr)
   =\rho_\vartheta^m\det H_Y\,
                          \overline{\det B}\det B.           \tag{16.2}
\]
There is no factor involving \(\mathcal C^{-1}\) in this identity.
No new hook factor is inserted into this integral pairing. The source
hook and class factors remain in the construction and any norm bound
used for the actual forms.

If one common adjusted output table \(\mathcal O_\vartheta\) defines
integrality and \(B\) saturates it as in §16.2, let
\(\Pi_v(\mathcal O_\vartheta)\) be the largest absolute value of its
full-size minors at \(v\). At a place \(v\) and its conjugate \(\bar v\),
the absolute value of (16.2) is
\[
 { |\rho_\vartheta|_v^m |\det H_Y|_v \over
       \Pi_v(\mathcal O_\vartheta)
       \Pi_{\bar v}(\mathcal O_\vartheta)}.
                                                               \tag{16.3}
\]
The two denominator factors agree in a rational realization; generally
they must both be retained. The eligible-cut denominator theorem bounds
(16.3) by \(\exp(mD.r\,\beta_\ell)\).
Here the source quantities in the numerator are read through the chosen
full field identification inducing \(v\). Formula (16.3) does not need
an independent assertion that \(\rho_\vartheta\) lies in \(K\).

This is a pairing determinant. Passing to an endomorphism determinant
by dividing by the Gram determinant of the saturated output basis
retains that Gram determinant. Thus (16.2) replaces the coefficient
inverse by the actual output-lattice covolume; it does not declare that
covolume, or its archimedean degree, to be one.

### 16.2. A Chinese remainder construction supplies all-place integrality

Let \(K\subset\mathbb C\) be a conjugation-stable number field. Assume
that all entries of the output frame and one finite adjusted coordinate
table \(\mathcal O\in M_{N,m}(K)\) lie in \(K\), that
\(\operatorname{rank}\mathcal O=m\), and that, for every \(v\mid\ell\),
output integrality is exactly
\(\mathcal O z\in\mathcal O_v^N\). This common-table assumption includes
the actual class representatives and Weyl gauge adjustments; bare
unadjusted values cannot be substituted for it.

Put \(R=\{a\in K:v(a)\ge0\text{ for all }v\mid\ell\}\).
For each of these finitely many places choose an \(m\)-row minor
matrix \(C_v\) with largest determinant absolute value. Cramer's rule
on a replacement row proves
\(\mathcal O C_v^{-1}\in M_{N,m}(\mathcal O_v)\).
Choose \(e_v\in R\) by the Chinese remainder theorem, with
\(e_v\equiv1\pmod v\) and \(e_v\equiv0\pmod w\) for \(w\ne v\).
Define the same \(m\)-row matrix at every place by
\[
                    C=\sum_{v\mid\ell}e_v C_v.
\]
Every \(C_wC_v^{-1}\) is integral at \(v\), because its rows are rows
of \(\mathcal O C_v^{-1}\). Consequently
\(CC_v^{-1}\equiv I\pmod v\). It is invertible over
\(\mathcal O_v\), so, with \(B=C^{-1}\),
\[
 \mathcal O B\in M_{N,m}(R),\qquad
 v(\det B)=-\min_I v(\det\mathcal O_I),\qquad
 |\det B|_v=\Pi_v(\mathcal O)^{-1}.                           \tag{16.4}
\]
In fact
\(\{z:\mathcal O z\in R^N\}=BR^m\): one inclusion follows from
\(\mathcal O B\) integral, and the other from each row of \(C\)
being an \(R\)-linear combination of the original rows of
\(\mathcal O\). No original coordinate test is discarded. The output
rank and the number of selected basis columns remain \(m\).

Every embedding of \(K\) into the chosen algebraically closed
\(\ell\)-adic field induces one of these places. Therefore the
normalized output forms are integral for every PadicPlace above
\(\ell\), which is the first-family requirement in DenominatorLe.
The inverse \(B\) need not itself have integral entries; it is the
actual output \(F B\) that is integral. The CRT introduces no extra
determinant valuation beyond the actual minor contents in (16.4).

If the adjusted gauge tables differ with \(v\), the single displayed
row sum is not asserted to work. Instead take a local normalizer
\(B_v\in\mathrm{GL}_m(K)\) for each actual table and approximate
these finitely many matrices simultaneously closely enough that
\(B_v^{-1}B\in\mathrm{GL}_m(\mathcal O_v)\). Ordinary CRT after a
common denominator and sufficiently high powers of the primes gives
such a \(B\). Its local lattice and determinant valuation are exactly
those of \(B_v\). This version retains each actual gauge and its
clearings. Neither version bounds the archimedean size of the resulting
saturated lattice or identifies the lattices at different twists.

### 16.3. The normalized preconditioner cancels the indefinite periods

There is a useful finite-output expression for the normalized map in
(15.3). Suppose an algebraic basis matrix \(B_0\) of
\(L_0=\operatorname{range}u_1\) in the definite output space has been
supplied. Set
\[
 H_0=B_0^*B_0,\qquad
 D_0=B_0^*\mathrm{gl}_1\mathrm{gl}_1^*B_0.
\]
Let \(J\) give the coordinates of the chosen output cut in that basis.
Write \(u_1=B_0M\) and \(Y=M^{-1}J\), using any orthonormal coordinates
on the source. The surjectivity of \(\mathcal A\) makes \(D_0\)
invertible. Since the actual constructor has \(\gamma_1=1\),
\(\mathcal A=M^*B_0^*\mathrm{gl}_1\) and
\(\mathcal C=M^*D_0M\). Direct substitution gives
\[
 \begin{aligned}
 K_0
  &=\mathcal A^*\mathcal C^{-1}G_1Y
                                      (Y^*G_1Y)^{-1}\\
  &=\mathrm{gl}_1^*B_0D_0^{-1}H_0J
                                      (J^*H_0J)^{-1}.
 \end{aligned}                                                \tag{16.5}
\]
The possibly transcendental change-of-basis matrix \(M\) cancels.
On the eligible component this is the twist-independent \(K_0\) of
(15.3). If \(B_0,J,\mathrm{gl}_1\) and the actual finite metrics are
defined over one conjugation-stable number field, so is \(K_0\), and
so are the finite output tables of \(\mathrm{gl}_\vartheta K_0\)
whenever those of \(\mathrm{gl}_\vartheta\) are algebraic. Formula
(16.5) requires an algebraic basis of the actual lift range and actual
cut; it does not infer these from finite dimensionality alone.

### 16.4. Exact examples distinguish the two normalizations

In the rational ordinary-metric model take
\(u_1=I\), \(\gamma_1=1\), \(\mathrm{gl}_1=\mathcal A\) invertible.
Then \(\mathsf Q=\mathcal A^{-1}Y\), while its actual output is
\(F_1=Y\). For
\[
 \mathcal A=\begin{pmatrix}1&7\\0&1\end{pmatrix},\qquad Y=e_2,
\]
the coefficient vector is \((-7,1)^{\mathsf T}\). Both the coefficient
expression (15.9) and its mixed-output variant using only a denominator
improvement equal 50. Yet \(F_1=e_2\) is already a primitive integral
output, and its projected self-pairing is exactly 1. Thus that positive
coefficient expression is not an intrinsic price of the actual output
construction.

For \(\mathcal A=\operatorname{diag}(2,3,5)\) and
\(Y=(1,1,1)^{\mathsf T}\), the coefficient expression is \(361/90\),
the mixed-output expression is \(361/2700\), and the actual primitive
output is \(Y\), with projected Gram 3. These are exact rational
calculations.

Actual projection denominators remain visible: with
\(u=(1,7)^{\mathsf T}\) and integral output \(F=(1,0)^{\mathsf T}\),
the projected pairing is \(1/50\) and \(u^{\mathsf T}u=50\).
More generally, for an integral full-rank physical frame \(J_0\) of
rank \(m\) in the ordinary metric and an integral \(m\)-column output
frame \(F_0\),
\[
 \det(F_0^{\mathsf T}P_{\operatorname{range}J_0}F_0)
       ={\det(J_0^{\mathsf T}F_0)^2\over
                                      \det(J_0^{\mathsf T}J_0)}.
                                                               \tag{16.6}
\]
The actual physical discriminant clears this determinant once. Applying
that statement to the source requires identification with this actual
physical frame and its metric. The original archimedean norm allowance
also requires the corresponding output frame or a proved comparison;
it is not supplied by (16.6) alone.

### 16.5. Source algebraicity is available on the actual chain images

There are positive source ingredients for the field hypothesis, without
declaring all period integrals algebraic. The leaf
Lib/CM/Genus/QuadraticZeta.lean::isAlgebraic_of_padic proves that a complex
number uniformly bounded under every 2-adic field identification is
algebraic over \(\mathbb Q\). Its field-extension argument works at any
fixed prime. The other-prime version used in this paragraph is a paper
argument, not an additional hosted Lean result.

For the comparison map itself, use a full algebraic Fock-dual table basis
with the source class adjustments at one prime off the conductor.
comparisonForm_mem_integralForms makes every output basis vector
integral at every PadicPlace above that prime. Read it at the common
representatives supplied by exists_reps_integralAbove, and use
weylGauge_le_one_iff. Each fixed finite coordinate is uniformly bounded
at all these identifications, hence algebraic. The table basis change
is algebraic and invertible, so the finite class-value matrix of
\(\mathrm{gl}_\vartheta\) is algebraic. This is an inference from the
actual all-place integrality theorem, not from the terminology
"algebraic modular form."

The actual complete-chain short images have another direct witness.
For a finite family \(y\) supplied by short_forms, IndexLe provides, at
each good prime and every place, an integral matrix \(U\) with
\(|\det U|\ge\exp(-e_\ell)\), such that every column of
\(\Theta_\vartheta(Uy)\) is integral. On any fixed adjusted output
coordinate, Cramer's rule bounds all coordinates of
\(\Theta_\vartheta y\) by \(\exp(e_\ell)\): the adjugate entries of
\(U\) have norm at most one. This bound is uniform over the field
identifications. The preceding algebraicity argument therefore applies
to the actual complete-chain short images. A finite selection of their
coordinates, conjugates and gauge matrices lies in a number field.
No assertion is made that the raw indefinite forms \(y\) have algebraic
values.

The remaining source identification is specific. short_forms supplies
\(y\) in \(D.rows=\mathrm{goodForms}(\mathrm{spaceY}\,0)\), whereas
(16.5) uses the single-lift range from
\(\mathrm{goodForms}(\mathrm{spaceW}\,j)\). The inspected
GoodFormTransfer declarations compare dimensions, traces, determinants
and eigensystems. They do not furnish an algebraic map carrying this
selected short cut into the required single-lift range. Thus the actual
chain images have the number-field witness needed for all-place
saturation, while applying (16.5) still requires that precise range/cut
identification or an independent descent of the single-lift kernel.
The intrinsic output covolume and the original physical paid norm must
then be compared on that same identification, with the complete old
population and original retained-rank/index witness.

### 16.6. An invariant cut can use several eligible components

The scalar-eigenvalue assumption in §16.1 is unnecessary for the common
normalized preconditioner. Let \(Y\) be injective of rank \(m\), put
\(H=Y^*Y\), and suppose its range is invariant under every relevant
\(G_\vartheta\). Write
\[
 G_\vartheta Y=Y\Lambda_\vartheta,\qquad
 M_\vartheta=Y^*G_\vartheta Y=H\Lambda_\vartheta.
\]
The positive definiteness of \(G_\vartheta\) makes
\(\Lambda_\vartheta\) and \(M_\vartheta\) invertible. With
\(\mathcal S=\mathcal A^*\mathcal C^{-1}\), ordinary matrix
multiplication, without a commutation assumption, gives
\[
 \mathcal S G_\vartheta Y M_\vartheta^{-1}
   =\mathcal S Y\Lambda_\vartheta
                         (H\Lambda_\vartheta)^{-1}
   =\mathcal S YH^{-1}=:K_0.                                \tag{16.7}
\]
Thus the repaired output \(\widehat F_\vartheta
=\mathrm{gl}_\vartheta K_0\) uses one fixed coefficient map.
The same adjoint identity and smaller-cut testedness proof give
\[
 P_{L_\vartheta}\widehat F_\vartheta
       =\gamma_\vartheta u_\vartheta Y M_\vartheta^{-1},
 \qquad
 \widehat F_\vartheta^*P_{L_\vartheta}\widehat F_\vartheta
       =\overline{\gamma_\vartheta}\gamma_\vartheta
                                           M_\vartheta^{-1}.
                                                               \tag{16.8}
\]
For any all-place integral output normalizer \(B\) from §16.2 the
resulting pairing determinant is exactly
\[
 { (\overline{\gamma_\vartheta}\gamma_\vartheta)^m\over
                                   \det M_\vartheta}
                    \overline{\det B}\det B.                 \tag{16.9}
\]
Consequently the actual eligible-cut DenominatorLe bound applies to
\[
 { |\overline{\gamma_\vartheta}\gamma_\vartheta|_v^m\over
   |\det M_\vartheta|_v\,
   \Pi_v(\mathcal O_\vartheta)
   \Pi_{\bar v}(\mathcal O_\vartheta)}
       \le \exp(mD.r\,\beta_\ell),                           \tag{16.10}
\]
with the same full-field interpretation of the numerator as in (16.3).
The period cancellation (16.5) is unchanged: it computes (16.7) using
the actual algebraic baseline output range and cut.

The source supplies eligible pieces across all occurring eigensystems.
In FitTwistsExist.lean, exists_isFitFamily chooses the row witnesses
for every member of finite_eigenPart, and its single twist construction
supplies the corresponding SelmerLengthLe witnesses simultaneously.
denominatorLe_rowBudget asks for a span of individually eligible
vectors; it does not require one common eigensystem or tuple label for
the whole span. Hence a direct sum of selected subspaces of the actual
eligible Hecke/label pieces receives the bound at its own dimension
\(m\). The Rallis Hecke operators preserve these pieces, so such a cut
satisfies the invariance used in (16.7).

One therefore need not find an individual component of dimension
\(m\): enough eligible vectors may be selected from several components,
up to the dimension actually available. This does not identify the
selected span with the original physical rows. The required physical
rank, complete population, original determinant reading, source index
and paid norm still have to hold for that same chosen span. In
particular (16.10) retains the actual cut determinant
\(\det M_\vartheta\), rather than assigning it a native fitted value.

## 17. The actual single-lift range descends through its CM evaluations

The independent range-descent alternative in §16.5 can be supplied
for the actual source single lift. The construction below uses its
signed theta kernel, the existing CM-jet integrality, and weak
approximation. It proves that the lift range has a basis over a
number field in the actual definite class-value coordinates.
Together with (16.5), this supplies the field hypothesis for
algebraically selected eligible cuts. It is a paper construction;
this composition of source declarations has not been compiled.

### 17.1. The signed kernel has fixed positive and negative degrees

Fix an actual \(j\in D.\mathrm{LiftIndex}\), and first take the
untwisted auxiliary pair \(O=D.\mathrm{auxPair}(1,j)\).
Its source is the literal signedSpace \(W_j\), with identity
adelic frame, and its target is \(I_n\). Reindex the source
coordinates by their signs:
\[
 W_j=I_{r_+}\mathbin{\oplus}(-I_{r_-}),\qquad
 N_+=nr_+,\quad N_-=nr_-,\quad N=N_++N_-.
\]
These are source signature and kernel-variable counts, not an
identification with the physical retained rank \(m\).

In New/Rows/StackedDeterminants.lean, AuxPair.harmonicPoly is
AuxPair.tensorPoly composed with the integer mixedCartan matrix.
The definition of tensorPoly is a sum of products of letterPoly
in the positive and negative Fock variables. Every such product
has the same two degrees
\[
 d_+=\operatorname{boxes}(O.\mathrm{colsPlus},n),\qquad
 d_-=\operatorname{boxes}(O.\mathrm{colsMinus},n).              \tag{17.1}
\]
Indeed a tableau polynomial is a product of minors of size \(h\),
so its degree is \(\sum_{\tau,h<n}h\,\mathrm{cols}_{\pm}(\tau,h)\).
Linear combinations in the Weyl basis and mixedCartan preserve
that degree; fockLetters substitutes linear forms within the
specified sign block. Thus (17.1) holds for every input coefficient
vector, not just a highest vector.

Put
\[
 \kappa_0=P.\mathrm{vacuumScale}(D.s),\qquad
 s_0=P.d\,P.\mathrm{jetScale}(D.s).
\]
Let \(c_-\) be the actual phase in
exists_theta_negSource for \((I_{r_-},I_n)\):
\[
 \theta_-\!\left(c_-\,\mathrm{negSource.map}(f)\right)
                      =\overline{\theta_+(f)},\qquad |c_-|=1.
\]
The relevant nonzero raw-kernel clearing is
\[
 C_O=c_-\,\kappa_0^{N_+}\overline{\kappa_0}^{\,N_-}
                     s_0^{d_+}\overline{s_0}^{\,d_-}.          \tag{17.2}
\]
For an empty negative block use its empty product and phase one.
No assertion that \(c_-\), \(\kappa_0\), or \(s_0\) is a
nonarchimedean unit is needed. They remain in (17.2).

The phase identity is in
Lib/Weil/DualPair/PairSumNegation.lean; its concrete kernel
version is exists_modKernel_neg_left in TwoLineTerms.lean.
That identity holds for every datum and polynomial, and its
phase does not depend on the finite points or input vector.
Std.map_vacElem and Std.map_integrated in
Lib/Weil/MixedModel/NameWeilAction.lean identify the vacuum and
Fock transport. The negative finite coordinate change is
multiplication by normNegOne or its inverse, an integral unit.
It preserves integrality above the chosen prime. There is no
additional degree-dependent phase.

### 17.2. The signed standard-data calculation keeps the exact scalar

Write \(\Theta_P(f)\) for the theta functional of the integrated
Fock polynomial \(P\) and finite datum \(f\) on the mixed-sign
Hom space. At a prime \(p\), standardData is generated over
the chosen valuation ring by
\(\kappa_0^N\,\mathrm{finHeisOp}(x)\mathrm{vac}\), with \(x\)
integral above \(p\). For a polynomial of the two degrees
(17.1), integral coefficients give
\[
 f\in\operatorname{standardData}(V_{\rm mix},1)
 \quad\Longrightarrow\quad
 \left|\iota\!\left(
       {C_O\over\kappa_0^N}\,\Theta_P(f)\right)\right|\le1.
                                                               \tag{17.3}
\]
Here the polynomial's coefficients are required integral at the
place used in the bound. For the finite algebraic input family
below this will hold at every place above one good prime.

To prove (17.3), it suffices to check each standard-data generator
and each product of positive and negative polynomial monomials.
The actual boxProd_rho, boxProd_vacElem and theta_boxProd_source
identities split that generator into its two sign blocks.
On the positive block apply norm_jet_jetSeries_le_one with
\(\delta=1\), so its scale is exactly \(s_0\).
On the negative block first use the displayed \(c_-\) identity,
then apply the same positive-standard-space theorem at
\(\iota\circ\mathrm{conj}\).

The scaling in this step is literal:
Space.jet_jetSeries_eq_theta in
Lib/Weil/Construction/DataProduct.lean identifies the jet along
\(P\) at scale \(s\) with the theta functional along
\(P(sX)\). A homogeneous polynomial of degree \(d\) therefore
contributes \(s^d\). Its factorial conventions are already in
that identity. The negative block contributes
\(c_-\,\overline{\kappa_0}^{\,N_-}
\overline{s_0}^{\,d_-}\), rather than a second positive copy.
Since the original signed standard-data generator contains
\(\kappa_0^{N_++N_-}\), the functional in (17.3) has the
factor \(C_O/\kappa_0^N\). This accounts for the distinction
between \(\kappa_0^{N_-}\) and
\(\overline{\kappa_0}^{\,N_-}\).
Linearity and the ultrametric inequality extend the generator
bound to the entire standard-data module.

For each fixed finite point and finite algebraic input family,
choose a rational prime outside the finitely many denominators
of the datum, the point matrices and their inverses, and the
input polynomial coefficients. Such a prime may depend on the
finite point. The actual auxDatum has finite residue data whose
values are zero or products of finite-order characters.
isAdmissibleComb_name in New/Curve/IntegralVacuum.lean puts
\(\kappa_0^N\) times this datum in signed standardData at every
embedding above that prime: its explicit integer denominator
is a unit there.

The finite action preserves this assertion. The lemma
omega_mem_standardData in New/Curve/ConjugatesOfJets.lean is
already stated for arbitrary signs. The Hom action of the
chosen finite pair is integral above the good prime, and its
character scalar is a unit by
AutChar.HasWeight.norm_padic_det in
New/Seesaw/IntegralAway.lean. This is the same factorization
used by pairWeil_mem_standardData, with the signed Hom space
and the generic omega lemma. Thus (17.3), applied to
\(\kappa_0^N\) times the moved datum, bounds \(C_O\) times
the actual raw kernel at every embedding above that prime.
The scalar (17.2) is independent of the input family and
the finite point, even though the convenient good prime is not.

### 17.3. The actual finite evaluation rows are algebraic after this clearing

The definite space \(O.\mathrm{FormV}\) itself has an algebraic
finite coordinate model. At its finitely many level classes,
the consistency conditions are the stabilizer relations on
Weyl-coordinate values. Stabilizer matrices are algebraic and
the finite level-character values are roots of unity, as in
LevelForm.isOfFinOrder_level_char. Consequently these are
linear equations over \(\overline{\mathbb Q}\), and an
algebraic basis of their solution space spans the original
complex form space. The class-value inner product uses the
integer Weyl Gram matrix and the original rational
class/stabilizer weights. It is algebraic in that basis.
This argument concerns the coordinate model; it does not
assign algebraic values to arbitrary complex linear combinations
of its basis forms.

Let \(D_{\rm cls}>0\) be the least common multiple of the actual
class-stabilizer orders at this definite level, or any specified
source multiple of all of them. It clears precisely the
denominators of the source class sum. Keep it distinct from
the number of classes. Let
\(M_{\mathscr G}=|D.G|\); multiplying the actual finite
central good projector by \(M_{\mathscr G}\) makes its
coefficients algebraic integers by its finite-character
idempotent formula. Neither number is silently identified with
a different chosen-group or class scalar.

AuxPair.conjKernel conjugates the raw theta kernel at the
conjugate input polynomial, and AuxPair.θ is its class sum.
Therefore (17.2) contributes \(\overline{C_O}\) to the
descent, and the uniform clearing for the good projected
descent may be taken as
\[
                  a_O=M_{\mathscr G}D_{\rm cls}\,
                                             \overline{C_O}\ne0.
                                                               \tag{17.4}
\]
The equivariance theta_mul_eq_theta_formAction transfers the
finite good projector to the definite input table. For an
algebraic basis \((\Xi_b)\), and for each finite \(g_f\),
the preceding good-prime argument thus gives
\[
 \left|\iota\!\left(
      a_O\,(\Pi_{\rm good}\theta\Xi_b)(1,g_f)
                         \right)\right|\le1
       \quad\hbox{for every identification above that prime}.
                                                               \tag{17.5}
\]
Any denominators in the chosen algebraic basis or the finitely
many representative matrices are excluded in the same choice
of good prime. All stabilizer, group, phase, vacuum and jet
factors are retained in (17.4). Using the class-sum definition
of AuxPair.θ introduces no new Weyl-dimension factor; if one
instead rewrites it as an integral lift, the
card(WeylIndex) times stdLevelIndex in
theta_eq_smul_star_lift_swap is part of that exact rewrite.

The proof of isAlgebraic_of_padic in
Lib/CM/Genus/QuadraticZeta.lean works at this chosen prime,
by the same field-extension argument used there at 2.
It follows that each entry of each row in (17.5) is algebraic.
This other-prime application and the signed calculation
above are paper consequences of the cited declarations,
not new compiled source theorems. The conclusion uses
all-embedding bounds, not numerical values of periods.

### 17.4. Weak approximation turns these rows into the exact kernel

The relevant source separation theorem is
Space.weak_approximation in
Lib/Adelic/Landherr/WeakApprox.lean:
\[
 (\gamma,h)\longmapsto\gamma(1,h),\qquad
 \gamma\in W_j.\Gamma,\quad
 h\in\operatorname{trivialOn}(\varnothing),
\]
has dense image when its finite-place set is empty.
If a continuous left-automorphic scalar form vanishes at every
\((1,g_f)\), it vanishes on this dense image by automorphy,
and hence everywhere. This applies to the principal forms
produced by exists_theta_to_principalForms.

Let \(u_1\) be the actual goodLift. Its adjoint is the theta
map followed by the orthogonal good projection. Thus
\[
 \ker u_1^*
   =\bigcap_{g_f}
      \ker\!\left[\Xi\longmapsto
             a_O(\Pi_{\rm good}\theta\Xi)(1,g_f)\right].
                                                               \tag{17.6}
\]
Nonvanishing of \(a_O\) is all that is needed for this kernel
identity. No size estimate for that scalar is used to alter
a lattice or a metric.

In the algebraic basis of §17.3, every equation in (17.6)
has algebraic coefficients. Finite dimensionality selects a
finite subset with the same common kernel: take a basis of
the span of the evaluation rows. A number field contains
these finitely many coefficients and those of the actual
ambient Gram matrix. Adjoin their complex conjugates to
make the field conjugation-stable. Gaussian elimination
then gives a basis of \(\ker u_1^*\) over that field.
Orthogonal complementation in the same algebraic positive
metric gives
\[
             L_0=\operatorname{range}u_1
                          =(\ker u_1^*)^\perp                \tag{17.7}
\]
over the same field, enlarged finitely if needed. This
constructs the algebraic \(B_0\) required in (16.5).
The indefinite source inner product, and the individual
period entries of \(u_1\), were not asserted algebraic.

### 17.5. Which cuts and outputs this now supplies

In the definite class-value model, finite-group operators
and the canonical finite-coset Hecke operators have algebraic
matrices. Their occurring eigenvalues are algebraic. Thus
cuts of \(L_0\) specified by those actual definite Hecke
eigenvalue and label equations descend, again by a finite
subsystem. This statement concerns the canonical arithmetic
operators, not arbitrary complex linear combinations in
the full complex Hecke algebra.

Identifying such a cut with a particular input eigensystem
piece requires the actual Lifts identification. That reverse
identification is not supplied merely by the range-descent
argument. For an algebraically selected cut with the actual
individual apt-label, lift, row and Selmer witnesses, the
direct denominator theorem applies as before. When those
pieces have the invariance of §16.6, their selected eligible
direct sum also has the fixed normalized preconditioner.
Its coordinate matrix \(J\) is algebraic.

For a cut with these qualifications, \(B_0,J\), the finite metric and the
comparison-form matrices are all algebraic. Formula (16.5)
therefore gives an algebraic normalized \(K_0\), with the
indefinite change-of-basis matrix canceled exactly.
For each fixed twist, the actual finite output table of
\(\mathrm{gl}_\vartheta K_0\) and its conjugates lie in a
finite number field. The field can be enlarged to include
the actual gauge adjustments at the prime. A single field
for an infinite twist family is unnecessary.
Consequently the construction of §16.2 supplies the
all-place integral first family as well as the integral,
tested second family for these actual cuts, with the same
number of columns. The resulting determinant is still
(16.9), including its actual output minor contents.

This proves the independent single-lift range descent
mentioned in §16.5. It does not identify a particular
selected short family on \(Y_0\), or the prescribed native
physical family, with one of these algebraically selected
cuts. Nor does field descent bound the saturated output
lattice's archimedean degree, identify its fitted twist
determinant, or supply the native divisibility that precedes
normalization. Those comparisons must hold on the same
original rows with their paid norm and retained index.
No ambient isometry is required by this argument, and none
is asserted. The original physical \(d,n,k=d-n\), complete
nominal population and scalar ledger remain unchanged.

## 18. The source rank quota, the original population and an anchored improvement

This section is a paper calculation from the literal source and native
declarations. It is not a newly compiled theorem. It separates three
issues which do not have the same answer: the size of the source row
space, the missing-anchor fraction of the bare-star construction in
§12.5, and the determinant price when the existing anchors are genuinely
retained. In particular, a large source dimension does not by itself
rule out choosing a large original native translation count.

### 18.1. An actual lower bound for the source row dimension

Use source notation in this subsection. Put

\[
 C_{\rm col}=\dim_{\mathbb C}D.\mathrm{Column},\qquad
 d_{\rm src}=D.\mathrm{rowDim},\qquad
 k=D.r+1-D.m,\quad a=D.a,\quad b=D.b.
\]

The source gives more than the upper bound in RowDimension.lean.
Apply FillingTheorem.lean, Data.ramifiedColumns_fill_rows, to the zero
subspace. By the definition of IsSpread in OneDeterminant.lean, one
actual map

\[
 D.\mathrm{goodProjTranslate}(s)\circ D.\mathrm{poincare}
       \circ(c\,D.\mathrm{ramifyingOp}(\mathrm{univ}))
\]

has kernel of dimension at most
\((1/2+b^{-2})C_{\rm col}\). Rank-nullity therefore proves

\[
 d_{\rm src}\ge(1/2-b^{-2})C_{\rm col}.                    \tag{18.1}
\]

This uses the full column domain of the stated spread theorem, including
its actual ramifying operator. No lower bound for the dimension of an
arbitrarily chosen short-image span is substituted for (18.1).

There is also an exact description of the relevant column dimension.
ColumnDefs.lean defines Column at stage zero, where \(|X_0|=k\), and
LiveSum.lean defines its weight \(\kappa\). For \(1\le h<k\), the only
nonzero \(\kappa_\tau(h)\) is \(\kappa_\tau(1)=a\) at a top; it is
zero at a non-top. The additional columns of height \(k\) or higher
do not enter this rank-\(k\) Weyl module. The determinant exponent
lastEntry at stage zero is zero. For \(k>1\), Hook.lean,
schur_one_row_eq_symPowMatrix, identifies a top's basis with degree-\(a\)
monomials in \(k\) variables. The number of these monomials is
\(\binom{a+k-1}{k-1}\). At the other places the module is one-dimensional.

Let \(c_{\rm cls}\) be the actual number of classes of columnLevel.
The theorem classAut_columnLevel_eq_bot and DeltaForms.lean,
finrank_levelSpace_smoothFormRep, consequently give

\[
 C_{\rm col}
   =c_{\rm cls}\binom{a+k-1}{k-1}^{\,|D.\mathrm{tops}|}
   \ge\binom{a+k-1}{k-1}.                                    \tag{18.2}
\]

Here \(c_{\rm cls}\ge1\) because the identity has a class, and the
identity infinite place is a top by the definition of tops. Thus no
mass lower bound, unspecified eigenvalue count or asymptotic dimension
formula is needed. The elementary monomial count and its application
to these declarations are paper deductions in this section.

For the actual family chosen by DataExist.lean, exists_data, take
\(0<\varepsilon<1/100\), \(D.x=x\) and \(\log b=x^\varepsilon\).
AdmissibleData.lean gives

\[
 a\ge xb,\qquad x^5\le D.r\le3x^5,\qquad D.m\le2\sqrt x.
\]

For all sufficiently large \(x\),
\(x^5/2\le k-1\le3x^5\),
\(\log(a/(k-1))\ge\tfrac12\log b\), and
\(1/2-b^{-2}\ge1/3\). Since
\(\binom{a+k-1}{k-1}\ge(a/(k-1))^{k-1}\), (18.1)--(18.2) imply

\[
 \boxed{\displaystyle
 \log d_{\rm src}\ge\tfrac14 x^{5+\varepsilon}-\log3.}       \tag{18.3}
\]

This comparison uses the stated identification of the source scale
\(D.x\) with \(x\). It is not a parameter matching theorem for the
other source and native data.

### 18.2. The native rank is explicit, but its translation count is free

Now use the native notation of NativeSignSchurHandoff.originalGx.
Let \(P\ne\varnothing\) be the original admitted prime set,
\(\mathrm{Top}\) the original nonempty top set, \(T\) the original
nonempty translating set and \(n_{\rm tr}>0\) its row parameter. Put

\[
 V=\operatorname{occupied}(\mathrm{Top},P,g),\qquad
 k_{\rm tr}=|T|n_{\rm tr}.
\]

Write \(l_s=|\operatorname{partnerPrimes}(s)|\) for each occupied
site. With the original nonempty-band hypotheses, one block has
anchored rank \(l_s\) and bare-star rank \(l_s-1\). The exact
declarations primeAt_sum with weight one and siteRows_card give

\[
 \sum_{s\in V}l_s=|\mathrm{Top}|\,|P|,
\]

\[
 \begin{split}
 M&=k_{\rm tr}|\mathrm{Top}|\,|P|,\\
 B&=k_{\rm tr}|V|,\\
 n_{\rm star}&=M-B .
 \end{split}                                                   \tag{18.4}
\]

Here \(M\) is the sum of the anchored block ranks and \(B\) is the
number of existing block anchors. The four-sector observation matrix
has twice the anchored rank, as its fixed change of coordinates gives
the unsigned and signed anchored blocks. These are ranks in the
direct sum which represents the product of the original block
determinants. A rank-zero star still has its existing anchor; the
separate scalar factors in the complete certificate are not deleted
or counted as new independent star columns.

For the selected high-thick population, the host is the original
AlpogeNativeDyadicH, \(|P|\le x\), and
nativeConstructedDyadicGzPayment supplies
\(|H|\le x^{2+8\varepsilon+\varepsilon/100}\). Thus

\[
 M\le n_{\rm tr}x^{5+16\varepsilon+2\varepsilon/100}.          \tag{18.5}
\]

However, that same native theorem quantifies over **every** positive
\(n_{\rm tr}\). Its height, width, density, host and conductor
hypotheses place no upper bound on this parameter. Given one admissible
width row, assigning that same width to every original row label gives
an admissible family at any chosen finite \(n_{\rm tr}\). The upper
address bound \(U\le(x+1)b\), the original Hasse energy bound \(U^4\)
and every per-row coefficient norm remain unchanged. The sums and their
earned normalization both acquire the same factor \(n_{\rm tr}\).

Consequently, (18.3) and (18.5) obstruct a near-full-source comparison
for a *fixed* original population whose \(\log n_{\rm tr}\) is too
small, but do not obstruct a parameterized construction that legitimately
chooses an enormous original \(n_{\rm tr}\). There is no asserted
polynomial bound on this free parameter. Once a particular population
has been fixed, changing its row count is a change of construction and
must not be represented as preserving that population.

There is a separate shared-address distinction. In
NativeTranslatedSlotFrame.translated_augmented_frame, the translates
are inserted into the same coordinate interval at each site, and their
operators are summed before the trace-square estimate. Their shared
ambient dimension is at most

\[
                    \sum_{s\in V}(\lfloor h_s(0)\rfloor+1),  \tag{18.6}
\]

independently of \(n_{\rm tr}\). Repeating a width row does not add
linearly independent vectors there. The direct-sum rank in (18.4)
therefore cannot be used as the rank of this overlapping shared-address
union. A proposed map must specify which of these actual spaces it uses;
the product-of-block-determinants identity alone does not identify the
two ranks.

### 18.3. The bare-star fraction problem does not disappear with more rows

The particular realization in §12.5 assigns an independent source
vector to every original band in its common anchored layer space.
For the direct sum in (18.4), it requires \(M\le d_{\rm src}\),
while retaining only the original stars gives \(n=M-B\).
The literal source forward theorem requires

\[
             \frac{d_{\rm src}-n}{d_{\rm src}}\le4/b^2.
\]

For every \(d_{\rm src}\ge M\), however,

\[
 \frac{d_{\rm src}-n}{d_{\rm src}}
 \ge\frac{B}{M}
 =\frac{|V|}{|\mathrm{Top}|\,|P|}
 \ge\frac1{|P|}.                                              \tag{18.7}
\]

The last step uses \(l_s\le|P|\) and
\(\sum_s l_s=|\mathrm{Top}|\,|P|\). Thus this **bare-star,
independent-common-layer** realization cannot meet the literal source
quota when \(b^2>4|P|\), regardless of how large the original
translation count is chosen. Doubling both the retained and omitted
directions in the four-sector realization leaves this fraction
unchanged. If a different variant already retains the anchor in one
sector, its retained and omitted counts must instead be recomputed;
(18.7) is not assigned to that variant without this count. A block
with no star directions only increases the missing
fraction; it is not silently removed.

This conclusion is about the stated realization and the literal
near-full-source theorem. It does not apply to a construction that
genuinely retains the existing anchors, or to a direct eligible-cut
denominator/common-table argument that does not invoke that quota. In
particular it is not a reason to require an ambient isometry.

### 18.4. Genuinely retained anchors have a sharper determinant price

There is a favorable improvement to the upper Gram comparison for this
second variant. Suppose \(M\) independent vectors \(Y=(y_i)\) have
actually been selected from the same short source family of §12.5.
Keep their actual \(q,B_s,S,t\), hence the actual uniform source
index \(\delta_{\rm src}=|t|C_{\rm col}D.\mathrm{budget}\).
Let \(\widehat A_D\) be the block-diagonal matrix of the original
square anchored amplitude matrices, and let
\(J=\bigoplus_bJ_b\) be the complete original physical Hasse layer
frame. Put \(\Delta_b=\det(J_b^*J_b)\ge1\).

The column bounds in short_forms and Hadamard's inequality give, at
every conjugated realization,

\[
 \det\operatorname{Gram}_\sigma(\Theta_1Y)
                         \le e^{M H_{\rm short}}.
\]

The matrix \(\widehat A_D\) is square and integral. Consequently

\[
 \begin{split}
 \det\operatorname{Gram}_\sigma(\Theta_1Y\widehat A_D)
 &\le e^{M H_{\rm short}}|\det\widehat A_D|^2\\
 &=\frac{e^{M H_{\rm short}}}{\prod_b\Delta_b}
       \det\operatorname{Gram}(J\widehat A_D).                 \tag{18.8}
 \end{split}
\]

There is **no \(M\log M\) loss** in this full anchored determinant
calculation, and no additional Hasse energy loss. It does not use an
orthogonal short basis. The scalar-to-conjugated-Gram conversion needed
by one_determinant is the same norm_map_det_gram_le argument used in
§12.5; arbitrary automorphisms are not assumed to commute with complex
conjugation.

If a block's already specified positive physical metric has scalar
\(Q_b>0\), its determinant is instead
\(Q_b^{l_b}\Delta_b|\det A_{D,b}|^2\). Relative to that fixed
physical Gram, (18.8) has the exact extra log determinant allowance

\[
 M H_{\rm short}-\sum_b\log\Delta_b-\sum_b l_b\log Q_b.       \tag{18.9}
\]

The actual positive metric scalar is meant here, not the possibly
nonpositive mixed tested coefficient. Every class/factorial multiplier
already present in that metric stays in \(Q_b\).

The integral-span result in §12.5 supplies IndexLe for
\(Y\widehat A_D\) with the same \(\delta_{\rm src}\); it now
applies to the anchor columns as well as the star columns. This is an
actual arithmetic and norm payment for retaining the existing anchors,
not a declaration that those directions are free. It changes the
retained rank from the bare-star value in (18.4), and any use must state
that rank and its complete determinant. Nor does it identify
\(\delta_{\rm src}\) with an originally prescribed native allowance.

Even for this variant, one must actually select \(M\) independent
short columns and verify the source quota. The source supplies a lower
bound for the short-span dimension, while \(M\) in (18.4) has its
actual divisibility and block-count restrictions. Neither choosing a
large row parameter nor (18.8) by itself proves that both requirements
hold simultaneously.

### 18.5. The next arithmetic map keeps the genuine source gain

The concrete map available from the actual source remains

\[
 \mathcal F=Y\,\operatorname{diag}_b(P_bR_b),\qquad
 \mathcal F(J\widehat A_D)=Y\widehat A_D,                       \tag{18.10}
\]

on the corresponding direct sum of original blocks. Its qualifications
are the actual short images and their integral recombinations, not a
claim that columnCoords is the physical Hasse map. The declaration
columnCoords in New/Filling/ColumnCoords.lean is specifically class
evaluation followed by the Weyl--Bessel coordinate equivalence.

The finite-place gain in (18.10) comes from
LocalStatement.lean, exists_indexDvd_Bmu_divisible. Before multiplying
by the rational \(q\) of short_forms, it constructs a column submodule
\(S_p\) with IndexDvd dividing \(p^{\ell_p}\), where
\(\ell_p\le D.\mathrm{allowedLoss}(p)C_{\rm col}\), on which the actual
theta-chain map \(B_\mu\) has its required \(p^\beta\) divisibility.
This is the source's determinant-index statement over its valuation
ring, not a claim of finite cardinal index in a \(\mathbb C_p\) lattice.
The same submodule works for the good data and twists in that
declaration. IndexDvd.sup and its integral-span extension carry this
already established gain through (18.10).

This is a different finite calculation from dividing a primitive native
frame by \(p^\beta\). For a native integer frame \(X\) with the
actual integral left inverse, physical_lift_left_inverse gives

\[
 \{z\in\mathcal O^r:p^{-\beta}TXz\in\mathcal O^\Omega\}
                           =p^\beta\mathcal O^r
 \quad(\beta\in\mathbb N),                                  \tag{18.11}
\]

because applying that left inverse proves the reverse inclusion.
The scalar division then costs exactly \(r\beta\log p\) on the
original coefficient lattice. No common-table identity turns (18.11)
into the source's pre-normalization divisibility theorem.

Finally, for a square fitted amplitude \(\widehat A_\vartheta\)
on the same selected source columns, the exact determinant reading is

\[
 \frac{\det\operatorname{Gram}(\Theta_\vartheta
                         Y\widehat A_\vartheta)}
      {\det\operatorname{Gram}(\Theta_1Y\widehat A_D)}
 =\underbrace{\frac{\det\operatorname{Gram}(\Theta_\vartheta Y)}
                   {\det\operatorname{Gram}(\Theta_1Y)}}_
                  {\displaystyle\zeta_Y(\vartheta)}
       \left|\frac{\det\widehat A_\vartheta}
                    {\det\widehat A_D}\right|^2.              \tag{18.12}
\]

The common metric cancels between D and E at one fixed twist, exactly
as in (12.14). Across twists, (18.12) keeps its actual source factor.
It equals the full source volume ratio only when the selected columns
span all source rows. The new range descent and finite output
normalization in §§15--17 do not assign this factor a native value.
Thus (18.8) pays a previously unnecessary determinant-size loss, and
(18.7) resolves the bare-star quota question for its stated map; neither
is asserted to establish the remaining source/native fitted-determinant
comparison or the final native height bound.

## 19. The verified nonterminal source now bounds the complete certificate

**The source-backed scalar estimate is now a paper consequence of the
verified forward producer and the existing complete-certificate identity.**
For every \(\varepsilon>0\), there are \(C_\varepsilon\ge0\) and
\(X_\varepsilon\) such that, at every real \(x\ge X_\varepsilon\),

\[
 \boxed{\displaystyle
 \left|\frac6{\lfloor\sqrt x\rfloor}
                 \log R_{\rm full}(x)\right|
       \le C_\varepsilon x^{1/2+\varepsilon}.}                \tag{19.1}
\]

This is an actual deduction from the source arithmetic development,
not an argument assuming RH. It closes the previously open scalar
estimate in that source-backed sense. The calibration identity used
below remains a paper result, so (19.1) is not asserted to be a new
Lean theorem. It also does not identify the physical Hasse family with
the source's arithmetic rows or supply an independent proof from the
primitive lattice identities of #1216.

### 19.1. Keep the literal complete product

For sufficiently large real \(x\), keep precisely the construction in
[the sparse-anchor note, §5](NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md)
and [the split-factorial note, §§2--5](SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md):

\[
 \begin{gathered}
 c(x)=\lfloor\sqrt x\rfloor,\qquad m(x)=4\lfloor x/4\rfloor,\\
 P^*(x)=\{p\text{ prime}:\sqrt x\le p,\ p+1\le x\},\\
 d_p=\lfloor cx/p\rfloor-c,\qquad h_p=v_p(J),\\
 \beta_p=d_p-\lfloor d_p/6\rfloor,\qquad
 \alpha_p=d_p-\lfloor(h_p-6)_+/6\rfloor,\\
 R_{\rm full}(x)=\prod_{p\in P^*(x)}p^{\beta_p-\alpha_p}.
 \end{gathered}                                               \tag{19.2}
\]

Here \(J\) is the fixed calibrated integer from that construction,
with its original integral-defined calibration parameter. More
explicitly, for \(n=m/2\) and the original upper-address readings
\(b_k=\lfloor cH_m(k)\rfloor\), it is

\[
        J=n^c\prod_{n<k<m}k^{b_k}(m-k)^{2c-b_k}.
\]

No calibration parameter is chosen using the new estimate.
The capacity statements ensure that both original removals are
legitimate; the exponent difference in (19.2) is an integer, possibly
negative. Thus \(R_{\rm full}(x)\) is a positive rational number and
its real logarithm is defined.

The product is over the complete \(P^*\), not its served Frobenius
subset. Every pivot factor omitted by a local sparse ratio has already
been restored. A one-layer block contributes its scalar factor even
though its star rank is zero. There are no added partner incidences,
discarded unserved labels, or changes to the original scalar ledger.
In particular, no auxiliary numerical centering is subtracted from the
literal product before taking its logarithm.

### 19.2. The calibration error is an unconditional uniform real bound

Define the complete real arithmetic source

\[
 G_z(x)=\sum_{1\le n\le\lfloor x\rfloor}
       \Lambda(n)(x/n-1)-x\log x+(1+\gamma)x.
\]

This is exactly statementOCGz in AlpogeNativeBoundHandoff.lean.
The compiled identity nativePrincipalCyclicGm_eq_statementOCGz identifies
it with the principal cyclic source, and statementOCGz_eq_native
identifies it with the original native arithmetic source. All proper
prime powers and the Euler centering are included.

The complete handoff in the sparse-anchor note, §5, means that there
are fixed constants \(K\ge0\) and \(X_{\rm cal}\ge4\) with

\[
 \mathcal E(x):=G_z(x)+\frac6{c(x)}\log R_{\rm full}(x),
 \qquad
 |\mathcal E(x)|\le K\sqrt x\log x
 \quad(x\ge X_{\rm cal}).                                   \tag{19.3}
\]

The constants here are uniform in real \(x\). This is the existing
paper calibration result; it contains no RH or signed prime-cancellation
hypothesis. Its error ledger can be read directly from the stated local
formula

\[
 \frac6c(\beta_p-\alpha_p)
 =E(p/m)+O\!\left(\frac m{cp}+\frac1c+\frac1p\right)
 \quad(p\in P^*).
\]

Chebyshev and partial summation give
\(\sum_{p\in P^*}(\log p)/p=O(\log x)\) and
\(\sum_{p\in P^*}\log p=O(x)\); also \(c\asymp\sqrt x\).
These pay the displayed local rounding errors by
\(O(\sqrt x\log x)\). The calibrated residual's
\(E(y)=O(y)\) near zero and its vanishing on \([1/6,1]\), together
with the small-divisor, proper-power and endpoint bounds in the
split-factorial note, give the complete source rather than a filtered
prime sum. Finally \(0\le x-m<4\) costs \(O(\log x)\) in the
complete centered source. Floors and changes in \(P^*(x)\) therefore
remain covered at their actual real endpoints; no continuity of
\(R_{\rm full}\) is being assumed.

The fixed subtraction of six in \(\alpha_p\), including the
corresponding theta-type offset when separated in a numerical audit,
is part of \(\mathcal E\). It is not removed by replacing
\(R_{\rm full}\) with a different certificate.

### 19.3. Obtain the complete real source bound without a terminal RH premise

The auxiliary theorem
SourceForwardHeightConstruction.forwardHeightComparison is now a
verified closed producer of the original quantified ForwardHeightComparison.
Apply the already compiled conditional theorem
ForwardHeightReturn.principalCyclic_and_NNS_of_forward to that producer.
For every \(0<\delta<1/4\), its first conclusion and the exact cyclic
identity give a constant \(A_\delta\ge0\) such that

\[
          |G_z(x)|\le A_\delta x^{1/2+\delta}
                    \quad\text{for every real }x\ge2.          \tag{19.4}
\]

The constant is selected before \(x\). The input is the arithmetic
forward producer, not either the auxiliary terminal RH theorem or the
native RH consumer. The bridge's proof goes through its nonterminal
prime-error and zero-exclusion argument, then the explicit formula and
Euler-centered integral for this precise source. The separately named
closed principalCyclic_and_NNS wrapper is only the direct application
of these declarations; its separate replay status does not change this
paper instantiation of the verified producer and compiled conditional
bridge.

Now fix any \(\varepsilon>0\) and set
\(\delta=\min(\varepsilon/2,1/8)\). Then
\(0<\delta<1/4\) and \(\delta\le\varepsilon\). For \(x\ge1\),
the elementary bound \(\log x\le x^\delta/\delta\) gives, using
(19.3)--(19.4),

\[
 \begin{split}
 \left|\frac6c\log R_{\rm full}(x)\right|
  &=|\mathcal E(x)-G_z(x)|\\
  &\le K\sqrt x\log x+A_\delta x^{1/2+\delta}\\
  &\le (A_\delta+K/\delta)x^{1/2+\delta}\\
  &\le (A_\delta+K/\delta)x^{1/2+\varepsilon}
       \qquad(x\ge X_{\rm cal}).
 \end{split}                                                   \tag{19.5}
\]

This proves (19.1), for example with
\(C_\varepsilon=A_\delta+K/\delta\) and
\(X_\varepsilon=X_{\rm cal}\). In particular it supplies both
signs, including the previously requested direction

\[
 \boxed{\displaystyle
 \log R_{\rm full}(x)
   \ge-\frac{C_\varepsilon}{6}\,c(x)x^{1/2+\varepsilon}.}       \tag{19.6}
\]

The corresponding upper bound has the opposite sign. Multiplication
by \(c/6>0\) is the only normalization in this step.

### 19.4. The verified original windows already give the required lower bound

There is also a direct deduction requiring only the verified closed
SmallEpsilonWindowBound \(1\ (1/4)\). It preserves the original
windows \([Y,Y^{3/2}]\) exactly.

For the same \(\delta\), choose the constant \(A\) in that window
theorem before specifying a location. Given any requested \(Y_0\),
request a source window beyond
\(\max(Y_0,X_{\rm cal},2)\). The theorem gives a single
\(Y\ge\max(Y_0,X_{\rm cal},2)\) such that for **every** real
\(y\in[Y,Y^{3/2}]\),
\(G_z(y)\le A y^{1/2+\delta}\). Equation (19.3) then yields

\[
 \frac6{c(y)}\log R_{\rm full}(y)
   \ge-(|A|+K/\delta)y^{1/2+\varepsilon}
       \quad\text{for every }y\in[Y,Y^{3/2}].                 \tag{19.7}
\]

Thus even this one-sided window route pays the lower bound with a
constant chosen before \(Y_0\), on the whole original interval.
It does not select isolated integer points or replace that interval
by a doubling window. The stronger (19.5) proves the absolute bound
at all sufficiently large real points, so it in particular applies to
these same complete windows.

### 19.5. What has closed, and what this proof does not identify

The source-backed inequality for the **actual** complete calibrated
\(R_{\rm full}\) is now proved at paper level. The earlier statement
in the sparse-anchor note that its scalar window bound had not been
proved is superseded in this precise source-backed sense. For the
served-frame notation of that note, its additional handoff

\[
 \frac6c\log R_{\rm full}
       =L_x+U_x+O(\sqrt x\log x+x^{\varepsilon_0/8}\log x)
\]

therefore bounds the combined served-plus-unserved reading on its
original admissible family as well, with the displayed errors retained.
For the original small \(\varepsilon_0\) regime these errors are
absorbed in any requested \(x^{1/2+\varepsilon}\) allowance. No
bound for the served term alone is inferred by dropping \(U_x\).

Likewise the exact signed constant-family bill
\(-2\log R_{\rm full}\) appearing in the positive-fit calculation
now satisfies
\(-2\log R_{\rm full}\le(C_\varepsilon/3)c\,x^{1/2+\varepsilon}\).
This bounds that arithmetic number using the verified source theorem;
it does not turn the earlier primitive fitting argument into an
independent proof of its smallness.

Three statuses remain distinct. The nonterminal source producer and
the original native analytic bridge are kernel-verified inputs. The
calibrated complete-certificate identity and the deduction (19.5) are
paper mathematics, not a newly checked certificate theorem in Lean.
The construction of an independent arithmetic kernel on the prescribed
physical Hasse rows, with its original fitted determinant, integral
index and norm budget, remains the separate attachment problem studied
in §§12--18. No claim about that map is used to prove (19.1), and no
terminal RH theorem is used as a premise.

## 20. A source frame and its metric dual cancel the cross-twist determinant

There is a further concrete improvement to the physical attachment.
The two existing anchored sectors can carry an actual source frame and
its metric dual. Their **complete Gram determinant** then agrees with
the original physical determinant at every twist: the factor
\(\zeta_Y\) in (18.12) cancels. This needs neither an individual dual
norm bound nor an ambient isometry. The finite-place calculation below
identifies exactly what is required to turn that determinant identity
into an arithmetic bound. It does not assert that this requirement is
already paid, or that these constructed maps are the previously
specified native nominal coefficient maps. This section is a paper
construction; no new Lean theorem is claimed.

### 20.1. Vary the maps on the fixed original sectors

In one existing nonempty anchored block retain
\[
 J=TE,\qquad H=J^*J,\qquad \Delta=\det H>0,
 \qquad d=\operatorname{rank}J.
\]
Here \(J\) has its actual integral left inverse from physical Hasse
recovery. Let \(A_M,A_D\in GL_d(\mathbb Q)\) be the original unsigned
and signed anchored amplitude matrices. Let \(A_\vartheta\) be the
specified fitted signed amplitude, with \(A_o=A_D\) at the baseline.
For the positive-capacity fit these are the literal matrices of
NATIVE_POSITIVE_TWIST_FULL_RECOMBINATION_20261129.md. The argument also
applies to the restored full-product matrices, with their original
anchor and scalar ledger. Write \(a_M=\det A_M\) and
\(a_\vartheta=\det A_\vartheta\).

Keep the original positive rational physical metric scalars
\(q_+,q_->0\) on the two sectors. They include a class or factorial
factor only when that factor is actually present in the measured
metric. They are not substituted for a mixed tested coefficient.
The common-scalar case is \(q_+=q_-=q\).

Choose an actual injective source frame on an invariant cut as in §16.6,
\[
 B_\vartheta=u_\vartheta Y,\qquad
 L_\vartheta=\operatorname{range}B_\vartheta,
 \qquad M_\vartheta=B_\vartheta^*B_\vartheta>0
\]
of rank \(d\). For the arithmetic statements below, use an eligible
cut with the actual apt-label, lift, row and Selmer witnesses of
denominatorLe_rowBudget, whose baseline output cut has algebraic
coordinates in the realization of §17.5. These are qualifications on
a chosen actual source cut, not an identification of that cut with
the original physical rows.

There is a direct way to supply the field premise at every fitted
twist, without asserting that the entries of \(B_\vartheta\) are
algebraic. Formula (16.5) makes \(K_0\) algebraic, and the actual
comparison-form integrality makes
\(X_0=\mathrm{gl}_\vartheta K_0\) algebraic in the finite adjusted
class coordinates. Choose a split place \(w\) off the level and set
\[
 K_w=\operatorname{range}(e_0)\cap
          \ker H_w(\operatorname{testValue}(w)).
\]
The exact range_goodLift_le, range_tupleIdem_le and
heckePolyOnForms_testValue_eq_zero chain used in
LiftVolumeHeight.lean puts \(L_\vartheta\) inside \(K_w\).
Repaired testedness means that \(X_0\) is orthogonal to
\(K_w\cap L_\vartheta^\perp\). Hence
\[
 P_{K_w}X_0=P_{L_\vartheta}X_0
                =\gamma_\vartheta B_\vartheta M_\vartheta^{-1},
 \qquad L_\vartheta=\operatorname{range}(P_{K_w}X_0).
\]
The finite-coset Hecke operators and the finite central idempotent
are algebraic in these coordinates. The scalar testValue is algebraic
as well: SplittingCharOnU1.lean::exists_chiFin_pow_eq_prod expresses a
positive power of the finite character value as a product of algebraic
numbers; FiniteMultiplier.lean relates this value to the splitting
multiplier by an algebraic local norm factor; baseChange_upsilonU1,
AutChar.spaceChar, frobValue and StackedDeterminants.lean::testValue
then give the asserted algebraicity. This is a paper deduction from
those declarations, not a separately compiled algebraicity lemma.
Consequently \(K_w\), its orthogonal projector in the actual
algebraic class/Weyl metric, and the displayed range are algebraic.
A finite compositum with the actual gauge data supplies the
conjugation-stable field needed for §16.2. No indefinite period
coordinate has been declared algebraic in this argument.

On the two fixed layer-coordinate spaces define
\[
 \mathcal B_\vartheta=
   \operatorname{diag}\left(
      \sqrt{q_+}\,B_\vartheta,
      \sqrt{q_-}\,B_\vartheta M_\vartheta^{-1}H\right).
                                                               \tag{20.1}
\]
The target is the orthogonal direct sum of two copies of the actual
source output space, indexed by the two sectors already present in
this physical block. Thus cross-sector orthogonality is part of this
explicit direct-sum construction; it is not claimed for two arbitrary
subspaces of one automorphic-form space. No extra physical sector,
column or address is added. This target is also not silently identified
with one original Data.rows module.

To apply a determinant theorem to a **fixed input family**, take
\(x=\operatorname{diag}(A_M,A_D)\) and the varying linear maps
\[
 \mathsf u_\vartheta=
   \mathcal B_\vartheta
                  \operatorname{diag}(I,A_\vartheta A_D^{-1}).
\]
Then
\[
 \mathsf u_\vartheta x=
 \operatorname{diag}\left(
   \sqrt{q_+}\,B_\vartheta A_M,
   \sqrt{q_-}\,B_\vartheta M_\vartheta^{-1}H A_\vartheta
                       \right).                              \tag{20.2}
\]
Composing with the integral left inverse of \(J\) in each sector
realizes these maps on the original physical range. The retained
columns of \(x\), and the already present complementary anchor
columns, stay fixed. In particular their counts remain the original
\(n\) and \(k=2d-n\) for this two-sector block. If only a different
specified subset of those columns was retained, that subset and its
actual complement must be used instead.

The original four-sector observation is converted to these two
orthogonal sectors by its existing fixed change of coordinates.
Its actual coefficients, including any halves or square roots of two,
remain in the integral-coordinate calculation. A real unitary change
preserves the Gram determinant; this does not declare its entries
integral at the prime 2.

### 20.2. The complete measured determinant agrees exactly

The second block in (20.1) has Gram
\(q_- H M_\vartheta^{-1}H\). Therefore
\[
 \det\operatorname{Gram}(\mathsf u_\vartheta x)
   =(q_+q_-)^d\Delta^2
       \overline{a_Ma_\vartheta}\,a_Ma_\vartheta
   =:\mathcal D_\vartheta.                                  \tag{20.3}
\]
This is exactly the Gram determinant of the original physical
two-sector frame
\(\operatorname{diag}(\sqrt{q_+}JA_M,
\sqrt{q_-}JA_\vartheta)\). In particular
\[
 {\det\operatorname{Gram}(\mathsf u_\vartheta x)\over
  \det\operatorname{Gram}(\mathsf u_o x)}
       =\left|a_\vartheta/a_D\right|^2.                       \tag{20.4}
\]
The source determinant \(\det M_\vartheta\) cancels, rather than
being assigned a fitted native value. The determinant is nonzero,
so the complete column rank is exactly the old \(2d\).

This directly supplies the Archimedean hypothesis hα of
New/Heights/OneDeterminant.lean::one_determinant. That hypothesis is
\(\lvert\sigma(\det\operatorname{Gram}(\mathsf u_o x))\rvert
\le e^\alpha\), not an individual norm estimate for every column.
Here \(\mathcal D_o\) is the original positive rational physical
determinant, fixed by every \(\sigma\), so one can use its original
complete-determinant allowance for \(\alpha\).

This distinction matters. For an arbitrary automorphism of
\(\mathbb C\), it is generally false that
\(\sigma(M_\vartheta)
=\operatorname{Gram}(\sigma B_\vartheta)\): the automorphism
need not commute with complex conjugation. No such equality is used
in (20.3). Conversely, (20.3) alone does not give the stronger
all-conjugate positive covolumeSq bound on the retained subfamily
required by the literal ForwardHeightComparison interface. The
direct one-determinant route can use (20.3) without first proving
that stronger interface premise.

### 20.3. Exact coordinates in the actual integral output lattice

Fix the indexed prime and twist. Use the actual class representatives,
Weyl gauges and their clearings. Let \(Z_\vartheta\) be a common
semilocal basis of the saturated integral intersection lattice in
\(L_\vartheta\), as in §16.2, and put
\[
 B_\vartheta=Z_\vartheta C_\vartheta,
 \qquad G_\vartheta^{\rm sat}=Z_\vartheta^*Z_\vartheta,
 \qquad \mathfrak g_\vartheta=\det G_\vartheta^{\rm sat}>0.
\]
The basis is integral at every place above the indexed prime. Its
scalar extension gives the actual local intersection lattice at
each full field identification. The coordinate matrix
\(C_\vartheta\) need not itself be integral or algebraic; the
following identities are identities of complex matrices and can be
read through the full field identifications used by the source.

Since \(M_\vartheta=C_\vartheta^*
G_\vartheta^{\rm sat}C_\vartheta\), the exact full coordinates of
(20.2) in \(Z_\vartheta\oplus Z_\vartheta\) are
\[
 \mathcal P_\vartheta=
 \operatorname{diag}\left(
   \sqrt{q_+}\,C_\vartheta A_M,
   \sqrt{q_-}\,(G_\vartheta^{\rm sat})^{-1}
               C_\vartheta^{-*}H A_\vartheta\right).         \tag{20.5}
\]
Thus \(N_\vartheta=\mathcal P_\vartheta^{-1}\) recombines the
full frame exactly into this actual integral basis, and
\[
 \det N_\vartheta
  =(q_+q_-)^{-d/2}
    {\overline{\det C_\vartheta}\over\det C_\vartheta}
    {\mathfrak g_\vartheta\over
                         \Delta a_Ma_\vartheta}.
                                                               \tag{20.6}
\]
This uses column recombination; the source's row-combiner convention
uses \(N_\vartheta^{\mathsf T}\), with the same determinant.
This includes the physical scalar, the complete amplitude determinant
and the physical discriminant. No one of them is a free normalizer.
Changing the semilocal basis multiplies its Gram determinant by a
product of two local units, so the paired local quantity below is
independent of that choice.

Let \(\jmath^c=\jmath\circ\mathrm{conj}\). The phase in (20.6)
cancels exactly between these two places:
\[
 |\jmath(\det N_\vartheta)|\,
 |\jmath^c(\det N_\vartheta)|
       =\left|\jmath\left(
                    {\mathfrak g_\vartheta^2\over
                                           \mathcal D_\vartheta}
                              \right)\right|.                \tag{20.7}
\]
No equality of the two individual absolute values is asserted.
The corresponding Gram determinant after integral normalization is
\(\mathfrak g_\vartheta^2\), since the output is precisely
\(Z_\vartheta\oplus Z_\vartheta\). Thus cancellation of the
source metric is compatible with an exact arithmetic calculation;
it leaves the actual saturated source discriminant in that calculation.

There is also an optimality statement for these fixed actual lattices.
If a full recombination \(N'\) has integral output at \(\jmath\),
then \(\mathcal P_\vartheta N'\) has integral entries. Hence
\(\lvert\jmath(\det N')\rvert
\le\lvert\jmath(\det\mathcal P_\vartheta)\rvert^{-1}\).
Equality is attained by \(N_\vartheta\). This prices the best full
determinant recombination into these lattices; it does not assert that
this lattice is the only permitted arithmetic realization.

### 20.4. What the paired determinant theorem actually needs

The proof of one_determinant uses its two individual determinant
lower bounds only through their product at \(\jmath\) and
\(\jmath^c\). The same proof therefore accepts the paired lower
bound
\[
 |\jmath(\det N)|\,|\jmath^c(\det N)|
    \ge e^{-2e_\ell}
          |\jmath(\overline\chi\chi)|^k,
\]
where \(\chi\) is the actual complementary scalar, with its own
proved signed HeightLe bound, and \(k\) is the original complement
count. It need not be the comparison-form scalar \(\gamma\).
Consequently the exact requirement for the optimal paired
normalization (20.7) is
\[
 \log\left|\jmath\left(
             {\mathcal D_\vartheta\over\mathfrak g_\vartheta^2}
                          \right)\right|
       +k\log|\jmath(\overline\chi\chi)|
                       \le 2e_\ell.                         \tag{20.8}
\]
This is a joint, signed local requirement. A standalone upper bound
for the valuation of \(\mathfrak g_\vartheta\) would be one way
to prove it; it is not necessary when the actual amplitude, scalar
or complementary terms compensate it. No such compensation is
discarded in (20.8).

There are two ways to price the normalized pairing, and a positive
denominator bill is not mandatory when the actual pairing is already
integral. First, LevelForms.lean::norm_inner_le_one applies to the
literal integralForms lattices. If the actual level has trivial class
stabilizers, it gives the entrywise pairing bound required by the
direct one-determinant proof, with no additional loss. This is the
case verified for the completed chain level in
SourceForwardHeightConstruction.forwardHeightComparison; that
level assertion must be checked again for the chosen output space.
The general AuxPair.FormV level fixes only the included block at
the chosen places and is not automatically a free level. For example,
the rational element \(\operatorname{diag}(I_r,-I_t)\), for a
nonempty complementary block, belongs to that level and stabilizes
the identity class. The completed-chain freeness assertion cannot
simply be transferred to it.

More generally, retain an actual integer \(A_{\rm cl}>0\) divisible
by the orders of its class stabilizers. The same lemma says that
\(A_{\rm cl}\) times every pairing of conjugate-integral forms is
integral. For the \(2d\)-column determinant this allows
\[
 b_\ell=2d\,v_\ell(A_{\rm cl})\log\ell,
 \qquad \sum_\ell b_\ell=2d\log A_{\rm cl}.
\]
Under its actual rank and level hypotheses,
ChosenPlaceLevels.lean::card_classAut_dvd_chosenGroupOrder supplies
\(A_{\rm cl}=D.\mathrm{chosenGroupOrder}\). This exact class price
is not automatically small on the native scale. In particular the
source HasLogUpper instance for \(\log A_{\rm cl}\) with parameter
\(32\log D.x\) means \(\log A_{\rm cl}\le D.x^{32}\), not
\(\log A_{\rm cl}\le32\log D.x\): Magnitudes.lean defines
HasLogUpper by an exponential upper bound.

Alternatively, the qualified source denominator theorem supplies a
pairing determinant bound on the actual integral cut. If its parameter
at this prime is \(\beta_\ell\), and \(r_O\) is the source index
cardinality in the actual AuxPair, it gives
\[
           |\jmath(\mathfrak g_\vartheta)|
                          \le e^{d r_O\beta_\ell}.
                                                               \tag{20.9}
\]
Indeed every column of \(Z_\vartheta\) is integral at all these
places and lies in \(L_\vartheta\), hence is automatically tested
against \(L_\vartheta^\perp\). On the two sectors the normalized
pairing determinant is therefore bounded by
\(e^{2d r_O\beta_\ell}\), so another available choice is
\(b_\ell=2d r_O\beta_\ell\). Integral changes of the chosen basis
preserve that bound by the determinant identity. Equivalently, one
can use the determinant-level variant in §3 of the common-range
attachment note. This is an alternative allowance; it is not added
on top of a proven zero-loss integral pairing. Nor is the class bill
added again when a smaller valid denominator allowance is used.
A determinant bound alone is not treated as entrywise integrality.

If (20.8) is proved with the original uniform finite-sum allowance
\(\sum_{\ell\in U}e_\ell\le\delta\) for every finite
\(U\subset\mathbb N\), the
resulting direct determinant allowance is
\[
 \alpha+2\delta+k g_\chi+\sum_\ell b_\ell,
\]
where \(g_\chi\) is the actual signed height allowance for
\(|\chi|^{-2}\), and \(b_\ell=0\) when the actual paired lattice
is already integral. The selected class or denominator sum and
\(\delta\) still have to fit the prescribed native budget. This is the literal
remaining estimate for this construction, not a budget assigned to
the target.

It is not necessary to prove an individual phase bound to use this
paired determinant argument. Nevertheless (20.7) alone does not prove
the original Data.IndexLe premise. That premise requires an integral
recombination matrix on the **retained** family, uniformly in the
stated twists and embeddings. In the coordinates (20.5), its actual
preimage is
\[
 \{a\in\mathcal O_\jmath^n:
          \mathcal P_{\vartheta,\mathrm{ret}}a
                          \in\mathcal O_\jmath^{2d}\},       \tag{20.10}
\]
with the original retained columns and the original fixed sector
change of coordinates. The inverse full matrix in (20.6) need not
be integral. An integral retained index is determined by this
preimage, not just by the full determinant. The already constructed
source short-row inclusion controls its actual source family and
integer combinations; it does not automatically control the inverse
Gram factor in the second block of (20.5).

### 20.5. The exact qualified test that would control the inverse Gram

Inequality (20.9) is in the opposite direction from an upper bound
for \(\lvert\jmath(\mathfrak g_\vartheta^{-1})\rvert\).
The stronger useful consequence of DenominatorLe has an explicit
evaluation determinant. Let \(F\) be a finite family of actual
first tests integral at every place above the prime, and \(X\) a
finite family of actual second tests integral at the selected place
and tested against \(L_\vartheta^\perp\). Put
\[
             E_F=Z_\vartheta^*F,\qquad E_X=Z_\vartheta^*X.
\]
For any two choices of \(d\) columns, the projected pairing is
\[
 \det(F_I^*P_{L_\vartheta}X_J)
       ={\overline{\det(E_F)_I}\det(E_X)_J
                                      \over\mathfrak g_\vartheta}.
                                                               \tag{20.11}
\]
Taking maximal minor absolute values in their **actual gauges** gives
\[
 |\jmath(\mathfrak g_\vartheta^{-1})|
 \le {e^{d r_O\beta_\ell}\over
          \Pi_{\jmath^c}(E_F)\Pi_\jmath(E_X)},               \tag{20.12}
\]
when both tables have rank \(d\). The finite paired Auerbach choice
can select common maximizing tests while preserving their additive
qualification. It does not set either displayed content to one.
The genuine Fock-dual first tests retain their source hook, class
and gauge factors, including at bad primes.

The repaired source comparison supplies a concrete second family.
With the normalized \(K_0\) of (16.7), let
\(X_0=\mathrm{gl}_\vartheta K_0\). The actual source identity is
\(B_\vartheta^*X_0=\gamma_\vartheta I\). Thus, if
\(X=X_0W\) is its actual integral normalization from §16.2, then
\[
 E_X=\gamma_\vartheta C_\vartheta^{-*}W,
 \qquad
 \det E_X=
       {\gamma_\vartheta^d\det W\over
                                      \overline{\det C_\vartheta}}.
                                                               \tag{20.13}
\]
Its rank and testedness are established. Its determinant valuation
still contains the actual output-lattice normalization \(W\).
Semilocal saturation makes that output integral and prices its exact
minor content; it does not prove that the pairing map
\(X\mapsto Z_\vartheta^*X\) has a primitive image in the dual
of the saturated cut lattice. A quantitative lower bound for the
mixed content in (20.12), or directly the weaker signed combination
in (20.8), is the specific absent witness in this route.

For the logical distinction alone, a primitive line in an integral
positive ambient space suffices: take \(v=(1,t)\in\mathbb Z^2\)
with \(5^K\mid1+t^2\), and suppose the tested subspace is exactly
\(\mathbb Cv\). Every integral tested vector is a local integral
multiple of \(v\), so pairing it with any integral first vector is
integral and the rank-one denominator bound can have parameter zero.
Nevertheless its saturated Gram is \(1+t^2\), whose inverse has
arbitrarily large 5-adic norm. Such integers \(t\) exist by lifting
the simple root of \(T^2+1\) modulo 5. This only shows that saturation
and the denominator assertion do not imply the missing dual-test
surjectivity. It is not a counterexample to the actual source
comparison family or its additional arithmetic hypotheses.

### 20.6. The source comparison scalar and the complete population

The dual used in (20.1) is also explicitly
\[
 B_\vartheta M_\vartheta^{-1}H
        =\gamma_\vartheta^{-1}
                         P_{L_\vartheta}X_0H.
\]
If the division by \(\gamma_\vartheta\) is omitted, the full
Gram determinant in (20.3) is instead multiplied by
\((\overline{\gamma_\vartheta}\gamma_\vartheta)^d\), and
the recombination determinant in (20.6) is multiplied by
\(\gamma_\vartheta^{-d}\). These are exact signed factors.
The source's reciprocal height can be used only with these actual
factors and their arithmetic normalizations. One cannot remove the
source scalar from the measured determinant while keeping its
reciprocal gain for free, nor replace its exponent \(d\) by the
original complement count \(k\) without a proved recombination
identity. No claim of an unavoidable positive scalar cost is made.

All formulas apply blockwise to the old complete population. Taking
their product retains each block's original dimension, retained
subset, complements, physical scalars and incidence multiplicity.
Unserved-prime and rank-zero scalar factors are still separate
original factors; an empty determinant does not account for them.
The fixed coordinate-change factors at the prime 2 are retained in
(20.10). No new source row-dimension quota is invoked by the direct
determinant construction; invoking the literal source forward cut
would still require its original quota and its stronger retained
norm and IndexLe hypotheses.

The result is a genuine cancellation of the previously explicit
cross-twist \(\zeta_Y\) at the level needed for the complete
one-determinant Archimedean input. It is accompanied by the exact
actual-lattice calculation (20.5)--(20.13). The verified closed
source forward producer does not identify these inverse-Gram
retained preimages or pay the displayed mixed-test content merely
by existing. Conversely, no impossibility of a common-table proof
is asserted: either the joint allowance (20.8) or a suitable actual
qualified evaluation bound in (20.12) would finish this specific
finite-place step. The all-real source-backed scalar estimate of
§19 remains proved independently of this further physical-map
construction.

## 21. Actual point-form recovery supplies the first mixed table

This is a paper consequence of the literal source maps, with no new
Lean claim. It sharpens (20.12): the first evaluation content has an
actual supplier with its precise output hook. The second evaluation
can also be normalized to the identity by an explicit algebraic
source map; its output integrality has a specific matrix criterion.
The finite theta recovery does not yet prove that criterion with
the already paid scalar. A different, paired projected-lattice
construction in §21.4 removes the saturated Gram determinant
without requiring this integral second-table normalization.

### 21.1. The output point forms recover every coordinate

Fix one prime and the actual output auxiliary pair \(O\) of §20.
Choose representatives \(r_c\) of its finite class set that are
`integralAbove` at that prime. The source's representative lemma
makes this choice work at every embedding above the same prime.
Use these actual representatives to form the adjusted coordinate
table \(\mathcal O_Z\) of the semilocal saturated frame
\(Z=Z_\vartheta\). Put
\[
 h_{\rm out}=\operatorname{hookNumber}
                 \bigl(O.\kappa,\operatorname{rankAt}(n)\bigr)>0.
\]
This is the hook of the **output** Weyl representation; it is not
the `smallHookNumber` of the input table space. Let \(G_W\) be its
Weyl Gram matrix and \(T_W\) its integer Fock-pairing matrix. The
source identity `weylGram_mul_fockPairing`, and symmetry, give
\[
                  G_WT_W=T_WG_W=h_{\rm out}I.
\]
For each output coordinate \((c,a)\), take the actual delta form
at \(r_c\) with value \((T_W)_{\cdot a}\). These are also actual
`pointForm` instances: `exists_reduceAt_mul_incl_eq` chooses a
matrix \(k\) independently of \(h\), so put \(h=r_ck^{-1}\).
The source theorem `inner_pointForm` then gives, for every output
form \(z\),
\[
 \langle f_{c,a},z\rangle
   =\operatorname{gramForm}((T_W)_{\cdot a},z(r_c))
   =h_{\rm out}\,z(r_c)_a.                              \tag{21.1}
\]
`weylGauge_deltaForm_le` and the integral-coordinate description at
an `integralAbove` representative prove that every \(f_{c,a}\)
is integral at **all** embeddings above the prime. No testedness
condition is required of this first family in `DenominatorLe`.
The exact class-sum delta identity already accounts for stabilizer
orders; no additional class-order multiplier occurs in (21.1).

Writing \(F\) for this complete first family, the column convention
of §20 gives
\[
 F^*Z=h_{\rm out}\mathcal O_Z,
 \qquad E_F=Z^*F=h_{\rm out}\mathcal O_Z^*.
\]
Saturation means that the maximal minors of \(\mathcal O_Z\)
generate the semilocal unit ideal. Consequently, at each of the
paired places,
\[
 \boxed{\Pi_{\jmath^c}(E_F)=|\jmath(h_{\rm out})|^d.}     \tag{21.2}
\]
Thus the first content in (20.12) is known exactly. This statement
does not remove a separate pairing allowance for the normalized
two-sector lattice in §20.4, and it does not assert that these
point forms are qualified **second** tests.

The source leaves are
`New/Rows/MemberKernels.lean::inner_pointForm` and
`theta_pointForm`,
`Lib/Adelic/CuspForms/DeltaForms.lean::classSum_deltaForm`,
`Lib/Adelic/CuspForms/ClassReps.lean::weylGauge_deltaForm_le`,
and the Weyl/Fock Gram identity used explicitly in
`New/Rows/LiftVolumeHeight.lean::norm_det_compressedGramOp_padic_le`.
In particular, `theta_pointForm` identifies the theta image of
each of these actual forms with its prescribed modular kernel;
(21.1) is not an assigned coordinate pairing.

### 21.2. The qualified dual table is algebraic and explicit

Keep the repaired actual comparison table
\(X_0=\mathrm{gl}_\vartheta K_0\), and define
\[
 E_0=Z^*X_0=\gamma_\vartheta C_\vartheta^{-*},\qquad
 Q_\vartheta(s)=sX_0E_0^{-1}
      ={s\over\gamma_\vartheta}X_0C_\vartheta^*.
                                                               \tag{21.3}
\]
It has the exact properties
\[
 Z^*Q_\vartheta(s)=sI_d,\qquad
 P_{L_\vartheta}Q_\vartheta(s)
       =sZ(G_\vartheta^{\rm sat})^{-1}.                    \tag{21.4}
\]
Every column is tested against \(L_\vartheta^\perp\), since
the repaired \(X_0\) has this property and it is closed under
complex linear combinations. The matrices \(Z\), \(X_0\),
their actual class-value metric, and their chosen gauge changes
are algebraic by §§16--20. Hence \(E_0\), \(E_0^{-1}\), and
\(Q_\vartheta(1)\) lie in one finite number field after enlarging
it by these finitely many entries. Formula (21.3) therefore
requires no algebraicity of an indefinite period matrix or of
\(C_\vartheta\) separately.

Let \(\mathcal O_{X_0}\) be the actual adjusted output coordinate
table at the chosen representatives. At a specified place, the
exact condition for \(Q_\vartheta(s)\) to be integral is
\[
 \boxed{\quad s\,\mathcal O_{X_0}E_0^{-1}
                     \in M_{N,d}(\mathcal O_\jmath).\quad}       \tag{21.5}
\]
Here \(N\) counts the source output coordinates and is not a
replacement for the original physical address count. Requiring
(21.5) at every place above the prime supplies all-place
integrality when that stronger qualification is needed. Semilocal
clearing guarantees some nonzero \(s\); it does not bound its
price on the native scale. No integrality of \(E_0^{-1}\) or of
the separate coefficient factors is demanded: cancellations in
the actual product in (21.5) are allowed.

If \(s\ne0\) and (21.5) holds at \(\jmath\), use \(X=Q_\vartheta(s)\)
as the second family. Equations (20.12), (21.2), and (21.4) yield
the concrete inequality
\[
 \log|\jmath(\mathfrak g_\vartheta^{-1})|
 \le d r_O\beta_\jmath
       -d\log|\jmath(h_{\rm out})|
       -d\log|\jmath(s)|.                                \tag{21.6}
\]
The clearing term is displayed, not declared paid. If one common
\(s\) works at both places and both denominator suppliers apply,
the corresponding sufficient allowance for (20.8) is
\[
 \begin{split}
 \log|\jmath(\mathcal D_\vartheta)|
 &+d r_O(\beta_\jmath+\beta_{\jmath^c})
       -2d\log|\jmath(h_{\rm out})|
       -d\log|\jmath(\overline s s)|\\
 &+k\log|\jmath(\overline\chi\chi)|\le2e_\ell.
 \end{split}                                                \tag{21.7}
\]
If the source supplies one uniform \(\beta_\ell\), its first
line contains \(2d r_O\beta_\ell\). The determinant
\(\mathcal D_\vartheta\) still includes the actual physical
\(q_+,q_-\), both original amplitude determinants, and
\(\Delta\). The exponent \(k\) is the original complement
count. The alternative actual pairing allowances of §20.4 remain
separate; first-table class cancellation does not erase them.

### 21.3. What the literal theta recovery commutes with

For the actual finite theta module, retain the exact identity
\[
             h_\Theta S_fE_\ell=|T|\,\ell(f)I.             \tag{21.8}
\]
Its pushforward through any actual complex linear kernel or period
map \(\mathcal F\) is
\[
 h_\Theta\mathcal F S_fE_\ell
                         =|T|\,\ell(f)\mathcal F.          \tag{21.9}
\]
This applies pointwise to the actual modular kernels in
`theta_pointForm`, and then to finite class sums and the period
functionals in `inner_adjoint_comparisonForm`. In a raw-kernel
convention where the map is conjugate linear, conjugate the whole
identity, including \(\ell(f)\); do not drop that conjugation.
`Space.VacuumExpansion.sum_eq` is the literal source version with
its own finite index and natural multiplier. All its factors,
and the factorial, gauge and bad-prime clearings of §§4 and 10,
remain part of the recovery scalar.

Here is the precise integral consequence. Whenever the actual
admissible input lattice \(\Lambda\) has cleared integral maps
\(E,C\) with \(CE=s_{\rm rec}I\) and \(s_{\rm rec}\ne0\), the pushforward gives
\[
 s_{\rm rec}\mathcal F(\Lambda)
   \subseteq\mathcal F(C\mathcal O^T)
   \subseteq\mathcal F(\Lambda).                         \tag{21.10}
\]
Intersecting all three terms with any fixed qualified complex
subspace preserves these inclusions. On a rank-\(d\) image
lattice this bounds the relative recovery index by the scalar
bill \(d\,v(s_{\rm rec})\). It is a useful bound on the
**same image lattice**; it does not replace that lattice by the
saturated output lattice or its metric dual. When moving from
kernel functions to the fixed level-form space, admissibility
and preservation of that level must also hold for the translated
inputs; a pointwise theta identity alone does not assert them.

For the proposed second table, the concrete input is
\(K_0E_0^{-1}\). A recovery acting on this actual table space
would give the exact composition
\[
 \mathrm{gl}_\vartheta C E K_0E_0^{-1}
                     =s_{\rm rec}Q_\vartheta(1).           \tag{21.11}
\]
To use its scalar in (21.6), one must prove that the **output**
on the left is integral at the required places. This is exactly
(21.5) with \(s=s_{\rm rec}\), and permits cancellations
inside the composition. The existing finite theta recovery does
not assert that equality with integral output on the particular
table \(K_0E_0^{-1}\). In the literal source, `Data.Tables`
contains the Weyl-valued class tables used by `comparisonForm`,
and `inner_adjoint_comparisonForm` reads their global periods.
The prescribed rank-twelve indicator recovery reconstructs its
finite Weil datum. Neither `theta_pointForm` nor that left
recovery identifies the resulting integral image with the dual
of this particular saturated cut.

Equivalently, a sufficient actual statement is an integral,
qualified synthesis \(R_\vartheta\) with
\(Z^*R_\vartheta=s_{\rm rec}I_d\). The complete point/Fock
table proves such a right recovery, with the output hook, for
the unrestricted **first** tests. Giving it the second-test
qualification is the additional step; the point forms are not
automatically orthogonal to the required Hecke-kernel complement.
The paired selection theorem preserves an existing qualification
and an existing content bound, but does not create this right
recovery.

For a common integral second-table construction, the remaining
estimate is therefore (21.5). It is not necessary for every direct
paired determinant route, as the following alternative shows.

### 21.4. Swapping the projected dual lattices removes the saturated Gram

Write \(G=G_\vartheta^{\rm sat}\), \(g=\det G\),
\(h=h_{\rm out}\), and \(Z^\#=ZG^{-1}\). The first-table
construction has the additional exact consequence that the
columns of \(hZ^\#\) are projections of actual all-place
integral first tests. Indeed, semilocal saturation supplies an
integral matrix \(W\) with
\(\mathcal O_Z^*W=I_d\). Thus
\[
           P_L(FW)=ZG^{-1}Z^*FW=hZ^\#.                    \tag{21.12}
\]
This uses only integral combinations of the existing point/Fock
tests. It neither says that \(hZ^\#\) itself is integral nor
adds a second-test qualification to those first tests. In
contrast, the columns of \(Z\) are integral and qualified
because they lie in \(L\).

At the paired places \(\jmath,\jmath^c\), use the following
different ordered target bases on the two **already existing**
anchored sectors:
\[
       \Xi_\jmath=\operatorname{diag}(hZ^\#,Z),
       \qquad
       \Xi_{\jmath^c}=\operatorname{diag}(Z,hZ^\#).
                                                               \tag{21.13}
\]
Their cross Gram matrix is exactly
\[
                    \Xi_{\jmath^c}^*\Xi_\jmath
                                      =hI_{2d}.            \tag{21.14}
\]
Let the corresponding lattices consist of combinations with
coefficients integral at their respective places. Conjugation
of a coefficient integral at \(\jmath^c\) is integral at
\(\jmath\), so (21.14) proves the required paired inner-product
integrality. There is no class-order or denominator-parameter
allowance in this particular cross pairing. One can choose an
orientation for every two-element orbit of
\(\jmath\mapsto\jmath^c\) and swap the targets on its other
member. The orbits have no fixed point, since a field embedding
cannot identify \(\sqrt{-1}\) with its negative.

This is an actual construction of the abstract paired lattices
used in the direct determinant proof. They contain projected
first tests, so it is **not** an assertion that both targets
are lattices of integral output forms. It does not establish
the stronger production `Data.IndexLe` on the retained columns.

Let \(\mathcal P_\vartheta\) be the full coordinate matrix
in (20.5). The recovery matrices, in column convention, are
\[
 \begin{split}
 R_\jmath&=\mathcal P_\vartheta^{-1}
                          \operatorname{diag}(hG^{-1},I_d),\\
 R_{\jmath^c}&=\mathcal P_\vartheta^{-1}
                          \operatorname{diag}(I_d,hG^{-1}).
 \end{split}                                                \tag{21.15}
\]
The source row convention uses their transposes. Both determinants
are
\[
 (q_+q_-)^{-d/2}
 {\overline{\det C_\vartheta}\over\det C_\vartheta}
 {h^d\over\Delta a_Ma_\vartheta}.
\]
In particular, \(g\) has canceled already in each complex
determinant. The phase cancels between the paired places, giving
\[
 \boxed{\quad
 |\jmath(\det R_\jmath)|\,
 |\jmath^c(\det R_{\jmath^c})|
       =\left|\jmath\!\left({h^{2d}\over
                                  \mathcal D_\vartheta}\right)\right|.
 \quad}                                                       \tag{21.16}
\]
Arbitrary complex recovery matrices are allowed in the direct
determinant argument. As in §20.4, its proof needs the product of
the two recovery determinant bounds; (21.16) does not purport to
give the stronger individual uniform `IndexLe` bounds.

Consequently the exact remaining sufficient local condition for
this route is now
\[
 \boxed{\quad
 \log\left|\jmath\!\left(
      {\mathcal D_\vartheta(\overline\chi\chi)^k\over h^{2d}}
                          \right)\right|\le2e_\ell.
 \quad}                                                       \tag{21.17}
\]
The old complement exponent \(k\), physical scalars, full
amplitude determinants and anchor determinant remain visible.
The hook contributes \(-2d\log|\jmath(h)|\), with its
actual output weight. For one fixed positive integer hook its
sum over finite primes is \(2d\log h\); no such simplification
is asserted across a varying family of output hooks. The
required bound \(\sum_{\ell\in U}e_\ell\le\delta\) for every
finite \(U\subset\mathbb N\), with the original budget, is not
proved here. In particular, negative credits at unrelated primes do
not reduce that uniform allowance. No source reciprocal scalar has
been assigned to a physical gain, and no new gain follows merely
from choosing dual lattices.

This removes the saturated-output discriminant and the need for
the second-table primitive-image assertion from this particular
direct paired construction. The remaining question is the
explicit signed allowance (21.17) with the actual source scalar
and original population. It is narrower than an unpriced inverse
period matrix or a required ambient isometry. All old blocks,
pivots, unserved factors and rank-zero scalar factors remain in
the complete certificate. The source-backed all-real scalar
result of §19 remains unchanged.

## 22. Exact native finite allowance and its surviving unsigned main

This paper calculation improves §21.4: the generic paired-lattice
contract allows reciprocal normalization that removes the output hook.
For the original two sectors, the concrete native scalar allowance then
works for both the capacity fit and the gain fit. The latter retains a
precisely measured unsigned baseline. Canceling that baseline has an
exact denominator cost, rather than an unspecified inverse-Gram cost.
The separate `SourcePairedOneDeterminant.one_determinant_paired`
is now formally verified at `b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`,
source blob `2ea835e1aadbf6e584dcb79d57df9d8a4fc2536b`: fresh
warnings-fatal compilation, a 40058-declaration type-and-body audit with
only the three standard axioms, and independent kernel replay all passed.
The [source proof receipt](SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129.md)
records the complete successful run. This section's physical instantiation
remains a paper proof and does not acquire a source-map identification from
the verified generic determinant theorem.

### 22.1. Reciprocal normalization and the literal determinant theorem

With the notation of §21.4, take instead
\[
 \widehat\Xi_\jmath=\operatorname{diag}(hZ^\#,h^{-1}Z),\qquad
 \widehat\Xi_{\jmath^c}=\operatorname{diag}(h^{-1}Z,hZ^\#).
\]
Their cross Gram is \(I_{2d}\), and their two target-coordinate
determinants are both \((\det G)^{-1}\). Hence
\[
 |\jmath\det\widehat R_\jmath|\,
 |\jmath^c\det\widehat R_{\jmath^c}|
                    =|\jmath(\mathcal D_\vartheta^{-1})|.   \tag{22.1}
\]
The hook has canceled. The scaled primal target need not be integral
as an output form, but the exact cross pairing proves the hypothesis
on the paired sets in `one_determinant`. That hypothesis does not
require these sets to be `integralForms`. Actual rows, maps, ranks,
baseline Gram and complementary exponent have not been rescaled.

For positive completed rank \(N=2d\), the paired determinant bound
can even be converted to the literal individual bounds. If the two
nonzero recovery determinants are \(d_\jmath,d_{\jmath^c}\), choose
\[
 a^{2N}={\overline{d_{\jmath^c}}\chi^k\over
                      d_\jmath(\overline\chi)^k}.
\]
Scale the first target basis by \(a\), the conjugate target by
\(\overline a^{-1}\). The cross Gram stays \(I_N\). The two
determinant norms, divided by their respective \(|\jmath\chi|^k\),
both become the square root of the original normalized paired product.
They therefore each exceed \(e^{-e_p}\) when that product exceeds
\(e^{-2e_p}\). Choose this coherently on each conjugation orbit as
in §21.4. The theorem permits its paired sets to depend on the place;
no new scalar-height or physical norm cost is introduced. This does
not produce an integral retained `Data.IndexLe` matrix.

### 22.2. Preserve the full finite-subset allowance

The requirement remains
\[
       \forall U\subset\mathbb N\text{ finite},\qquad
                       \sum_{p\in U}e_p\le\delta.           \tag{22.2}
\]
It is stronger than an eventual bound on signed prime-prefix sums in
the definition of `HeightLe`. For a nonzero rational \(S\), if the
local condition is \(\log|S|_p\le e_p\), the sharp allowance in
(22.2) is \(\log\operatorname{den}(S)\). Indeed its positive local
parts are \(v_p(\operatorname{den}S)\log p\); choose \(U\) to be
the denominator support for necessity, and those nonnegative local
parts for sufficiency. Negative terms at other primes do not pay this
finite-subset budget. This is the same exact valuation arithmetic as
`NativeWheelFitProjector.sharp_joint_total`, with no new signed estimate.

### 22.3. Both native fits have the original full-recombination allowance

Consider one existing block with \(d=r+1\) layers, two original star
families of total retained rank \(n=2r\), and its two complementary
anchors, so \(k=2\). Use restored product frames: their determinants
are \(P_M=\prod_i p_i^{m_i}\), \(P_D=\prod_i p_i^{\beta_i}\),
where \(m_i=\max(\alpha_i,\beta_i)\). The star columns are unchanged.
The restored anchors have their actual scales \(M_0,D_0\), and their
baseline norm costs are retained as in the positive-twist note.

Take the actual common positive physical Gram scalar
\(Q=\rho A_{\rm wheel}^2/F>0\) on these two sectors. This is the
fixed nominal coefficient metric, not an arbitrary complex mixed test
reading. Any class multiplier present in that metric stays in \(Q\).
Write \(\Delta=\det(J^*J)\), \(\nu_p=v_p(Q)\), and choose
\[
 \chi_{\rm native}=Q^{-1/2},\qquad
 \operatorname{HeightLe}(-\log Q,|\chi_{\rm native}|^{-2}).
                                                               \tag{22.3}
\]
The height statement is exact: its family is the constant \(Q\),
with common witness \(Q^{-1}\). The original native scalar allowance
for the \(2r\) retained directions is
\[
 e_{Q,p}=r(-\nu_p)_+\log p,\qquad
                 \delta_Q=r\log\operatorname{den}(Q).      \tag{22.4}
\]
Set \(e_{Q,p}=0\) at nonprimes; every finite subset satisfies (22.2).

For the capacity fit, \(t_i=p_i^{\alpha_i}u_i^{\beta_i-\alpha_i}\)
is integral at every embedding by the existing capacity lemma. For
the gain fit, put \(s_i=p_i^{\beta_i-\alpha_i}v_i^{\alpha_i}\),
where \(v_i\) is the actual monic-integral quartic root of the
positive-twist note, chosen to be a unit at the selected place. Then
\[
 M_i s_i=p_i^{m_i+\beta_i-\alpha_i}v_i^{\alpha_i}
                       \quad\text{is algebraically integral}. \tag{22.5}
\]
The displayed exponent is nonnegative. Thus in **both** cases the
full amplitude product \(P_M P_s\) is integral at every embedding,
even when an individual gain-fit star has a pole. The full Gram is
\[
 \mathcal D_\vartheta=Q^{2d}\Delta^2
                     \overline{P_M P_s}(P_M P_s).
\]
Using \(k=2\) and (22.3), its paired local deficit is at most
\(2r(-\nu_p)_+\log p=2e_{Q,p}\). Equation (22.1) and the
literal balancing construction therefore give the forward determinant
inequality with exactly \(\delta_Q\), \(n=2r\), and \(k=2\).
No extra separate pole-index allowance is needed for this full
recombination into the constructed paired sets. This is a positive
finite-budget result; it does not assert production `Data.IndexLe`.

### 22.4. The baseline and the reciprocal reading must be kept together

The unchanged completed baseline determinant is
\(Q^{2d}\Delta^2(P_M P_D)^2\). Its conjugates equal that same
positive rational number, so its exact logarithm supplies the
Archimedean hypothesis. The full forward allowance is consequently
\[
 2\log(P_M P_D)+2\log\Delta
                  +2r\log\operatorname{num}(Q).             \tag{22.6}
\]
For the gain fit, the relative squared determinant is
\(y_\iota=\prod_i(s_i/D_i)^2\). Its selected local readings give
the independently computed native bound
\(\operatorname{HeightLe}(-2\log P_E,y^{-1})\), where
\(P_E=\prod_i p_i^{\alpha_i}\). The product formula therefore yields
\[
 \log R\ge-\log P_M-\log\Delta
                     -r\log\operatorname{num}(Q),\qquad
                       R=P_D/P_E.                           \tag{22.7}
\]
The unsigned baseline is real and has not been canceled from (22.6).
For the capacity fit, the inverse height is instead exactly
\(-2\log R\); it is not the positive-profile reciprocal gain.
The source lift-volume reciprocal cannot replace either reading:
the metric-dual pair has canceled the source cross-twist volume,
leaving precisely \(|P_s/P_D|^2\).

### 22.5. The exact price of canceling the fixed unsigned sector

A common map by \(A_M^{-1}\) on the first sector removes \(P_M\)
from both completed determinants and preserves their physical relative
determinant. It changes the absolute determinant used by the theorem,
so its finite effect must be recomputed. Put \(\Gamma=Q^r\Delta\).
For the gain fit the smallest local valuation of \(P_s\) at its owner
prime is \(\delta_p=\beta_p-\alpha_p\), attained by the selected
unit root; the companion valuation is \(\beta_p+\alpha_p\).
At other primes these depth factors are units. Hence the exact
smallest nonnegative local allowance and its finite-subset total are
\[
 e_p^*=(-v_p\Gamma-\delta_p)_+\log p,
                  \delta^*=\log\operatorname{den}(\Gamma R).
                                                               \tag{22.8}
\]
Here \(\delta_p=0\) outside this block's labels. Before the common
normalization the sharp total was
\(\log\operatorname{den}(P_M\Gamma R)\le\delta_Q\). Their
difference is the exact integer cancellation identity
\[
 \log\operatorname{den}(\Gamma R)
 -\log\operatorname{den}(P_M\Gamma R)
            =\log\gcd(P_M,\operatorname{den}(\Gamma R)).    \tag{22.9}
\]
Thus the unsigned factor's finite credit is not silently retained
after its Archimedean contribution is removed. With the sharp
normalized allowance (22.8), the forward height is exactly
\[
 2\log P_D+2\log\Gamma+2\log\operatorname{den}(\Gamma R)
            =2\log P_E+2\log\operatorname{num}(\Gamma R).   \tag{22.10}
\]
Combining this particular bound with the native inverse height gives
only \(\log\operatorname{num}(\Gamma R)\ge0\). This calculation
does not rule out a stronger arithmetic supplier. To use the original
\(\delta_Q\) after normalization, the concrete additional estimate
would be \(\log\operatorname{den}(\Gamma R)\le\delta_Q\);
the current identities do not establish it for the calibrated family.

### 22.6. The complete population and the source arithmetic distinction

For the actual block population, multiply \(\Gamma_b R_b\) before
taking its denominator. The sharp joint allowance is
\(\log\operatorname{den}(\prod_b\Gamma_bR_b)\), retaining all
same-prime cross-block credits, whereas the original available scalar
allowance is \(\sum_b r_b\log\operatorname{den}(Q_b)\).
The unnormalized product \(\prod_bP_{M,b}R_b\) is integral, so
the full finite-budget result survives this joint treatment. For a
nonempty matrix block population, a common complement scalar can be
chosen with
\(\chi^k=\prod_b Q_b^{-1}\), \(k=2\#\{b\}\); its exact height
contribution is \(-2\sum_b\log Q_b\), as above. No original
incidence multiplicity is changed. Restored pivots keep their measured
norm costs. Where a rank-zero factor or an unserved prime was recorded
as a scalar outside the matrix, keep that scalar and its original
reading separately; this argument inserts no anchor or partner row to
represent it. The complete certificate still includes all of them.

The source scalar is instead \(c(\theta_\iota)/c(1)\) from
`Data.crude_rows`; `CostsSquares` supplies inverse-square height
\(4m^2t x^{999}\). Neither this scalar nor `Data.IndexLe` has been
identified with (22.3)--(22.4). Retaining the unnormalized repaired
comparison \(X_0\) would preserve its source \(\gamma_\vartheta\)
factor, but an actual integral normalization \(X_0W\) still has
\(\det(Z^*X_0W)=\gamma_\vartheta^d\det W/\overline{\det C_\vartheta}\).
The short-form `IndexDvd.sup` supplier controls its own constructed
image; it supplies no current equality with this comparison-output
preimage. A priced joint inclusion there could improve the result.

The exact source square is worth separating from this proposed inclusion.
`Data.seesaw` and `Data.iota_goodProjTranslate_apply` identify
\(\Theta_\vartheta(q\,\mathrm{projectedPoincare}_s\phi)\) with
\(q\) times the finite good-projection translate of the same
\(B_{\mu,\vartheta}^{\Psi_\vartheta}\phi\).
`Data.goodProjTranslate_mem_integralForms` and the verified
`SourceShortFormIntegralSpan.short_forms_integral_span` transport its
actual pre-normalization divisibility through the integer span. Here
\(\Theta\) is the full chain on rows on \(Y_0\). In contrast,
`Data.exists_comparison_forms` gives \(u_\vartheta^*gl_\vartheta
=\gamma_\vartheta A\) for a single lift from good forms on \(W_j\).
`IsTriangle.inner_weightedChain_eq` and
`Data.volume_iota_eq_prod_liftVolume` connect their Gram determinants;
they do not supply a lattice-preserving map between these two images.

Even granting a lattice-preserving transfer of the short frame, the
projected joint inclusion has an exact remaining equation. For the
joint full-column-rank cut write \(B_\vartheta=u_\vartheta Y\),
\(M_\vartheta=B_\vartheta^*B_\vartheta\), and
\(B_\vartheta^*X_{0,\vartheta}=\boldsymbol\Gamma_\vartheta\),
where \(\boldsymbol\Gamma_\vartheta=\operatorname{diag}
(\gamma_{\vartheta,b}I_{d_b})\) is the comparison-scalar matrix,
distinct from the native scalar \(\Gamma\) in (22.8). For square
coefficient matrices \(W,F\) of this same rank,
\[
 X_{0,\vartheta}W-B_\vartheta F
       \in\operatorname{range}(B_\vartheta)^\perp
 \quad\Longleftrightarrow\quad
 \boldsymbol\Gamma_\vartheta W=M_\vartheta F.               \tag{22.11}
\]
Membership on the left is columnwise. Under these equivalent conditions,
\[
 \det\boldsymbol\Gamma_\vartheta\det W
                  =\det M_\vartheta\det F.
\]
This determinant identity is
used before taking valuations: \(W,F\) may mix blocks, and off-cut
components and all same-prime cancellations are allowed. Choosing
\(F\) in the transferred short module and solving for \(W\)
absorbs the apparent comparison-scalar gain into
\(\det M_\vartheta\det F\). To use this supplier while keeping
the unnormalized comparison, one needs a joint controlled-index
inclusion of the columns of
\(F=M_\vartheta^{-1}\boldsymbol\Gamma_\vartheta W\), in the
transferred frame's coordinates, in the actual short module at the
original native cost. The source square does not establish this inclusion
or its fitted native amplitude reading. Actual output integrality of
\(X_{0,\vartheta}W\) remains necessary when invoking the source's
qualified-test bound; projected matching alone does not supply it.

No source reciprocal gain is imported after canceling its volume.
The source-backed complete scalar estimate in §19 is separate and
remains established; it was not used in the native calculation above.

### 22.7. Two different original rational metric prices

The same construction permits the two original positive rational Gram
scalars \(q_+,q_-\) of §20. Keep \(d=r+1\), retained rank
\(n=2r\), and the original complement exponent \(k=2\). Put
\(a=q_+q_->0\), and choose
\[
 \chi=a^{-1/4},\quad g=-\tfrac12\log a,\quad
 e_{0,p}=\tfrac r2\bigl((-v_pq_+)_++(-v_pq_-)_+\bigr)\log p,
 \quad\delta_0=\tfrac r2\bigl(\log\operatorname{den}q_+
                          +\log\operatorname{den}q_-\bigr).
                                                               \tag{22.12}
\]
The constant family \(|\chi|^{-2}=\sqrt a\) has HeightLe \(g\):
use the common witness \(a^{-1/2}\), whose every complex conjugate
has modulus \(a^{-1/2}\), and zero local errors. Set \(e_{0,p}=0\)
at nonprimes; (22.2) holds with \(\delta_0\). For either native fit,
\[
 \mathcal D_\vartheta=a^d\Delta^2|P_MP_s|^2,\qquad
 \mathcal D_\vartheta(\bar\chi\chi)^k
                         =a^r\Delta^2|P_MP_s|^2.             \tag{22.13}
\]
The all-embedding integrality of \(P_MP_s\) pays its local deficit
within \(2e_{0,p}\). Thus the exact forward allowance is
\[
 2\log(P_MP_D)+2\log\Delta
        +r\bigl(\log\operatorname{num}q_+
                          +\log\operatorname{num}q_-\bigr). \tag{22.14}
\]
After canceling the fixed \(P_M\), set the positive rational number
\(S=a^r\Delta^2R^2\). For the gain fit the sharp normalized
allowance is \(e_p^*=\tfrac12(-v_pS)_+\log p\), hence
\(\delta^*=\tfrac12\log\operatorname{den}S\). Reusing the original
allowance would require \(\tfrac12\log\operatorname{den}S\le\delta_0\).
With the sharp allowance, the forward bound is exactly
\(2\log P_E+\log\operatorname{num}S\), so the same reciprocal
reading yields only \(\log\operatorname{num}S\ge0\).
For the full population, multiply all \(S_b\) before taking the
half-log denominator, retaining same-prime credits; the original
allowance is \(\sum_b\delta_{0,b}\). When blocks are nonempty, choose
the common positive scalar with \(\chi^k=(\prod_b a_b)^{-1/2}\)
and the original \(k=2\#\{b\}\); its height contribution is
\(kg=-\sum_b\log a_b\). Rank-zero and other outside scalar factors
stay in their original ledger. This extends only the fixed original
rational metric prices; it makes no arbitrary complex tested-reading
identification and supplies no new source/native map equality.
