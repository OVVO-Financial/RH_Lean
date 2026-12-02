# Ramanujan-Petersson: what transfers to the native comparison

Date: 2026-11-30. Scope: existing #1216 only.

Status: primary-source audit and paper deductions. This note adds no Lean
declaration or conditional completion endpoint. The original physical Hasse
attachment remains open. The separately hosted-verified source-derived
Chebyshev, actual prime-Li and floor-Li return remains established at code
commit `ecec9ebdae7e050dbdf556232de3dd617cdff981`; see the
[Chebyshev return and receipt](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md).

## 1. The useful conclusion

The user supplied [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson).
The inspected pin is `dd91d581966c5c49e9b1221afe2530e326718dba`.
Its proof source supplies a concrete example of transferring an arithmetic
bound through a common trace identity, without constructing an isometry
between two entire ambient spaces. It supplies that identity for its own
modular and elliptic-curve families. It does not identify our original
retained physical Hasse family with those objects.

The relevant extraction is the common arithmetic sum, its complete
power-trace comparison, and its control of multiplicities and correction
terms. The terminal good-prime coefficient bound cannot be applied to an
arbitrary matrix merely because it has arithmetic entries or a Hasse name.

In particular, two different notions of Hasse occur here. Our physical
prime-exponent Hasse decoder uses binomial coefficient/jet operations.
The external elliptic Hasse theorem bounds Frobenius on an actual elliptic
curve over a finite field. A comparison between the associated objects
requires a proof.

## 2. What the external source actually proves

The Mathlib-only [challenge](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/Challenge/Basic.lean)
states the good-prime bound

\[
 |a_p(f)|\le 2p^{(k-1)/2},\qquad p\nmid N,
\]

for normalized holomorphic cuspidal Hecke eigenforms of integer weight
`k >= 2`, positive level, and arbitrary nebentypus. The structure named
`HolomorphicNewform` does not require primitivity. Its fields are the cusp
form, character law, normalization and good-prime Hecke eigenrelations.
The two intended challenge proofs contain deliberate `sorry` placeholders;
[Solution/Basic.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/Solution/Basic.lean)
imports the actual theorem files instead.

The following are substantive producers in the inspected source.

| Source | Produced mathematical object or comparison |
|---|---|
| [Gamma0/Modular/Level/Eigen.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Modular/Level/Eigen.lean), `exists_eigen_opV` | Sends an actual nonzero cusp form to the quotient class of its period-polynomial family in `VMod N w`; proves nonzero using `eichFam_not_coboundary` and proves the Hecke and diamond eigenrelations. |
| [Gamma0/Modular/Level/HeckeModule.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Modular/Level/HeckeModule.lean), `exists_heckeModule` | Chooses the concrete quotient module and its actual operators, then proves the recurrence trace and boundary estimate. |
| [Gamma0/Modular/ModularSide.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Modular/ModularSide.lean), `modular_side` | Compares the Hecke recurrence trace with an actual weighted elliptic-curve count by the Deuring calculation. |
| [Gamma0/Geometric/Core.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Geometric/Core.lean), `exists_multisets_family` | Constructs the elliptic representation, normalized symmetric power, finite etale level cover and its permutation representation, their tensor product, and compactly supported cohomology. |
| [Gamma0/Geometric/GeometricSide.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Geometric/GeometricSide.lean), `geometric_side` | Evaluates the same curve count as a difference of Frobenius power sums; its error constants are chosen to be zero. |
| [Gamma0/Analysis/PowerSumPoly.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Analysis/PowerSumPoly.lean), `norm_le_of_powerSum_poly` | Converts the complete power-sum comparison, with positive multiset multiplicities and a polynomial error factor, into a bound on every participating root. |
| [Nebentypus/TraceProjector.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Nebentypus/TraceProjector.lean), `characterProjector_trace` | Computes a commuting operator's trace on its actual character subspace from weighted full-space traces. |

For example, fix the external prime `p`, level `N` and even weight `k`.
Write `r = p^((k-1)/2)` and

\[
 S_m=\frac{\operatorname{ellSumLevel}
       (\mathbf F_{p^m},N,\operatorname{symTr}(k,p^m))}
             {(p^m-1)p^{3m}}.
\]

The modular producer bounds

\[
 \left|\operatorname{tr}(\operatorname{heckeSeq}_m)
      +2S_m-2\sum_{\gamma\in\mathrm{bigMain}}\gamma^m\right|
       \le C(m+1)^d r^m.
\]

The geometric producer gives the exact identity

\[
 S_m=\sum_{\lambda\in L}\lambda^m
             -\sum_{\mu\in M}\mu^m,
 \qquad |\mu|\le r,\qquad \mathrm{bigMain}\le L.
\]

The [assembly](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Gamma0/Assembly/Main.lean)
cancels this same `S_m`, including its normalization, and cancels the
identified `bigMain` submultiset. The Hecke trace is the power sum of a
multiset containing the desired two roots. All remaining terms on the
unbounded side have positive multiplicities. These facts allow the
power-sum lemma to apply. The character-sensitive argument additionally
keeps character phases, both weight parities, level raising and the
weight-two main term; see
[Nebentypus/FixedLevel.lean](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/RamanujanPetersson/Nebentypus/FixedLevel.lean).

## 3. Why the power-sum method is enough without an ambient isometry

Here is the mathematical mechanism of the cited source lemma. Let `L,M`
be fixed finite multisets, let `r >= 0`, and suppose for every integer
`m >= 1` that

\[
 \sum_{\lambda\in L}\lambda^m
   =\sum_{\mu\in M}\mu^m+R_m,
 \quad |\mu|\le r,
 \quad |R_m|\le C(m+1)^d r^m.                         \tag{3.1}
\]

Then every `lambda` in `L` has modulus at most `r`. For a proof, suppose
the largest modulus is `s > r`, divide (3.1) by `s^m`, and separate the
roots of modulus `s`. The remaining terms tend to zero exponentially,
even after the polynomial factor. If `w_0` is one of the normalized
unit-modulus roots, multiply the normalized power sum by
`conj(w_0)^m` and take Cesaro averages. Finite geometric sums show the
limit is the positive multiplicity of `w_0`. Exponential decay makes
the same limit zero, a contradiction.

For a fixed native scale, `C` and `d` could depend on that scale; they
must be finite and independent of `m`. Thus their size does not cause a
condition-number loss in the root bound. This observation does not
permit replacing all powers by one trace, changing the multisets with
the power, using signed multiplicities on the protected side, or
putting an exponential-in-`m` loss into `C`.

A separate elementary deduction applies directly to a physical Gram
comparison. Keep the original retained rank `n`, and let

\[
 G_0=B_0^*B_0>0,\quad G_\theta=B_\theta^*B_\theta>0,
 \quad A=G_0^{-1}G_\theta.
\]

If an injective complex-linear map `E` satisfies `EA=TE` and every
eigenvalue of `T` has modulus at most `r`, then

\[
 G_\theta\le rG_0,\qquad
 \frac{\det G_\theta}{\det G_0}\le r^n.             \tag{3.2}
\]

Indeed, `A` is similar to the positive Hermitian matrix
`G_0^(-1/2) G_theta G_0^(-1/2)`. Injectivity transfers each eigenvalue
of `A` into the spectrum of `T`. The spectral theorem bounds that
positive matrix by `rI`, proving both statements in (3.2).
No isometry of `E` and no bound on its condition number is needed.
Likewise, a genuine comparison of all power traces of `A` with bounded
spectral multisets can prove its spectral bound by (3.1).

This is an Archimedean argument on unchanged native rows. If `E` is
used only to prove (3.2), its integrality is unnecessary. If a proposed
transport uses `E` to import a finite-place estimate, changes the
retained lattice or changes the projection, those separate arithmetic
costs still require proof. An Archimedean spectrum estimate alone is
not `HeightLe`. The determinant exponent is the actual rank, and the
required statement must hold at all of the original conjugates.
This means proving the comparison in each required conjugate
realization; an arbitrary field embedding must not be assumed to
commute with the complex adjoint.
No actual `E`, `T`, or native power-trace supplier for (3.2) is claimed
in this note.

## 4. An exact test on the existing Li-fan population

This calculation distinguishes useful trace transfer from merely
adding another local spectral bound. It preserves every original site.

Let `R >= 2`,

\[
 I_R=\{4,5,\ldots,R^2-1\},\qquad
 \eta(n)=\texttt{vfMidFloorLiPrimitiveMismatch}\ n.
\]

The existing
[signed population file](VF_MID_FLOOR_LI_SIGNED_POPULATION_BALANCE.lean)
proves `eta(n)` belongs to `{-1,0,1}` on these sites and telescopes its
sum. An event at the integer `a` is recorded at `n=a-1`.
Let `P,N,Z` count the three values and let `D_R` be the diagonal matrix
with diagonal `eta`, on the full space indexed by `I_R`.
Direct diagonal calculation gives

\[
 \|D_R\|_2\le1,\qquad
 \det(tI-D_R)=t^Z(t-1)^P(t+1)^N,
\]

\[
 \det(I+zD_R)=(1+z)^P(1-z)^N=H_R(z),
\]

\[
 \operatorname{tr}D_R=P-N=E_R-E_2,
 \quad E_R=\pi(R^2)-\lfloor\operatorname{Li}_2(R^2)\rfloor.
\]

The same first-coefficient identity is the content of
[`NativeLiFanTensor.actualTensor_one`](NativeLiFanTensor.lean).
For every `m >= 1`, `tr(D_R^(2m))=P+N`; for every `m >= 0`,
`tr(D_R^(2m+1))=P-N`. At `R=2` the matrix has dimension zero, its
determinant is one and its traces are zero. Zero sites contribute
factors one to `det(I+zD_R)` but remain in the original matrix.

Thus the entire actual Li-fan spectrum already lies in `{-1,0,1}`
unconditionally. This gives only `|P-N| <= P+N`. It does not produce
the target `|E_R| <= C R log R`; arbitrary multiplicity imbalances obey
the same radius bound. The complete-family trace comparison, rather
than the radius bound by itself, is the relevant external resource.

One can also form `W_R = outer(eta,1)` on these same sites. Then
`tr(W_R^m)=(P-N)^m` for `m >= 1`. This is a different operator, of rank
at most one. It is not similar to `D_R` in general. Transferring the
unit-radius bound to `W_R` would assume precisely an unproved new
operator comparison.

## 5. The existing rounded-source trace entry point

The native
[`NativeDelignePairedTransport.lean`](NativeDelignePairedTransport.lean)
contains the literal source below.

For the complete calibrated source, take `x > 0` and `N = floor(x)`
as a natural number, and retain every `i` in `Fin(N+1)`, including
the literal zero seat. With these choices,

\[
 f_{x,N}(i)=-\Lambda(i)\,\mathrm{residual}(i/x),
 \qquad i\in\mathrm{Fin}(N+1),
\]

and its rounded coefficients `v_i = floor(c f_(x,N)(i))`.
Set `a = sum_i v_i` and, on this same complete index set, set
`W = outer(v,1)`. The existing `outer_power_trace` gives immediately

\[
 \operatorname{tr}(W^m)=a^m\quad(m\ge1).
\]

The existing `nativeRounded_total` also gives, for `c > 0`,

\[
 0\le\sum_i f_{x,N}(i)-a/c\le (N+1)/c.               \tag{5.1}
\]

This is an explicit construction of a scalar trace carrier, not a
construction of the original retained determinant family. Its rank
is at most one, so it cannot replace that family's rank or its
complement exponent. It discards no source term or prime power.

The same file's `transport_pow` and `transport_power_trace` preserve
powers and traces with one fixed denominator `q`, given the displayed
two-sided paired-character relations. Its `affine_power_trace` is
also a proved generic algebraic lemma with explicit matrix and
zero-seat hypotheses. The file does not instantiate all those
hypotheses with the literal rounded source. Do not report that
unwritten composition as an already constructed native geometric
producer.

For the scalar carrier, the precise additional mathematical input that
would make the external power-sum theorem useful is a constructed
identity, for all `m >= 1`,

\[
 a^m+\sum_{\lambda\in L_x}\lambda^m
      =\sum_{\mu\in M_x}\mu^m+R_x(m),
 \quad |\mu|\le r_x,
 \quad |R_x(m)|\le C_x(m+1)^{d_x}r_x^m.              \tag{5.2}
\]

Here both multisets and `C_x,d_x,r_x` are fixed while `m` varies.
Positive multiplicity on the left protects the signal root `a`.
The conclusion is `|a| <= r_x`; (5.1) then pays the original rounding
error. The AxiomMath source constructs (5.2) for its Hecke recurrence
and elliptic-curve count. No inspected native declaration identifies
our calibrated source or this `W` with that count. This note records
the existing entry point and the missing producer; it introduces no
new assumed trace interface.

## 6. Projection: the complex identity and its exact arithmetic price

The external character projector is

\[
 P_\chi=\frac1{|G|}\sum_{g\in G}\chi(g)^{-1}D(g),
 \qquad G=(\mathbf Z/N\mathbf Z)^\times.
\]

If `A` commutes with every `D(g)`, the cited source proves

\[
 \operatorname{tr}(A|_{V_\chi})
    =\operatorname{tr}(AP_\chi)
    =\frac1{|G|}\sum_g\chi(g)^{-1}\operatorname{tr}(AD(g)).
                                                               \tag{6.1}
\]

This is a valid route to traces on an actual retained isotypic space;
an arbitrary retained subspace or a truncated population does not
supply the action and commutation hypotheses.

There is a precise finite-place statement, proved here by direct
lattice inclusion. Suppose a full lattice `L` over the integers of a
number field is preserved by every `D(g)`, and contains the character
values in its coefficient field. Character values at units are roots
of unity, hence integral units. Put `m=|G|` and
`L_chi=L intersect V_chi`. Since `P_chi` fixes `L_chi`, and `mP_chi`
is integral,

\[
 L_\chi\subseteq P_\chi L\subseteq m^{-1}L_\chi.     \tag{6.2}
\]

At a discrete finite place `v`, for retained rank `r_chi`,

\[
 \operatorname{length}_v(P_\chi L/L_\chi)
       \le r_\chi v(m).                              \tag{6.3}
\]

Indeed, (6.2) embeds that quotient in
`m^(-1)L_chi/L_chi`, whose local length is `r_chi v(m)`.
At places not dividing `m`, the two lattices agree. At places dividing
`m`, a proposed use of the source finite estimate must pay (6.3), or
prove a sharper inclusion, within the original allowance. The complex
trace identity (6.1) does not itself pay this cost. This calculation
also shows why an Archimedean-only comparison on unchanged native
rows can be preferable to transporting a finite lattice.

## 7. What remains on the original physical rows

Use the original full-column-rank retained family, not the rank-one
carrier from section 5. As in
[theta recovery, section 22.6](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md#226-the-complete-population-and-the-source-arithmetic-distinction),

\[
 B_\theta^*X_{0,\theta}=\boldsymbol\Gamma_\theta,
 \qquad G_\theta=B_\theta^*B_\theta.
\]

For square coefficient matrices `W,F` at this same rank,

\[
 P_{B_\theta}X_{0,\theta}W=B_\theta F
 \quad\Longleftrightarrow\quad
 \boldsymbol\Gamma_\theta W=G_\theta F.              \tag{7.1}
\]

The outstanding arithmetic issue in that route remains the actual
short-module inclusion and original index price for
`F = G_theta^(-1) boldGamma_theta W`, together with integrality of
`X_(0,theta) W` as a qualified output. The external repository does
not supply these identities for our `B_theta` merely through its
terminal modular-form theorem.

There are two concrete uses of its method at this point. A spectral
comparison on the actual positive relative Gram can prove the
Archimedean bound by section 3 without changing the native finite
lattice. Alternatively, a common-table determinant or power-trace
identity can compare the original determinant directly, with its
rank and full population intact. Either use must be derived from
the actual coefficient evaluations and measured lift. The complete
source, both conjugate pairings, fixed quadratic parameters,
complement dimension, finite losses and full windows remain those
of the [retained forward contract](NATIVE_RETAINED_FORWARD_HEIGHT_CONTRACT.md).

## 8. Verification evidence and limits

The external [lakefile](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/lakefile.lean)
and toolchain pin Lean `4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and Stacks
`c496df0d9beea9deaeabcea8492605f9a0a2313b`. The first two match our
isolated compact replay, but do not make this large extra dependency
an already checked part of our native proof.

The [comparator configuration](https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/Comparator/comparator.json)
names the two claimed statements and permits only `propext`,
`Quot.sound`, and `Classical.choice`. It sets `enable_nanoda=false`.
At inspection time, the exact-head public
[run 46298348895](https://github.com/AxiomMath/RamanujanPetersson/actions/runs/46298348895)
was cancelled while building dependencies. Its log contains no
observed Lean proof error. The earlier source-identical parent has
a failed run whose log was unavailable. Neither outcome supplies a
successful comparator receipt or a mathematical counterexample.
The workflow does not explicitly run the comparator; `Solution` is
not a default Lake target. A source scan of the production RP,
Solution and vendored TauCeti directories found no proof placeholders
or added axioms. This is not a transitive axiom audit of Stacks and
Mathlib. No local Lean was run, and no full external kernel replay
is claimed.

This assessment therefore neither certifies the entire external
development nor infers a mathematical error from inability to
translate it. It identifies the concrete comparison that its proof
text constructs and the additional identity needed on our actual
native data. It changes no production acceptance gate.
