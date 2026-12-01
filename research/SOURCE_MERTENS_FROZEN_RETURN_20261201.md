# Source Mertens return to the original frozen high residual

The new [SourceMertensFrozenReturn template](../scripts/alpoge_forward_height/SourceMertensFrozenReturn.lean.in)
contains proof bodies for two closed conclusions:
`RHLean.Analysis.SourceMertensFrozenReturn.mertensHalfGrowth` and
`RHLean.Analysis.SourceMertensFrozenReturn.frozenTopFarResidualEpsilon`.
They return the constructed arithmetic source estimate to the existing
Mertens and frozen/top/far statements. They do not assume either target.
The new bridge's production compilation is still pending in the verification
snapshot below; the passed source checks must not be read as its receipt.

## 1. From the arithmetic producer to every Mertens endpoint

The input is the closed
`SourceForwardHeightConstruction.forwardHeightComparison` in
[SourceForwardHeightConstruction](../scripts/alpoge_forward_height/SourceForwardHeightConstruction.lean.in).
It constructs the original forward comparison from actual source crude rows,
integral completion, retained index matrices, and `one_determinant`.
[ForwardHeightSpine](../scripts/alpoge_forward_height/ForwardHeightSpine.lean.in)
uses it with the reciprocal comparison on the same family. The common
`mainHeight` cancels, giving `star_inequality_of_forward` and then
`eventually_primeError_le_rpow_of_forward` for the source's weighted
nonsplit-prime remainder.

The private `ForwardHeightReturn.principal_ne_zero` in
[NativeForwardHeightCut](../scripts/alpoge_forward_height/NativeForwardHeightCut.lean.in)
turns that estimate into

\[
 \tfrac12<\Re\rho\quad\Longrightarrow\quad\zeta(\rho)\ne0.
\]

Its proof uses `exists_fixed_twist_detecting_native_zero` and the proved
source prime-error estimate. No terminal RH theorem supplies this exclusion.
The new bridge applies it to an actual nontrivial zero and its reflection
`nontrivialZero_one_sub`. The first application gives
\(\Re\rho\le1/2\); the second gives \(1-\Re\rho\le1/2\).
This supplies the literal `ZerosInSymmetricStrip (1 / 2)` predicate from
[MERTENS_EXPONENT_STRIP_MAP](MERTENS_EXPONENT_STRIP_MAP.lean).

The existing `MertensExponent.growthAtMost_of_strip` in
[MERTENS_CONVERSE_IDENTIFICATION](MERTENS_CONVERSE_IDENTIFICATION.lean)
then gives `mertensHalfGrowth`. This converse already constructs its smoothing
function, proves the interior reciprocal estimate and contour shift, and
unsmooths to the actual finite Möbius sum. Its endpoint identification is
`sharpReal_nat_eq_mertens`. The definitions in
[MERTENS_EXPONENT_ENVELOPES](MERTENS_EXPONENT_ENVELOPES.lean) make the
quantifiers explicit:

\[
 \forall\eta>0\;\exists C\ge0\;\forall N\ge1,\qquad
 \|M(N)\|\le C N^{1/2+\eta},
 \quad M(N)=\sum_{n\le N}\mu(n).
\]

This is an all-positive-integer envelope, including the finite initial range.
The constant precedes the endpoint choice. It does not assert an estimate
at the exact exponent \(1/2\).

## 2. The original signed source and strict high-prime cutoff

Keep \(X=R^2-1\), the actual `squareRootEndpoint R`. Write
\(A_R=\texttt{squareRootSmoothMass (R - 1)}\) and let \(T_R\) be the
original cofactor-first high transport. The definitions in
[TwoABPrimeDilation](../RHLean/Analysis/TwoABPrimeDilation.lean) keep
\(1\le c<R<q\), with \(q\) prime and \(cq\le X\).
The theorem `squareRootTransportPrimeFirst_eq_mertensTransform` in
[SquareRootMatchedTransport](../RHLean/Analysis/SquareRootMatchedTransport.lean)
identifies the same transport as

\[
 T_R=\sum_{\substack{R<q\le X\\q\text{ prime}}}
          M(\lfloor X/q\rfloor).
\]

The strict condition is **\(q>R\)**. The original identity remains
\(S_R=A_R-T_R=M(X)\). The new estimate is applied to this signed difference;
there is no separate bound on \(A_R\) or \(T_R\).

In [SquareRootMatchedDegreeOneRecovery](../RHLean/Analysis/SquareRootMatchedDegreeOneRecovery.lean),
`squareRootMatched_sub_positivePrimeTransform_eq_squarePrefixMertens`
identifies the corrected matched channel with
`squarePrefixMertens (R - 1)`. The theorem
`squareRootRecoveredMatchedTransport_eq_smooth_sub_transport` identifies
that same channel with \(A_R-T_R\). In particular, the ancestral positive
prime transform remains subtracted inside the recovered quantity. A bound
on the born-smooth matched channel alone is not substituted for this identity.

## 3. Return to the unchanged frozen/top/far statement

Let \(F_R=\texttt{lowWheelFrozenTopFarResidual R}\). Its definition in
[LowWheelCanonicalFrozenReduction](../RHLean/Proof/LowWheelCanonicalFrozenReduction.lean)
is the existing signed combination

\[
 F_R=\text{repeated terminal internal ledger}
      -\text{frozen cofactor top image}
      -\text{far upper-prime survivor mass}.
\]

The recovery module proves the exact relation

\[
 M(X)+F_R=M(R)-U_R-N_R+E_R
 \qquad(R\ge56),
\]

where \(U_R\) is the unique-parent ledger, \(N_R\) the near-prime transport,
and \(E_R\) the unique external term. Their existing bounds, together with
\(\|M(R)\|\le R\), give \((1+1+7+1)R=10R\). The exact declaration is
`norm_squareRootRecoveredMatchedTransport_add_frozenTopFar_le_ten_root`.
Thus the original signed high residual satisfies
\(\|M(X)+F_R\|\le10R\); it has not been replaced by an unsigned population.

For the requested \(\varepsilon>0\), the new proof chooses the Mertens
envelope at **\(\eta=\varepsilon/2\)**. Since \(1\le X\le R^2\),

\[
 \|M(X)\|\le C X^{1/2+\varepsilon/2}
       \le C R^{1+\varepsilon}.
\]

Only after preserving the exact signed recovery does the proof use the
triangle inequality:

\[
 \|F_R\|
 \le\|M(X)+F_R\|+\|M(X)\|
 \le10R+C R^{1+\varepsilon}
 \le(C+10)R^{1+\varepsilon}.
\]

This is precisely
`OrientedEpsilonBound.SquareRootFrozenTopFarResidualEpsilonBound` in
[SquareRootCanonicalOrientedEpsilonBound](../RHLean/Proof/SquareRootCanonicalOrientedEpsilonBound.lean):
every positive exponent loss, one nonnegative constant before all roots,
and every \(R\ge56\). Neither the cutoff nor the signed residual changes.

## 4. How the source earns the signed cancellation

Here \(m=m_{\rm src}\), \(d=\mathrm{rowDim}\), and \(k\) counts the source's
idle directions. Write \(R_{\rm src}\) for its arithmetic remainder,
distinct from the native frozen residual \(F_R\). The definitions
[Data.dirCost](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean)
and [Data.mainHeight](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean)
give

\[
 U=\sum_\sigma\bigl(\mathrm{jetSize}(w_0(\sigma))
       -\mathrm{primeSum}(w(\sigma),\sigma)\bigr),\qquad H=mkU,
 \quad \mathcal B=fa(\log b)^3,\quad L=(\log b)\mathcal B.
\]

These are actual factorial/period costs and weighted prime sums. Neither
the common height nor its budgets are assigned from the desired
primeError or \(F_R\) bound. Data.remainder is the sum over tops of
\(\mathrm{primeSum}(a,\tau)-\mathrm{mainAsk}\), where mainAsk is explicitly
defined using the factorial asymptotic, period constant, and mean weight.
Data.remainder_eq subsequently proves its relation to primeError; it
assumes no bound on that function. On the upper side, Data.heightPerRow_le uses
Stirling and the explicit
[Data.logLevelTarget](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean).
Data.short_forms then clears the actual divisibility gains by a rational
scalar, obtaining squared row norms at most \(\exp(H-mR_{\rm src}+L)\).

The decisive lower-side input is
[Data.heightLe_inv_ratio](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/HeckeValueHeight.lean):
each rank-one inverse Hecke-value ratio has height at most \(6B_0-U\),
where \(B_0=\mathcal B/(mk)\).
[Data.heightLe_norm_trivialLift_sq](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/Separation.lean)
supplies the negative jet-size term;
[Data.depth_indicator_jet](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/GluedFormTheta.lean)
supplies a common nonzero normalization and, at each prime and embedding,
an admissible coefficient with bounded excess divisibility.
Data.primeSum_eq_sum_localAsk converts
its local allowances into the matching prime sum. Thus the sign \(-U\)
is earned before the determinant comparison.
[exists_isFitFamily](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean)
constructs the twists and their denominator budgets.

[exists_comparison_forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean)
constructs a common surjection \(A\) with \(u_\theta^*g_\theta=\gamma_\theta A\),
including testedness, conjugate integrality, and norm bounds.
[Data.heightLe_liftVolume_ratio](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean)
transports the signed estimate through this common determinant at the
actual row rank.
[Data.volume_iota_eq_prod_liftVolume](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean)
then combines all \(m\) lifts. The shared table cancels its unknown
determinant; the independent coefficient theorem supplies the gain.

The retained rank comes from
[Data.ramifiedColumns_fill_rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean)
and [exists_few_translates](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean),
assembled as Data.enough_forms. The index comes
from actual integral recombination matrices:
[Data.exists_indexDvd_Bmu_divisible](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean)
and [Data.sum_allowedLoss_mul_log_le](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean)
give

\[
 n\ge(1-4/b^2)d,\qquad
 \delta\le5d\log(1+b^2)\mathcal B.
\]

Data.IndexLe requires, at every eligible finite place, an integral
recombination matrix with determinant norm at least \(\exp(-e_\ell)\),
and \(\sum_{\ell\in T}e_\ell\le\delta\) for every finite set \(T\).
This records denominator loss on the same retained family; the index
has not been removed by changing the lattice or discarding directions.

[SourceForwardHeightConstruction](../scripts/alpoge_forward_height/SourceForwardHeightConstruction.lean.in)
keeps those rows and index matrices, adds exactly \(d-n\) complementary
rows, pays their clearing and norm costs, and charges the retained index
twice. Its forward certificate and the independently proved reciprocal
certificate multiply to the constant family \(1\). The product formula in
[ForwardHeightSpine](../scripts/alpoge_forward_height/ForwardHeightSpine.lean.in),
Data.integral_forms_long_of_forward, therefore gives

\[
 d(H-3L)\le n(H-mR_{\rm src}+L)+2\delta.
\]

The proof does not identify \(n\) with \(d\). For
\(h=H-mR_{\rm src}+L\), Data.abs_mainHeight_add_remainder_le gives

\[
 d-n\le4d/b^2,\quad -h\le b^2x^{99},
 \qquad(d-n)(-h)\le4dx^{99}.
\]

Using \(nh=dh+(d-n)(-h)\), star_inequality_of_forward cancels the same
\(H\) and proves

\[
 mR_{\rm src}\le4L+4x^{99}
      +10\log(1+b^2)\mathcal B\le(\log b)^2\mathcal B.
\]

Finally,
[exists_data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean)
chooses \(m_{\rm src}\) as a power of two between \(\sqrt{x}\) and
\(2\sqrt{x}\), independently of the error. Its thick-place count and
Data.remainder_eq yield, after the separately proved analytic window step,

\[
 \frac{f(\log b)^5}{m_{\rm src}\#\mathrm{thick}}
 \le\frac{\varphi(N_0)(\log b)^6}{\sqrt{x}}.
\]

This is the source's square-root saving. The native \(F_R\) return still
uses the exact Mertens and signed-recovery identities above. This scoped
review of definitions and immediate suppliers found no circular assignment;
it is neither a compilation receipt nor a completed human mathematical
review of all upstream arguments.

## 5. Dependencies, pins, and verification snapshot

This is a source-derived return, not an independent arithmetic reconstruction
on physical Hasse or NNS rows. It asserts no identification of those rows,
their lattices, or their measured determinants with the source arithmetic
family. The template's exact-type and dependency-closure audits require the
constructed forward producer, the actual Mertens converse, and the existing
signed recovery. They forbid terminal RH suppliers and geometric placeholder
suppliers in the new roots' ancestry.

The upstream source remains pinned to
`72fead102f663d5c7a407964a13dc0cf9d977207`. Production pins remain unchanged:
Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and
PrimeNumberTheoremAnd `c39a751132c88b6e8080b74c74023fd95b3d8be0`.
The stager places the new template at
`RHLean/Analysis/AlpogeThin/SourceMertensFrozenReturn.lean` in its temporary
project and includes the existing Mertens-converse research closure.

At commit `f07b0674bc9c75760a2aa950ed6c3c4878654ab5`, the recorded status is:

| Hosted check | Observed result | Scope |
| --- | --- | --- |
| [Isolated 4.35 job 142944814909](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46731342308/job/142944814909) | Pending at this snapshot | Existing isolated source return; not a compilation receipt for the new Mertens/frozen bridge. |
| [Native source/#1205 job 142943221714](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46731342308/job/142943221714) | Passed | Existing native source and original complete-window handoff checks. |
| [Native spectral return job 142943222537](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46731342308/job/142943222537) | Passed | Native spectral return and original consumer on the separate 4.35 toolchain. |
| [Production 4.34 job 142943222070](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46731342308/job/142943222070) | **Mertens audit passed; frozen module still failed** | `mertensHalfGrowth` passed its 207,996-declaration dependency and standard-axiom audit. The frozen proof failed only at the order of the two addends in its final inequality, so the complete module and fresh check remain uncertified. |

These checks belong to [run 46731342308](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46731342308).
The earlier [production run at `4375660`](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46696810410/job/142818970945)
compiled all 14 Mertens-converse modules and the repaired `DepthVanishing`.
Its diagnostic was an obsolete `exact ψ.1.hom.map_one` after
simplification had already solved that side goal. The compatibility stager
now removes only that tactic, in one counted occurrence; the theorem
statement, imports, and remaining negative-range construction are unchanged.
The production port now compiles the repaired `NormalizationPullback`,
`OneVector`, and `SphericalAllRanks`, followed by the actual closed source
forward construction. The private alias and explicit `(10 : ℝ)` coefficient
corrections compiled. The resulting closed Mertens proof passed its exact-type,
dependency and axiom audit. The last frozen-bound inequality still selected an
addition lemma with the common term on the opposite side; it now uses
`add_le_add` with an explicit reflexive inequality for that common term. This
is the same addition operation already accepted earlier in the proof, and it
preserves the constant `C + 10`. The failed frozen elaboration produced
`sorryAx` in its diagnostic environment and the audit rejected it. Only the
Mertens root's audit passed in that run; the complete module, fresh checks and
full production terminal audit still await the next hosted result.
The three standard axioms in the previously passed isolated audit are `propext`,
`Classical.choice`, and `Quot.sound`. No local Lean execution was used for
this note. Production acceptance of the new bridge must follow its actual
hosted result, rather than the success of either preceding check.
