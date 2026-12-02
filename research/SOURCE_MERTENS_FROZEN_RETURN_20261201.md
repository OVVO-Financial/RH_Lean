# Source Mertens return to the original frozen high residual

The new [SourceMertensFrozenReturn template](../scripts/alpoge_forward_height/SourceMertensFrozenReturn.lean.in)
contains proof bodies for two closed conclusions:
`RHLean.Analysis.SourceMertensFrozenReturn.mertensHalfGrowth` and
`RHLean.Analysis.SourceMertensFrozenReturn.frozenTopFarResidualEpsilon`.
They return the constructed arithmetic source estimate to the existing
Mertens and frozen/top/far statements. They do not assume either target.
Both new conclusions have passed production compilation, their exact-type and
full dependency audits, and fresh Lean-kernel replay in the staged production
project. The full staged production root and terminal audit also passed. The
committed installation still requires its own exact-head completion gates.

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

At source-template commit `2de5ecadc34cad88f911a0f4137d09feb6685b9f`,
all four jobs in [run 46733720668](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46733720668)
completed successfully. The production job finished on December 1, 2026 at
22:27:57 UTC. Its actual checked results are:

| Hosted check | Observed result | Scope |
| --- | --- | --- |
| [Native source/#1205 job 142951762382](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46733720668/job/142951762382) | **Passed** | Native source and original complete-window handoff on production Lean 4.34.1. |
| [Production job 142951763194](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46733720668/job/142951763194) | **Passed** | Closed source producer and native entry; both new Mertens/frozen roots; warning-fatal direct check and fresh kernel replay of the new module; full production root; unchanged terminal audit; fresh replay of the terminal module. |
| [Native spectral return job 142951763530](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46733720668/job/142951763530) | **Passed** | Native spectral return and original consumer on the separate 4.35 toolchain. |
| [Isolated compact job 142953397604](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46733720668/job/142953397604) | **Passed** | Closed source construction, original native windows, native consequences, and isolated terminal audit on 4.35. This is separate reference evidence. |

The production proof/type closures recorded by the in-module audits are:

| Closed declaration | Kernel declarations traversed |
| --- | ---: |
| `SourceMertensFrozenReturn.mertensHalfGrowth` | 207,996 |
| `SourceMertensFrozenReturn.frozenTopFarResidualEpsilon` | 208,541 |
| `NativeSourceForwardCompletion.completeWindow` | 209,482 |
| `native_riemannHypothesis` | 209,632 |

The dedicated Mertens/frozen check emitted
`SOURCE_MERTENS_FROZEN_RETURN_CHECKED` after the fresh replay completed.
The full production build completed successfully with 11,598 Lake jobs.
The unchanged terminal audit scanned 863,206 imported kernel declarations
for external terminal suppliers and traversed 61,203 declarations in the
original #1205 conditional handoff. It emitted `NATIVE_RH_KERNEL_PASS` for
the literal closed root `native_riemannHypothesis`, with the actual closed
`NativeSourceForwardCompletion.completeWindow` supplier. The permitted
transitive axioms were exactly `propext`, `Classical.choice`, and `Quot.sound`.

Both `leanchecker --fresh` commands completed successfully. They replay
all safe, non-partial declarations in each target module's imported environment from
an empty Lean environment; they are not merely re-elaboration or scans of
the listed root cones. These are fresh checks by Lean's kernel. Independent
Nanoda verification remains a distinct subsequent acceptance step.

The earlier frozen proof's final addend-order elaboration failure is fixed
by `add_le_add` with an explicit reflexive inequality for the common term.
The full new module now passes, including the original constant `C + 10`.
The earlier failed diagnostic environment was never accepted as a receipt.

## 6. Authenticated production installation and remaining acceptance

This revision installs the exact source tree generated by the passed staging
recipe. The installation contains 790 authenticated upstream source modules,
seven generated templates, fourteen normalized research modules, and three
provenance files, plus the production root/Lake integration and manifest.
All 1,836 pre-existing native modules are preserved byte-for-byte. Forty-two
upstream modules contain forty-nine counted compiler-compatibility edits;
the original source identities and every edited occurrence are recorded.
The manifest SHA-256 is
`49ac7199082ba96f2a53656a00cbb94704a12e75a42d4a5a1ed76cd887df9420`.

The strict [installation verifier](../scripts/alpoge_forward_height/verify_compact_native_install.py)
reconstructs the staging output from the authenticated upstream checkout,
checks all 814 generated outputs and preserved native inputs, and rejects
an installation that differs from the recipe. It passed immediately before
this installation. The completed staged production cache is an optimization;
all committed-head gates remain mandatory and unchanged.

The next receipts must refer to the installed PR head: the full production
kernel audit, a separate hosted source rebuild with an empty project build
directory, fresh Lean-kernel replay, and the pinned independent Nanoda check
of the exact terminal export. The final independent human mathematical
review required by [CURRENT_PROOF_CONTRACT](../CURRENT_PROOF_CONTRACT.md#1216-unconditional-native-rh-acceptance)
remains mandatory. The staged results above do not assert that these later
gates have completed. This source-derived return does not close the separate
physical Hasse/NNS reconstruction. No local Lean execution was used, no
production toolchain pin was changed, and no merge is authorized by this note.
