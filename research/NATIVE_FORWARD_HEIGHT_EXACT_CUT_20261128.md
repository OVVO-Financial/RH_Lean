# One forward-height comparison — exact source cut on #1214

PR #1214 establishes the implication from the exact forward-height
comparison through the native #1205 window to literal Mathlib RH.
[PR #1216](https://github.com/OVVO-Financial/RH_Lean/pull/1216) owns the
independent proof of that comparison on the retained rows. The hosted
receipts below distinguish the bridge from the separate unconditional
production check.

## 1. Exact frontier

Pin: lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207, compact edition.
The selected direction is the forward ratio, not the inverse tested
coefficient gain. On the SAME actual independent rows y, fit twist
family theta and composite volume Z of the compact proof, prove

    HeightLe (V + 2 delta + d b) (iota -> Z(theta_iota)/Z(1)).

Here d is rowDim, V bounds every conjugate's untwisted squared
covolume, delta is the index of these same rows, and b is the
actual scale. This is exactly Data.heightLe_volume_rows, from
New/Endgame/LongForms.lean:39-58. The typed frontier is
ForwardHeightComparison in scripts/alpoge_forward_height/ForwardHeightSpine.lean.in.
No separate arbitrary volume, rank, sign, norm or recovery witness
can replace the actual arguments.

The upstream proof of this comparison is not a prime-sum inequality
in disguise. It extends the n selected rows by k=d-n complementary
rows from Data.crude_rows. Those rows have a common twist-dependent
integrality scalar gamma and squared norm <= exp(x1^2 b^2), on the
actual lattice and all conjugates. The Gram determinant of the
completed basis is <= exp(V + k x1^2 b^2); its local recombination
matrix has determinant lower bound exp(-e_p)|gamma|^k. The two
conjugate integral forms have integral pairing. The independent
height of |gamma|^(-2), the missing-rank quota k<=4d/b^2 and the
actual scale estimates pay the complement at <=db. Apply the
upstream one_determinant with those SAME data. These are the
ingredients to replace by NNS's measured Schur complement, integral
completion, place-dependent paired recovery and actual tensor
multiplicity, not by unrelated scalar identities.

Reference: New/Heights/OneDeterminant.lean:119-150,
New/Exchange/CrudeRows.lean:191-248, and LongForms.lean:39-58.
NativeIntegralCompletion and NativeNumberFieldIntegralDescent
supply the integral-basis/completion operations in native coordinates.
They do not yet establish the actual compact crude-row transport
and uniform cost on the retained native family.

## 2. What is no longer a mathematical premise of the compact replay

The research cut copies the already-proved upstream
Data.heightLe_volume_ratio_sq and Data.exists_family_covolumeSq_le
proofs, without importing LongForms. It retains every argument and
the independent reciprocal height, short-form, rank, integral
recovery and fit-family proofs from the pinned upstream modules.
The only changed proof input in integral_forms_long is the literal
forward comparison. The subsequent original star_inequality,
eventually_primeError_le_rpow, quadratic-twist spectral isolation,
Landau and functional-equation proofs are preserved, threaded with
that one argument. No upstream Main, New.Main, LongForms, original
forward result or terminal RH/GRH proof is imported.

In the isolated Lean 4.35.0 environment the submitted terminal
research declaration is exactly

    theorem riemannHypothesis_of_forwardHeightComparison
        (forward : ForwardHeightComparison) : RiemannHypothesis

The cut checker inspects the theorem type and traverses the kernel types and
proof bodies. Its required dependency list includes the coefficient gain,
the reciprocal lift and total comparisons, short rows, rank, fitted twists,
the product formula, the exponent estimate, twist selection and Landau.
It also checks the imported environment for the original forward and terminal
declarations. The replay writes its dependency names to an artifact.

## 3. Return to the native source

The native proof `principalGz_abs_le_of_zero_exclusion` uses the principal
truncated explicit formula at height `T = u`. Reflection of its zeros and
the multiplicity-weighted zero count bound the centered Chebyshev function
by a constant times `sqrt(u) * (1 + log u)^2`. The exact tail integral
`QH.g_integral` then gives, for each `0 < ε < 1/4`, one nonnegative constant
such that `|statementOCGz y| ≤ C * y^(1/2 + ε)` at every real `y ≥ 2`.
This is the critical-power variant allowed in the frontier specification.
The explicit square-root coefficient in the spectral note is a stronger
paper-level statement.

At an offending zero the Euler factors removed when the principal modulus
is raised have absolute-value factors `|p^(-ρ)| < 1`. Thus each
`1 - p^(-ρ)` is a unit in the analytic germ there. The pole-removing factor
`ρ - 1` is also a unit. The theorem `principal_level_preserves_zeta_order`
gives equality of the principal order at the raised level and the native
zeta multiplicity. The joined source uses modulus 18480 and a single
quadratic prime in the class 9239. All the twisted orders for the selected
family vanish throughout its rectangle. The remaining sum of nonnegative
orders includes the complete native principal order.

The combined source sets `K = 1`, `ε₁ = 1/4` and `Y = max Y₀ 2` for the
original #1205 windows. The same endpoint identities give the cyclic
reading, the centered NNS history, upper/lower populations and candidate
removal. All bounds use the original prime powers and Euler centering.
The sharper square-clock and Li-fan consequences in the spectral note
have their stated stronger hypotheses.

## 4. Verification receipts

| Commit | Hosted check | Result |
| --- | --- | --- |
| `97db96f0653e1b884273edab50ea11d7c0de8902` | [Native 4.34.1](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46206349686/job/141169819880) | The principal spectral return and original arithmetic consequences compiled, including the warning-fatal rerun. |
| `97db96f0653e1b884273edab50ea11d7c0de8902` | [Native sources rebuilt under the compact pin](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46206349686/job/141169820059) | 287 staged native source modules. Lake completed the 9,333-task closure under Lean 4.35.0 with the compact Mathlib pin. [Artifact with source hashes](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46206349686/artifacts/15288680643), ZIP SHA-256 `dc4d89dc5337ddb6cf0b54b642f711117a8e5b1848d0b04992f721913643bb63`. |
| `00339aed294a7e00a33e8eb82ed7eda5d0efc4d0` | [Native order preservation](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46206929051/job/141171650634) | The source including principal modulus change and spectral return passed the warning-fatal 4.34.1 check. |
| `f40eadceba6d1735a0967ef111a9c5103edd846e` | [Fixed-twist protection on the common 4.35.0 kernel](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46207871078/job/141174629320) | `exists_fixed_twist_detecting_native_zero` compiled. It selects a single prime, proves the multiplicity inequality and applies `IsPolar.landau`. Lean reported exactly `propext`, `Classical.choice` and `Quot.sound`. [Compiled modules and source manifest](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46207871078/artifacts/15288905131), ZIP SHA-256 `605320370a8d32fb58ad327f5499610b1eee96c69304e30297ad1cddc4e6c524`. |
| `0ee0e516f2999954ef8fa0826536e0079d3801d2` | [Selected research closure](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46209170044/job/141178868589) and [strict physical and signed ledgers](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46209170044/job/141178868389) | Both passed. The warning-fatal closure covered the physical jet transport, projective character lift and Vandermonde residue energy. The second pass reused all 64 selected modules. |
| `ac13df991f835daa91c843c6c6c33b99b36449cf` | [Isolated compact replay](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46205956191/job/141168576932) | The 9,837-task nonterminal build and the single-argument compact theorem passed. The audit traversed 207,143 dependencies of the proof body and checked every required supplier. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. [Closure and compiled theorem](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46205956191/artifacts/15293422875), ZIP SHA-256 `935f338792886f3e30b19b921d8f0a12427956765c49f5fd061ab59ebf0062ad`. |
| `84f7dc122ee56d9b9cb1cc475317bc23dbac0019` | [Fixed-twist kernel and standalone recheck](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46212833504/job/141190150907) | The fixed-twist closure contained 76,123 declarations, including the native Mellin multiplicity, the level change, the selected quadratic twist and Landau. [Source hashes, compiled modules and closure](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46212833504/artifacts/15290975786), ZIP SHA-256 `47d40790fe8688b529125a9ff5f537a9b3db82ada15e4ca92b7eaca498ae9357`. |
| `d99ec6018abaed8c81bc3d6201fad7e09ec7d0cc` | [Separated compact endpoint and native window audit](https://github.com/OVVO-Financial/RH_Lean/actions/runs/46220990440/job/141215789930) | The isolated proof and its standalone kernel replay passed. The native window audit reached 209,251 declarations and its #1205 consequence reached 209,401. The complete job failed at the addition inequality in the candidate-removal corollary. |

The native build retains its original toolchain. For the joint proof,
`stage_native.py` rebuilds the needed native sources against the exact same
compiler and Mathlib as the compact suppliers. Its manifest records the
original and staged hashes, including the two source projections. The joint
proof imports those 4.35.0 outputs and the geometric proof through its
prime-error estimate. Its standard Lake target is
`RHLean.Analysis.AlpogeThin.NativeForwardHeightCut`. It checks that the separate compact RH endpoint is
absent from this environment. Its receipt requires both the complete
window supplier and its use by the original #1205 consumer.

The first isolated compact cut passed at the revision listed above. The
replay after separating the geometric and native modules must also check
the joined proof bodies before the native one-premise frontier is verified. The unconditional gate separately
requires the production theorem `native_riemannHypothesis`. A measured
native frame still needs to prove the precise forward estimate on the
rows and fitted twists in section 1 to discharge that premise.
