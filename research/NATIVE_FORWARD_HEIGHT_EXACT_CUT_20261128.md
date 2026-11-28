# One forward-height comparison — exact source cut on #1214

Status: **submitted for hosted verification**, not a closed native RH
proof. This deliberately isolates the mathematical obligation on the
actual compact Alpöge objects instead of assigning another generic
native height, splitting the source, or naming an equivalent target.
No #1214 acceptance or production proof contract is relaxed.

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
ForwardHeightComparison in scripts/alpoge_forward_height/ForwardHeightCut.lean.in.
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

The argument is neither an axiom nor an admitted theorem. The
checker requires the literal one-binder type, absence of the
original forward and terminal declarations, and only the standard
three axioms on all six roots. The hosted replay builds only the
nonterminal import closure and saves the compact and native caches
separately. The unchanged native #1205 handoff is checked on its
own 4.34.1 environment. Do not claim that the new source cut has
compiled until its exact-head receipts report success.

## 3. No additional independent mathematical target on the native
arithmetic after the spectral cut

Keep the complete native finite source G_z(x) in
RHLean/Analysis/AlpogeNativeBoundHandoff.lean, including all prime
powers, the exact centered NNS history, the native upper/lower
and candidate-removal equivalences in AlpogeNativeBoundConsequences,
and the actual Li/VF count tensors. The preceding
NATIVE_DELIGNE_ALPOGE_SPECTRAL_TETHER_20261128.md gives the
source-level derivation:
 * the compact lambdaClass is the same weighted von Mangoldt ramp
   with the original residue and quadratic character multiplier;
 * the actual quadratic-twist selection protects the nonzero
   multiplicity of a hypothetical native zeta zero;
 * the compact forward/reciprocal height product, rank and short
   rows give the contradiction, with the sqrt(x) from the actual m;
 * the smoothed explicit formula then yields, for all real x>=1,
   |G_z(x)| <= (2+gamma-log(4pi))*sqrt(x)+log(2pi).
   Thus the existing native #1205 full-window claim is satisfied
   mathematically, with fixed K=1, eps1=1 and C independent of Y.
   The exact NNS history and the Li fan follow as previously proved
   at paper level. This uses actual upstream nonterminal geometric
   and analytic inputs, NOT an independent geometry-free proof.

The compact proof does not need a new independent tensor estimate.
The tensor persistence and fan results are explanatory corollaries,
not extra premises for the compact replay.

## 4. Strict acceptance boundary (do not conceal)

The one-argument cut is isolated in a different toolchain. It is
not yet a same-environment Lean theorem applying #1205 on the
actual RH_Lean 4.34.1 source. The compact remainder is on fixed
quadratic parameters, not the moving discriminant of the native
wheel; the previous ledger proves that direct substitution is
invalid. The complete analytic return to the native literal
window statement is presently a paper derivation, not a kernel
proof in the native library. A native replacement of the forward
comparison alone on a different arbitrary measured frame would
NOT discharge the literal compact cut. Native transport and
production compatibility must still be justified, as must the
native supplier's semantic independence and terminal replay.
Thus #1214 cannot honestly be described as kernel-complete except
for the forward comparison. The single mathematical cut in the
separate compact replay is the explicit one above. All native
acceptance requirements and terminal failure behavior remain.

The narrow proof task is to transport the existing forward
determinant estimate, using actual independently measured
complementary rows, compatible gamma and integral pairings. Do
not restart the equivalent-bound or low/high research loop.
