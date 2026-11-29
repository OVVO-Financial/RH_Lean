# #1216 referee audit: the Schur quotient comparison is a closed form, and the remaining signed estimate is equivalent to RH

Audit of [#1216 head 544c217](https://github.com/OVVO-Financial/RH_Lean/blob/544c21700e9879fa8a0811ab4ed86261715823c6/research/NATIVE_NNS_SATURATED_QUOTIENT_COMPARISON.md)
and of the proposed next step, "attack the independently measured complementary
quotient directions of the actual calibrated factorial family". The audit
consists of paper deductions, exact finite checks and a float64 numerical census.
No Lean declaration is added or claimed. Native unconditional estimate and RH: **OPEN**.

## 0. Verdict

1. **Correct.** Every lattice statement in #1216 §§1–3 holds. These are:
   saturation of `W = L_D ∩ L_E` in both lattices; rank `d-2`;
   `W = diag(H) ker_Z[a;b]`; the cyclic index `g` of `L_D+L_E`;
   `log g <= 2 max|log r_i|`; the quotient formulas for `q_D` and `q_E`; and the
   joint volume identity. They are reproved independently below and checked
   exactly.
2. **Not a reduction.** The ratio of the two complementary quotient lengths is
   an explicit closed form in the two exponent vectors and the physical counts.
   W, g, t_D, t_E and θ all cancel from it (§2). It is verbatim the omit-one
   Gram identity of
   [SIGNED_MOBIUS §5](https://github.com/OVVO-Financial/RH_Lean/blob/544c21700e9879fa8a0811ab4ed86261715823c6/research/SIGNED_MOBIUS_SPLIT_COMPENSATION_20261127.md).
   There is nothing left about the "complementary quotient directions" to
   construct or measure independently.
3. **The remaining target is equivalent to RH** (§3), given the paper handoff
   `G_z = -(6/c) log R_full + O(sqrt x log x)`. A numerical census up to
   x ≈ 10^7 corroborates that handoff (§5). In one direction the target implies
   RH through merged #1205; in the other it follows from RH by the classical
   explicit formula.
4. **Profile-agnostic.** All of #1216 §§1–3 also holds for the sparse-anchor
   note's admissible half-capacity profiles, for which `(6/c) log R ≈ -0.716 x`
   (§4). Lemmas of this kind cannot pay the signed estimate.

The proposed next attack can therefore succeed only by proving RH directly in
the form `G_z(y) <= C_eps y^(1/2+K eps)`. The Schur/saturation layer contributes
no inequality toward that.

## 1. Independent verification of the correct parts

Notation is that of #1216: `L_D = diag(D)K`, `L_E = diag(E)K`,
`K = {u in Z^d : sum u = 0}`, `D_i = p_i^beta_i`, `E_i = p_i^alpha_i` with
distinct primes, metric `<z,w> = sum n_i z_i w_i`, and
`G_i = gcd(D_i,E_i)`, `H_i = lcm(D_i,E_i)`, `a_i = E_i/G_i`, `b_i = D_i/G_i`,
`r_i = D_i/E_i`, `A = prod a_i`, `B = prod b_i`.

* **W formula and saturation.** Suppose `w in L_D ∩ L_E`. Then `H_i | w_i`,
  so `w = diag(H)t`. Membership in L_D reads `sum a_i t_i = 0`; membership in
  L_E reads `sum b_i t_i = 0`. This gives `W = diag(H) ker_Z[a;b]`.
  Saturation is the statement `L_D ∩ span(L_E) ⊆ L_E`. #1216's p-adic
  argument proves it: the only possible denominator in coordinate i is a power
  of p_i, and no other coordinate can cancel it.
* **Index and cyclicity, by a global Bezout argument** (shorter than the local
  proof in #1216). In gcd coordinates, `z in diag(b)K + diag(a)K` means
  `z_i = b_i u_i + a_i v_i` with `sum u = sum v = 0`. Since `gcd(a_i,b_i) = 1`,
  each z_i has the solutions `(u_i^0 + a_i s_i, v_i^0 - b_i s_i)`. The map
  `z -> (sum u^0, sum v^0) mod [a;-b]Z^d` is therefore a well-defined surjection
  with kernel equal to the sum lattice. Hence
  `Z^d/(L_D+L_E in gcd coords) ≅ Z^2/[a;-b]Z^d ≅ Z^2/[a;b]Z^d ≅ Z/g`. The first
  Smith factor is
  1 because `min(a_i,b_i) = 1` for every i, and the second is
  `g = gcd_{i<j}|b_i a_j - b_j a_i|`.
* **Quotients.** `f_E(v) = sum v_i/E_i = <v, N_E>` maps L_D onto `t_D Z`, with
  `t_D = g/A` and kernel W. Hence `q_D = t_D/(|N_E| sin θ)`, and symmetrically
  for q_E. Appending the two quotient vectors to a basis of W gives
  `covol(L_D)covol(L_E) sin θ = covol(W) covol(L_D+L_E)`, where
  `covol(L_D+L_E) = g prod G_i sqrt(prod n_i)`.

The finite checks are exact.

* The PR's own regression (`check_native_saturated_quotient.py`) reproduces:
  11,612 checks pass.
* The new script
  [`audit_1216_schur_quotient_closed_form.py`](../scripts/research/audit_1216_schur_quotient_closed_form.py)
  uses pure integer/Fraction arithmetic with its own HNF, kernel and Smith
  routines. It runs 1,500 instances with absolute exponents 0..5, primes up to
  23, d = 2..6 and random physical counts 1..9: **21,300 checks pass**.
  Saturation is tested on a full integer kernel basis, not on sample vectors.
  The basis extension `W + Z f_D` is shown to be an actual basis of L_D by
  Gram-determinant equality. A SymPy Smith cross-check is run on 300 cases.
* Mutation tests confirm the checks can fail. With repeated prime labels,
  saturation fails in 110 of 397 cases. If the normal factor is dropped from
  the closed form, the check fails in 295 of 295 cases.

## 2. The quotient ratio is a closed form

Every maximal minor of the star basis `diag(V)(e_j - e_0)` equals
`±prod_{j≠i} V_j`. Cauchy–Binet in the metric `diag(n)` therefore gives

    detGram(L_V) = sum_i prod_{j≠i} n_j V_j^2 = (prod_j n_j V_j^2) |N_V|^2,
    |N_V|^2 = sum_i 1/(n_i V_i^2).

For any common saturated sublattice the covolume of W cancels, so

    log q_D - log q_E = log covol(L_D) - log covol(L_E)
                      = sum_i (beta_i - alpha_i) log p_i
                        + 1/2 log( sum_i p_i^(-2 beta_i)/n_i
                                   / sum_i p_i^(-2 alpha_i)/n_i ).

None of W, g, θ, t_D or t_E enters this expression. The gluing index does not
appear, and the "linear-scale" signed discrepancy has not been avoided: it is
the first term, `log(B/A) = log(t_D/t_E)`. (#1216 §3 concedes the latter.)
The right-hand side is exactly the pre-existing omit-one identity of
SIGNED_MOBIUS §5. Applying the original normalization `6/(c k |T|)` and summing
over sites and rows reproduces that note's `G_x`. Restoring every unserved
label gives the summed comparison as

    (6/c) log R_full(x),
    log R_full(x) = sum_{p in P*} ( floor((v_p(J)-6)_+/6) - floor((floor(cx/p)-c)/6) ) log p,

up to the complementary normal price, which is `O((|W|/|T|) log x)`.

So the "independently measured complementary quotient directions" are not
independent of the arithmetic. Their summed signed log ratio is this explicit
weighted prime sum. Estimating the quotient directions means estimating this
sum, and nothing else.

## 3. The remaining target is equivalent to RH

Paper handoff
([SPARSE_ANCHOR §5](https://github.com/OVVO-Financial/RH_Lean/blob/544c21700e9879fa8a0811ab4ed86261715823c6/research/NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md)):
`G_z(x) = -(6/c) log R_full(x) + O(sqrt x log x)`, with
`G_z(x) = sum_{n<=x} Λ(n)(x/n-1) - x log x + (1+γ)x` (`statementOCGz`).

* **Target ⇒ RH.** Suppose `log R_full(x) >= -C_eps c x^(1/2+K eps)` on the
  complete cofinal windows. Then `G_z(y) <= (6C_eps + o(1)) y^(1/2+K eps)` on
  `[Y, Y^(3/2)]`, which is `SmallEpsilonWindowBound K eps1`.
  `riemannHypothesis_of_smallEpsilonWindowBound`
  ([`AlpogeNativeBoundHandoff.lean:158`](../RHLean/Analysis/AlpogeNativeBoundHandoff.lean),
  imported by `RHLean.lean`) then yields Mathlib `RiemannHypothesis`.
* **RH ⇒ target.** For this kernel the explicit formula converges absolutely:
  `G_z(x) = log 2π - sum_ρ x^ρ/(ρ(ρ-1)) - sum_k x^(-2k)/(2k(2k+1))`. Under RH,
  `|ρ(ρ-1)| = |ρ|^2` and `sum_ρ 1/|ρ|^2 = 2 + γ - log 4π ≈ 0.0462`, so
  `|G_z(x)| <= 0.0462 sqrt x + 3` for x ≥ 1 (the trivial zeros add at most
  `1 - log 2`). The handoff then gives
  `log R_full(x) >= -C c sqrt x log x`, which is the target for every
  `eps > 0`.

The target is therefore RH, restated in the coordinates `log R_full`. The
explicit-formula reading of the residual (SIGNED_MOBIUS §4) says the same
thing: the residual weight has `Ê(ρ) = 1/(ρ(1-ρ)) ≠ 0` at every nontrivial
zero.

## 4. Profile-agnosticism: why lattice lemmas of this kind cannot pay it

Every statement in #1216 §§1–3 uses only distinct labels and integer
factorization, so each holds for every pair of distinct-prime power profiles.
Fix x. Every integer vector δ with `|δ_p| <= floor(d_p/2)` arises as `β - α`
for profiles inside the native capacity: take removals `u_p = (-δ_p)_+` and
`v_p = (δ_p)_+`. All such profiles satisfy §§1–3. The lemmas therefore leave
`log R = sum δ_p log p` free over a range of width `Θ(c x log x)`.

The sparse-anchor half-capacity profile on `(x/3, x/2)` is one such example.
At x ≈ 10^7 the census gives `(6/c) log R = -0.71598 x`.

The only data that distinguishes the actual certificate is `v_p(J)` at prime
labels, that is, the distribution of the primes against an explicit weight.
This gives a litmus test for any future step: if a claimed lemma also holds
for the half-capacity profile, it cannot be the step that pays the signed
estimate.

## 5. Numerical census of the actual certificate

The census script
[`census_1216_rfull_gz_handoff.py`](../scripts/research/census_1216_rfull_gz_handoff.py)
builds the literal objects of SIGNED_MOBIUS §§2–5 and SPARSE_ANCHOR §5:
`T_m`, `b_k = floor(c T_m(k))`, `v_p(J)`, `d_p`, `β_p - α_p` on `P*`, and
`G_z`. It runs in about 15 s.

Write `Q6 = (6/c) log R_full`, `θ* = sum_{p in P*} log p`,
`ΣE = sum_{p in P*} E(p/m) log p`, and `E± = sum_{p in P*} E±(p/m) log p`.

| x | G_z/√x | Q6/√x | (G_z+Q6+6θ*/c)/√x | (G_z+ΣE)/√x | E₊/x | E₋/x | adv/x |
|---|---|---|---|---|---|---|---|
| 10,000 | 0.0175 | −5.253 | 0.652 | 0.0210 | 0.001077 | 0.001042 | −0.7078 |
| 100,003 | 0.0116 | −5.724 | 0.255 | 0.0048 | 0.001090 | 0.001111 | −0.7133 |
| 1,000,003 | 0.0110 | −5.782 | 0.214 | 0.0019 | 0.001112 | 0.001122 | −0.7147 |
| 3,000,017 | −0.0028 | −5.773 | 0.217 | 0.0014 | 0.001117 | 0.001114 | −0.7167 |
| 10,000,019 | 0.0088 | −5.856 | 0.149 | 0.0007 | 0.001117 | 0.001119 | −0.7160 |

* **Calibration reproduced.** `I(A), I(B), I(C_0), I(D)` agree with the
  note's values (0.129319853, −0.033786716, 0.012864151, 0.028177079).
  `η = 0.0410238297574` lies inside the enclosure (0.04057, 0.04149). The
  odd-divisor identity `sum_r T_m(rd) = m/d - 1` holds to 1.8e-15 for
  x ≤ 2·10^6.
* **Handoff corroborated, with error O(√x).** `Q6 = -G_z - 6θ*/c + O(√x)`.
  The residual after the deterministic "−6" removal is at most 0.26√x for
  x ≥ 3·10^4, and 0.15√x at 10^7. The unrounded identity `ΣE = -G_z` holds to
  7.3e-4·√x at 10^7. The pointwise rounding stays within about 6 times
  `m/(cp) + 1/c + 1/p`.
* **Where the arithmetic is.** Each sign carries mass about κx, with
  `κ = ∫_0^{1/6} E_+ = 0.0011184` and `∫E = 3·10^-9`. At x = 10^7 that is about
  1.12·10^4 per sign, while their difference is `|G_z| ≈ 28`. A one-sided
  x^(1/2+ε) bound needs this cancellation of two linear prime masses to
  relative accuracy x^(-1/2+ε), uniformly. That is the zero-free statement.
  No Gram, Smith or saturation identity sees it.
* **Bookkeeping dominates.** `Q6 ≈ -5.86√x` is dominated by the deterministic
  removal, since `6θ*/c ≈ 6.0√x` is about 680 times |G_z| at 10^7. This is
  harmless at the x^(1/2+Kε) scale. But a finite "measurement" of the quotient
  ratios mostly reads this bookkeeping, not arithmetic.

## 6. Point-by-point on the proposal

| Proposal statement | Status |
|---|---|
| W saturated in both lattices, rank d−2 | Correct (§1) |
| g = gcd of 2×2 minors; log g ≤ 2 max\|log r_i\| | Correct (§1). Irrelevant to the comparison: g does not enter covol(L_D)/covol(L_E). Its stated O(x^(ε/8) log x) price also assumes the native top-density hypothesis |
| "avoids the linear-scale cost of reconciling every direction" | No. The signed discrepancy log(B/A) = log(t_D/t_E) now sits inside q_D/q_E (§2) |
| "remaining difficulty concentrated in the quotient lengths" | Their ratio is the closed form of §2; no residual geometric quantity is left |
| "independent signed quantitative gain — still to prove" | Equivalent to RH (§3) |
| "considerably more concrete than reconstructing the height machinery" | Concrete, but the concrete open statement is the original problem, with no proposed mechanism |

## 7. Recommendations

1. Do not open an attack on the complementary quotient directions. §2 shows
   there is nothing independent to construct or measure.
2. Record #1216 §§1–3 as correct exact bookkeeping, not as progress toward the
   signed estimate. The status line should read: native signed estimate ⇔ RH
   (given the paper handoff); OPEN.
3. Any continuation must supply a genuinely arithmetic inequality, one that
   fails for the half-capacity profile, giving new information about the
   primes at scale x^(1/2+ε). Neither #1216 nor this audit proposes one.
4. If formal work is wanted, the one arithmetic-bearing step of this chain is
   the paper handoff `G_z ↔ log R_full`. It is now numerically corroborated
   but not formalized. Formalizing it would not by itself advance RH.

## Verification status

The finite checks are exact (Python integers and Fractions). The census uses
float64 address weights; a ±1 change in an isolated `floor(c T_m(k))` is
negligible at these scales. Calibration integrals use mpmath at 30 digits.
These are finite checks and numerics, not asymptotic proofs or Lean proofs. No
change is made to #1214, #1216, #1201 or any acceptance gate. **RH OPEN.**
