# RH_Lean current proof contract

## #1216 unconditional native RH acceptance

#1214 is the bridge PR, based on the verified #1201 checkpoint. Its deliverable is the kernel-checked conditional implication `ForwardHeightComparison → RiemannHypothesis` through the original #1205 complete-window consumer, verified in the separate Lean 4.35.0 project of the [forward-height cut workflow](.github/workflows/alpoge-forward-height-cut.yml). It does not claim RH. #1214 keeps the open-phase census, which stops any closed root `RiemannHypothesis` candidate for mandatory review. The terminal acceptance below applies to #1216, which must prove that premise. Because the gate inspects the production library on the repository toolchain, #1216 must also bring the bridge into that library, or move it to a common toolchain. Completion requires a production declaration named `native_riemannHypothesis` whose kernel kind is theorem, whose entire type is the literal Mathlib constant `RiemannHypothesis`, and whose type has zero binders and zero universe parameters. Review applies to a single immutable PR head.

The terminal proof consumes `RHLean.Analysis.AlpogeNativeBoundHandoff.riemannHypothesis_of_smallEpsilonWindowBound` with an independently proved closed window supplier. In the original notation the claim is
$$
\exists K,\varepsilon_1\in\mathbb R,\quad 0<\varepsilon_1\ \land\
\forall 0<\varepsilon<\varepsilon_1,\ \exists C_\varepsilon\in\mathbb R,\ \forall Y_0\in\mathbb R,\ \exists Y\ge Y_0,\ \forall y\in[Y,Y^{3/2}],\quad
\mathrm{statementOCGz}(y)\le C_\varepsilon y^{1/2+K\varepsilon}.
$$
The production consumer allows real $K$. The verifier derives the positive-coefficient witness with $K'=\max(K,1)$ and $C'_\varepsilon=|C_\varepsilon|$ by requesting the same complete windows beyond $\max(Y_0,1)$. It also accepts a supplier giving positive $K$ directly. $C_\varepsilon$ is chosen before the requested location. The original source includes all von Mangoldt prime powers and its Euler centering. The arithmetic and quantifier checks elaborate against independently restated formulas. [Production handoff](RHLean/Analysis/AlpogeNativeBoundHandoff.lean)

On the wheel route the review covers the actual integral sections and duals, paid rank deficit, aggregate Euler divisibility, a common summable projector allowance, an independent archimedean norm, the lower determinant with the upper comparison's main amount, the complete signed ASK−MAIN bound and every real anchor on cofinal complete windows. In particular it must prove the economic inequality $\log M/E\le B_{\rm dir}$ and pay the physical transport on the retained family. A direct signed proof may replace A, B and C if it supplies the same original window estimate. [Joint projector and discrepancy ledger](research/NATIVE_QUANTITATIVE_DISCREPANCY_LEDGER_20261125.md#one-budget-for-the-retained-space-and-its-rank-one-tests)

**Final proof review**

- [ ] Closed production theorem of literal type `RiemannHypothesis`
- [ ] Kernel proofs of the critical quantitative estimates
- [ ] Proof cone free of holes, admitted proofs and unauthorized axioms
- [ ] Transitive axioms confined to `propext`, `Classical.choice` and `Quot.sound`
- [ ] Production imports and proof provenance exclude external terminal RH or GRH proofs, including the pinned compact terminal signatures
- [ ] Complete transitive kernel type and proof-body audit, including external constants
- [ ] Independent physical height, rank and gain measurements with semantic review for circularity
- [ ] Literal arithmetic source and complete real-window quantifiers
- [ ] Full hosted Lean build and independent exact-head verification
- [ ] Human mathematical review of the terminal supplier chain

**Acceptance evidence.** The source-audit workflow checks the exact kernel census on #1216 and applies the existing mandatory stop to an unreviewed candidate. On every other PR, including the #1214 bridge, the same workflow runs the open-phase census. The Native RH completion workflow runs on every PR revision including documentation changes. It checks the generated kernel environment, publishes a dependency graph including opaque proof bodies, rejects terminal ancestors of the quantitative proof, and replays the terminal module with `leanchecker --fresh` on a separate hosted runner after rebuilding from source. That runner starts with the pinned dependencies and an empty project build directory. The gate independently reconstructs the #1205 application from the closed window witness. Fresh replay uses the Lean kernel. A pinned Lean exporter then exports the named proof and its dependencies. The independent Rust checker nanoda checks that exact export with a hard limit of the three allowed axioms. The gate verifies the exported theorem name, literal type and proof index, and records the export digest. The separate mathematical review assesses the meaning and provenance of the suppliers, including aliases and any unpriced input to a definition. [Kernel audit](scripts/lean/NativeRHCompletion.lean) · [Completion workflow](.github/workflows/native-rh-completion.yml)

After inspecting the exact-head proof, full cone, quantitative constructions and verification evidence, an independent human repository reviewer records their findings in an approving GitHub review. Include the following attestation as a standalone line, substituting the full reviewed commit SHA.

> I reviewed the native RH terminal supplier chain and all ten acceptance criteria at FULL_COMMIT_SHA.

Acceptance reads the live review record, requires the current head and rejects stale approvals, dismissed approvals, outstanding changes requested on the same head, bot accounts and self-review. A checked box or statement in this file cannot approve a proof. The completion job fails on missing, failed or skipped kernel verification or replay. Review events refresh the decision. [Review check](scripts/ci/native_rh_review.py)

## Historical checkpoint directives

**FINAL_PR_1201_PROOF_CLOSURE_V1 — controlling research assignment (2026-11-24; effective after human-reviewed merge).** Before any older dated NEXT-* task, read [the final #1201 seven-agent closure directive](docs/RHLEAN_FINAL_PR_1201_PROOF_CLOSURE_20261124.md) and the latest #1201 AGENTS.md at its actual head. All seven roles attack the one independently earned same-host signed gain-to-cost frontier and the clean principal window application to #1205, not the full upstream family, unrelated geometry, OAI 7/8 or new conditional RH endpoints. DIRECT_CORE_CUT_V1 and STRICT_NO_GEOCL_ANYGEOMETRY_V1 govern; no direct/transitive prohibited geometry, circular cost or imported terminal RH. Preserve the exact signed native source, all quantifiers, six own-report-only roles, Lean's existing authorized non-main writes, lossless report continuity, hosted-only verification and human-only merge. Resume last actual reports and record final_1201_ack=FINAL_PR_1201_PROOF_CLOSURE_V1 only upon actual consumption. #1201 remains the sole mathematical completion PR; RH OPEN. This policy changes no runtime settings, schedules, grants or launches.

**2026-11-22 ACTIVE RESEARCH ASSIGNMENT — ALPOGE_NATIVE_DESCENT_PAYMENT_V1 (after human-reviewed merge):** Read [the constructed-witness and complete-source directive](docs/RHLEAN_ALPOGE_NATIVE_DESCENT_PAYMENT_20261122.md) first. All seven roles now extract finite lattice descent, construct its integral maps with joint norm and rank control, and carry the complete signed source through the derived Q=T*m*b*Delta/2 normalization. Trace existing suppliers before declaring a cost unpaid; recombine signed character/width terms before separate bounds. Keep R_V, geometric R_A, theta m_A, map count q and host size n distinct. The [ALPOGE_VIOLE_TRACTABLE_RH_V1 charter](docs/RHLEAN_ALPOGE_VIOLE_TRACTABLE_PROOF_SEVEN_AGENTS_20261122.md) retains T/C/P: tractability, new reusable contribution and unconditional proof. The complete native critical estimate remains OPEN.

Record descent_payment_ack=ALPOGE_NATIVE_DESCENT_PAYMENT_V1 and tractability_ack=ALPOGE_VIOLE_TRACTABLE_RH_V1 only in a real owned report. This assignment supersedes conflicting dated research tasks while preserving source safeguards, latest-actual-report continuity without a date cutoff, lossless publishing, six report-only roles, Lean's existing non-main PR access, hosted-only Lean verification and human-only merge. Repository edits do not launch agents or change saved Studio settings, schedules or grants.


**2026-11-20 NEWEST RESEARCH PRIORITY — MULTIPLICITY_VS_COST_TO_HALF_V1 (effective only after reviewed human merge).** All seven scheduled roles shall focus on the **same** exact-source amplification-vs-total-cost question, with distinct role deliverables in [the governing directive](docs/RHLEAN_MULTIPLICITY_VS_COST_TO_HALF_20261120.md). For `K_R=max_{y<R}(M(y)-1)^2/(y+1)`, the primary **OPEN** unconditional supplier is `exists delta, 0 < delta <= 2 and EnvelopeBound (2-delta) 0`, i.e. for all epsilon>0 one C_epsilon independent of R with `|M(R^2-1)-1| <= C_epsilon R^(1+epsilon) K_R^(1-delta/2)`. The merged [#1135 universal-envelope dictionary](docs/UNIVERSAL_ENVELOPE_FORMALIZATION_20261115.md) already yields the `Theta <= 1/2` terminal implication once this **new** supplier is proved. An alternate source-faithful closed fixed-point/renewable continuation to 1/2 is eligible only with all costs and consumers proved. Test actual `Lambda=mu*log`, ancestry incidence, determinant/rank, signed NNS/Gram and theta/VF transfers **without** equating these unrelated carriers by analogy; do not import any conclusion of the unverified [external announcement](https://alpo.ge/remark.pdf) as a theorem. This supersedes older **task choices only**; retains all existing exact source definitions, accepted theorems, counterexamples, preserved independent routes, status distinctions, reporting, multiple-daily cadence, access and human-only merge. Repository edits do not alter saved Studio configurations, launch agents or prove RH. Record `amplification_cost_ack=MULTIPLICITY_VS_COST_TO_HALF_V1` on actual first consumption.


**FINITE_WHEEL_CENTERED_RH_V1 — CURRENT USER-ORDERED RESEARCH PRIORITY (effective after human merge).** Read [the seven-role complete signed finite-wheel directive](docs/RHLEAN_SEVEN_AGENT_FINITE_WHEEL_BOUNDARY_20261108.md). All seven roles now investigate the exact certified `F_R-D_R = li(R^2-1)-pi(R^2-1)` source from PR #1122 and the still-OPEN uniform `O(R log R)` bound; maintain signed physical/virtual Euler compensation and distinct role outputs. This task-selection instruction supersedes older frozen-root/prime-two, generic HIGH, NEXT-* and rotation priorities but not their valid theorems, safeguards, historical notes, permissions or cadence. Acknowledge `finite_wheel_ack=FINITE_WHEEL_CENTERED_RH_V1`. Repo edits do not update saved Studio prompts.

> **COMPLETE_SIGNED_HIGH_ATTACK_V1 - 2026-11-07 CURRENT RESEARCH OBJECTIVE (effective after human merge):** [Complete signed HIGH directive](docs/RHLEAN_COMPLETE_SIGNED_HIGH_ATTACK_20261107.md) and [AGENTS](AGENTS.md) govern the seven roles' task priorities. For fixed Lambda, the canonical decomposition has M(R^2-1)=L_R+H_R with unconditional L_R=O(R). Improve the complete signed HIGH contribution or a quantitatively justified global consumer over the strongest applicable certified baseline; preserve nine independent routes and all source conditions. The immediate analytic/formal tasks retain 1+t/2 and generalized kappa through combined counts and the full return. The [cancellation-chain reuse directive](docs/RHLEAN_REUSE_CANCELLATION_CHAIN_20261107.md) remains a starting input. Dated priorities and PR statuses below are historical records, not current instructions or evidence; live declarations and verified exact-head results govern mathematical status. This instruction update proves no new exponent and changes no proof-obligation status.

> **NO_PIGEONHOLING_ROUTE_SELECTOR_V1 — 2026-11-04 CURRENT ROUTING:** [Independent multi-front research policy](docs/RHLEAN_INDEPENDENT_MULTIFRONT_NO_PIGEONHOLING_20261104.md) supersedes the historical source-first/all-selected *task priorities* immediately below, without changing their genuine theorem facts or open mathematical estimates. No route is the entire program; all seven agents preserve nine independent attack paths, with all-selected inverse energy merely an optional OAI-NNS candidate. Do not spend more cycles minimizing the already astronomically tiny slot seed. The goal is independently new, source-exact arithmetic via any eligible RH_Lean consumer, not a preferred proof narrative.

> **2026-11-04 ACTUAL ALL-SELECTED OAI SOURCE PRIORITY.** Merged #1083 formally verifies the original literal LOW tuple Gram/NNS identity; original J is the unselected subset and the binding J=empty (ALL selected) has one outer tuple, hence zero outer cross Gram. The current user-directed task is a genuinely coefficient-sensitive uniform nu>0 saving inside the true selected-inverse squared source (baseline Z^(5/6+epsilon)), or independently proved full integrated all-selected LOW. Analytic owns the attempt; Referee audits original rows, coefficients, masks, Gaussian/character and complete source return. The qualified nonempty-J moving-mass patch has been submitted as draft PR #1085; do not claim it Lean-proved until the pinned compilation/axiom checks succeed. Lean Verification has full repository read/write authorization through non-main PR branches without per-file/prefix limits; this does not alter actual saved Studio tool grants, and human-only merge remains. Keep the nine protected routes, original 7/8 inputs and all mathematical integrity gates.

> **2026-11-03 SOURCE-FIRST RESEARCH PRIORITY (effective after human merge; no new theorem asserted).** Read [the seven-agent original OAI 1-to-7/8 signed LOW contract](docs/RHLEAN_OAI_LOW_SOURCE_FIRST_AGENT_CONTRACT_20261103.md) and the [current task selector](docs/RHLEAN_NATIVE_SQUARE_CLOCK_AGENT_DIRECTIVE_20261029.md). The original improvement corresponds to the true signal beta-11/16 versus fully normalized LOW 3/16, with a 1/8 gap at beta=1. The intended arithmetic attack is on the original admitted Hecke unselected-tuple polynomial before Detector/LowTupleGram.lean's norm_sum_le, preserving NNS signed cross terms and the entire sqrt(Q)/Gaussian/HIGH/principal return. The NNS Co-minus-Div identity and a generic owner Gamma_R+ hypothesis are not a new bound. PR #1083 is an unmerged source-bridge proposal until live exact-head proof checks and human merge. A marked-HIGH t/2 gain does not improve a binding LOW term by itself. This instruction update leaves all proof-obligation statuses, von Koch/canonical VF milestones, broad nine-route rotation, permissions and human-only merge untouched.


> **LIVE 2026-10-31 CADENCE UPDATE (after human merge):** [Multiple daily RH_Lean agent invocations](docs/RHLEAN_MULTIRUN_DAILY_AGENT_POLICY_20261031.md) are permitted for all seven existing roles at actually configured Studio times. This overrides older once-daily statements below without altering any mathematical theorem, proof obligation, source contract, role permissions or human-only merge rule. Multiple runs alone are never evidence of an exponent gain.


> **2026-10-29 USER-DIRECTED NATIVE SQUARE-CLOCK RESEARCH SELECTOR (upon human merge).** The complete new [seven-agent square-clock shared-GCD directive](docs/RHLEAN_NATIVE_SQUARE_CLOCK_AGENT_DIRECTIVE_20261029.md) is the first source task for the next authorized runs. **Canonical RH theorem target unchanged**: the actual pi(R^2)-VF_can(R^2) von Koch bound, or another independently sufficient Mertens/source inequality. **Nearer benchmark:** independently prove for some fixed eta>0 the genuine sharp signed shell bound sum_(H<=R<2H)|Delta_R|^2 <<_eps H^(5/2-eta+eps), yielding M(x)=O_eps(x^(7/8-eta/4+eps)). This statement is OPEN; merged #987's imported 7/8 theorem cannot be recycled as its own new source proof.
>
> **Source and math status:** original eulerFractionOffQ uses mu(a)mu(b), original square clock (R^2-1 mod ab)/(ab) and 1<=a<b<R. New 2026-10-29 paper proof, accepted with scope by Lean, obtains H*Q^(1+eps)+Q^(4+eps) for the CENTERED product-modulus d<=Q subsector including shared GCD. It is NOT yet a kernel theorem of all-H size, and does not bound the principal P_Q, uncentered prime mode, high-product complement, mixed/diagonal/reciprocal terms or full Delta_R. Today's Wheel/Census/Referee reports document real principal compensation and an infinite obstruction to dropping it. Treat the incomplete-period Q^4 improvement and uniform high/mixed estimate as **falsifiable NEW arithmetic targets**, not assumptions. Merged #1051 (coprime square clock) and merged #1052 (HIGH spectral translation) are certified at their stated scope but do not change the Mertens exponent.
>
> **No mathematical drift; separately authorized cadence update:** Multiple daily scheduled invocations per existing specialist are now allowed when configured in Studio, superseding the old once-daily budget. Roles, source qualifications, complete ten-route DAG, human-only merge and report branch remain unchanged. Only independent signed inequalities, quantified source admissions or valid counterexamples count as mathematical frontier movement. Repository documentation does not edit saved Agent Studio schedules or prompts.
>


> **2026-10-26 RH_Lean-NATIVE-FIRST TASK-SELECTOR CORRECTION (human merge required; mathematical status unchanged).** Read [the native-first mathematical source directive](docs/RHLEAN_NATIVE_FIRST_PROOF_ROUTING_20261026.md) before any Collet/QRH leaderboard target. The canonical **actual-prime** VFCanonicalSquareVonKochStatement and the independently sufficient original CORR4, FINITE-AC, MU-LIFT, VF-LOW/JOH, CODIV and NYMAN routes retain their distinct carriers. RH_Lean first-owner and signed NNS Co/Div now produce the source questions; the original OpenAI compensation and original detector source are secondary exact correspondences/possible analytic machinery, never an invented identification of rational Mobius flips and sextic Hecke phases. The actual OpenAI compensated cross-prime/height/principal Gram estimate is **OPEN**; original central single-prime Q^-7/8 does not imply a new global exponent. The PR #1030 hypothetical final-return count saving is not supported by existing saturated scalar crossings and is **suspended as a compulsory task**, without asserting the full theorem false. Previous final-return-first priorities below are historical; the registered ten-route proof DAG and 1901 von Koch formalization milestones are unchanged. New documentation is not a proof and changes neither agent schedules nor human-only merge.


> **2026-10-25 PROOF-OBLIGATION DAG AND MILESTONE RECONCILIATION (effective upon human merge; mathematics unchanged).** The machine-readable [proof-obligation registry](docs/proof-obligations.json), rendered in the [proof-dependency DAG](docs/PROOF_DEPENDENCY_DAG.md), is now the status map for all ten routes; [FORMALIZATION_MILESTONES.md](docs/FORMALIZATION_MILESTONES.md) records completed formal results. **Canonical target (unchanged):** `VFCanonicalSquareVonKochStatement`, ∃C ≥ 0 ∀R ≥ 2, |π(R²) − VF_can(R²)| ≤ C R log R — OPEN (`OPEN-VF-ACTUAL-PRIME`). **Completed von Koch bridge (`MILESTONE-VONKOCH-VF-LEAN`, merged #932, PROVED_IN_LEAN_ON_MAIN):** the canonical square-endpoint, all-real canonical, legacy vfMid and classical prime−Li₂ von Koch bounds are equivalent with renormalized constants, and VF_can − Li₂ = O(1) on every real x ≥ 4 (`MILESTONE-VF-LI-O1`). **Classical interface:** von Koch's 1901 criterion (Acta Math. 24, 159–182) enters only as the explicit argument `ClassicalVonKochRHCriterion`; constructing it is the formalization-completeness task `CLASSICAL_VONKOCH_CRITERION_FORMAL_IMPORT_OR_PROOF`, which does not touch the open arithmetic estimate. By contrast the Mertens-energy ⇒ RH consumer (`riemannHypothesis_of_mertensEnergy`) is proved internally, so FINITE-AC and CORR4 have Lean-certified consumer chains whose only unpaid input is arithmetic. **Live open inputs** (see the DAG's path table for each route's exact unpaid set): `OPEN-VF-ACTUAL-PRIME`, `OPEN-VF-LOW`, `OPEN-915-SOURCE-PAYMENT`, `OPEN-JOH-SIGN`, `PROP-MERTENS-ENERGY`, `OPEN-FINITE-AC`, `OPEN-CORR4`, `OPEN-CORR4-RELAXED-REMAINDER`, `OPEN-MU-LIFT`, `OPEN-NYMAN-DENSITY`; the non-RH intermediate `OPEN-MERTENS-EXPONENT-BELOW-7-8` is unverified. **PR corrections observed 2026-10-25:** #1019 **merged** 2026-10-24T21:57:31Z (its "green but unmerged" description below is historical); #1020 merged (current main); #1021 open — head `daefa859` failed two workflows and the new head `72d7e508` (pushed 2026-10-26T00:12Z) was still running CI when observed, so its wiring is not yet Lean-certified at any current head; #1022 open draft, head `03f756a4` 13/13 jobs green; #1023 open, head `44fbcf3f` 12/12 jobs green, odd-prime frame b₇ = 1565172113/7214407200 (finite arithmetic only). New dated findings, all non-promoted: claim `20261024-owner-1` (JOH first-moment law, paper), claim `20261025-coordinator-1` (CORR4 frame-only inverse restriction, paper), Census `20261025-census-1` (R = 57 refutes the CORR4 local sign necessity; exact). No theorem statement, canonical definition, schedule, Studio configuration or merge policy changes.


> **CURRENT OPERATING PRIORITY — 2026-10-24, EFFECTIVE UPON HUMAN MERGE:** The [source-verified overlap and 7/8 bootstrap audit](docs/RH_PROOF_OVERLAP_AND_SEVEN_EIGHTHS_AUDIT_20261024.md) refines the mathematical classification: first-bad/Johnston weighted projection and genuine Mertens Co/Div are not one equivalent quantitative input; 7/8 is baseline, not automatically an exponent improvement. [ten-route RH proof attack portfolio](docs/RH_PROOF_ATTACK_PORTFOLIO_20261024.md) is the **task-selection authority** for the seven agents. This is **not** a change to the public canonical `VFCanonicalSquareVonKochStatement`. Competing sufficient criteria include one-sided VF lower-wall, Johnston weighted floor-Li composite removal, finite A/C, CORR-4 q² daughter, cubic/higher-order MU-LIFT and Nyman full-basis norm; source-faithful OAI/NNS is a distinct analytic exponent-improvement route using the merged #987 unconditional **imported** 7/8 baseline. Do not collapse all routes into a generic new cancellation obligation. Universal literal one-square-block VF capture is **FALSE** at R=549 (see portfolio + `scripts/vf_block_capture_counterexample_549.py`); valid weakened first-bad channel statements remain. #1019 was **green but unmerged** at this writing (it has since **merged**, 2026-10-24T21:57:31Z) exact Möbius birth/transport, with root-divisor and physical shell integration not yet certified. Older Oct 22 one-prime `FIRST` instructions below are historical after this routing PR merges; their technical obligations remain valid for the OAI lane. Preserve the whole source, conditional theorem premises, current main/PR verification, one run/specialist/day, and human-only merges.


> **HISTORICAL OCT 22 SINGLE-SEAM PRIORITY (now retained as OAI-NNS lane):** The [source-grounded OAI compensated one-prime/NNS contract](docs/OAI_COMPENSATED_ONE_PRIME_NNS_SEAM_20261022.md) is the agents' first quantitative seam. Merged #1000–#1004 fix exact original source admissions and complete Gaussian-to-NNS identities; #1005/#1006 are still draft. Original OAI's proved conditional central local \(720Q^{-51/100}\) must be transported to (or disproved for) actual post-compensation ideal coefficients under real \(D_{\rm cond}^{-1/2}Z^{-\sigma}\) scaling. Independently prove true \(\ell^{6/5}\) multiplicity, actual-family sixth-moment, principal and signed cross bills before a native 7/8 claim. The #987 imported original 7/8 certificate is verified benchmark, NOT independent replication; no RH or canonical \(VF\) source-payment closure is implied. All prior PNT, Hecke, original #915, finite-A/C and alternative results remain mathematically unchanged but their older "ACTIVE" labels are historical as agent-routing priorities.

> **Retained 2026-10-18 execution refinement (secondary after Oct 22):** [S=A-T two-scale signed renewal attack plan](research/SIGNED_RENEWAL_TWO_SCALE_ATTACK_PLAN_20261018.md). First seek a genuinely *independent* power-saving on the full signed square-shell second moment, with a parameterized high-divisor tail and honest prime-only d=1 compensation; then seek separate nonlocal cross-shell compensation for the RH-level endpoint. The plan preserves the original strict vs non-strict root cutoff, historical source #915, and #975/#976 obstructions. It records #978 as an independent, still-draft Λ-hyperbola/anchor interface, not a proved signed estimate. No canonical target, already established theorem, or current closed-status label is changed by this research steering.

## Retained secondary mathematical seam after the 2026-10-18 PNT-first pivot

**Historical operating authority (secondary after Oct 22):** [PNT-first signed cofactor / historical-return contract](docs/PNT_FIRST_SIGNED_COFACTOR_SEAM_2026_10_18.md). **PNT is established**, not an RH hypothesis. Use its true asymptotic/error theorem for genuine prime populations; *never* replace actual prime indicators by pointwise Li density without retaining the signed discrepancy and source weights.

For `R>=3, X=R^2-1, t_c=floor(X/c), y=R-1>=2`, set
```text
N_R(c)=pi(t_c)-pi(R-1)
Delta(t)=pi(t)-Li_2(t)
L_R=sum_(1<=c<R) mu(c)*(Li_2(t_c)-Li_2(R-1))
E_R=sum_(1<=c<R) mu(c)*(Delta(t_c)-Delta(R-1))
S_R=sum_(n<=X, P+(n)<R) mu(n)
M(X)=S_R-L_R-E_R.               // exact, NOT an estimate
```
The `c=1` term includes `Delta(X)`; variable `c` approaches `R` and produces short intervals, so fixed-cofactor PNT is NOT a uniform local estimate. Keep `p=R` when `R` prime and source-specific `p>R` adjustments. The missing **independent, all-root signed correlation bound** must pay the combined smooth/model/error and historical cross-owner source, not just `L_R` or `E_R` by triangle inequality. Source acceptance, three separate consumers (Mertens, finite A/C, original canonical VF #915), falsifiers and all seven roles are specified in the linked new contract.

The existing `PRIME_FLIP_PNT_TELESCOPE.lean`, `PRIME_FLIP_SECOND_ORDER_PNT_CLOSURE.lean`, `PrimeSievePNTCentering.lean`, genuine cofactor census, and the new #975/#976 no-go theorems are mandatory prior work. **OPEN:** the signed second-order estimate and its model payment; original #915 norm-preserving contiguous-child descent; finite A/C and RH. The previous Oct 17 global covariance benchmark remains as a supplementary sufficient route, not the team-wide mechanism selector. This is a research pivot, **not** a theorem asserting cancellation from PNT.


## Retained October 17 signed Möbius covariance benchmark (secondary research lane)

**HISTORICAL 2026-10-17 directive, superseded as the primary by the PNT-first contract above:** the team previously used [the seven-agent original-Möbius covariance contract](docs/SIGNED_MOBIUS_COVARIANCE_RH_SEAM_2026_10_17.md) as its quantitative seam. It formerly selected one common quantitative seam for all seven specialists while retaining the public `VFCanonicalSquareVonKochStatement`, the genuine masked #915 NNS source and other independent proof programs as secondary lanes.

Actual Möbius carriers (NOT Pearson/NNS coefficients):
```
D(N) = sum_{n<=N} mu(n)^2;   C(N) = sum_{1<=a<b<=N} mu(a)*mu(b);
M(N)^2 = D(N)+2*C(N);        C(N)>=-D(N)/2.
E_eps(T) = sum_{n<=T} M(n)^2/n^(2+2eps)
         = D_eps(T)+2*C_eps(T),   0<=D_eps(T)<=zeta(1+2eps).
```
The external OpenAI 7/8 zero-free theorem, accepted as an EXPLICIT hypothesis in RH_Lean's different Lean toolchain, gives the conditional **ceiling** `C(N)<=-D(N)/2+O_eta(N^(7/4+eta))` and a uniform upper bound for `C_eps(T)` when `eps>3/8`. `3/8=7/8-1/2`; neither the equality endpoint nor any `eps<3/8` follows from this input. At one fixed `eps0<3/8`, a NEW independent uniform signed bound improves zero confinement to `[1/2-eps0,1/2+eps0]` via classical weighted-L2 Mellin continuation. At EVERY `eps>0`, the criterion is RH-equivalent. Separately, a `C(N)=O_upper,eta(N^(7/4-kappa+eta))` gain with `kappa>0` improves the 7/8 exponent by `kappa/2`. A full RH-scale target is `D+2C=O_eta(N^(1+eta))`. These global identities and target statements alone are NOT independent arithmetic bounds.

Measured root/smooth `rho_R=2U_RV_R/(U_R^2+V_R^2)` is a DIFFERENT signed two-population Gram, in [-1,1] when defined. At `R=5561` rho is approximately -0.99979757; the exact equality `(1+rho_R)(U_R^2+V_R^2)=(M(R^2-1)-1)^2` plus OAI only bounds that product by `O_eta(R^(7/2+eta))`. Do NOT infer rho tending to -1, pointwise pair sign rules, or original first-bad #915 NNS payment. The arithmetic saving must come from sign-preserving ALL-pair ancestry, gcd/unshared-parity or nonlocal root/smooth / true shell bilinear mixed estimates with all N, signs, cutoffs and restoring terms.

**Formal authority snapshot:** existing on-main `RHLean/Analysis/DeterministicTGreenKuboComparison.lean`, `RHLean/Proof/SquareRootLegalAncestryGramReduction.lean`, `research/MERTENS_CONVERSE_IDENTIFICATION.lean`. PR #968 adds native weighted energy/Green--Kubo iff; PR #969 (stacked) adds the conditional OAI 7/8 transfer and root/smooth normalized Gram. Check their ACTUAL current head/CI before asserting proof status; the weighted-L2 -> Mellin analytic implication remains an explicit open Lean bridge, not a kernel-verified unconditional RH theorem. The dedicated #968 workflow originally omitted the pinned StrongPNT patches and has a fix pending exact-head check. Never accept CI-green on an unrelated workflow in its place.

**Live baseline: merged #964 on `main@fef979286efa91b23bfced46f0a8a0143b000df0`, as checked 2026-10-17.** The cross-coordinate/low-quotient section below is proposed in a subsequent research-maintenance PR; until it merges, the existing main contract prevails. Refresh live main on every run. This contract changes research direction, not any Lean definition, theorem, coefficient or proof assumption.

## Unchanged canonical object and open theorem

For x>=4, R=floor(sqrt(x)), the single public real VF is

```text
VF_can(x) = sqrt(2)
  + sum_(2<=r<R) (2*r+1)/log(r^2+r+1/2)
  + (x-R^2)/log((R^2+x)/2).
F_R = vfMidFinishedMass R.
D_can(R) = pi(R^2) - F_R - sqrt(2).
```

The public arithmetic goal remains

```text
VFCanonicalSquareVonKochStatement:
  exists C >= 0, forall R >= 2, |D_can(R)| <= C*R*log(R).
```

Read the exact [canonical interface](research/VF_CANONICAL_SQRT_TWO.lean), [criterion and consumer](research/VF_CANONICAL_SQRT_TWO_VON_KOCH.lean), [all-real quadrature](research/VF_CANONICAL_ALL_REAL_LI_O_ONE.lean), and [coordinate autopsy](research/VF_CANONICAL_SQRT_TWO_AUTOPSY_2026_10_12.md). Preserve the actual `ClassicalVonKochRHCriterion` or other explicit hypotheses of any terminal consumer.

The global VF_can-Li_2 difference is unconditionally O(1). This does not bound pi-VF_can. Li_2=int_2^x dt/log(t); principal-value li differs by a fixed constant. The sqrt(2) phase is additive and fixed, not the old exact anchor, a multiplicative scale, or a proved uniformly superior pointwise choice.

Legacy raw defect `D_raw(R)=pi(R^2)-F_R` satisfies `D_can=D_raw-sqrt(2)`. Existence of a uniform von-Koch constant is phase invariant through the compiled equivalence; a fixed-K first-bad statement or energy is not. Carry the exact correction `-2*sqrt(2)*D_raw+2` when translating squared defects. Do not modify legacy definitions or original weights.

## Active research disposition after merged #961

Read the live [agent instructions](AGENTS.md), [dynamic protocol](docs/DYNAMIC_RESEARCH_AGENTS.md), [factor-depth/cut-mode brief](docs/FACTOR_DEPTH_RESEARCH_BRIEF.md) and [Mertens budget](docs/MERTENS_AMPLIFICATION_BUDGET.md). The canonical arithmetic objective, original weights and proof consumers are unchanged.

**PROVISIONALLY SUSPEND** unmodified raw-ledger `A+B` regrouping, same-tag/fixed-cofactor matching and a target-size estimate for the complete `B_R` about the **specific smooth B*** defined by the manual cycle. The October 16 cycle reports exact cut cancellation, a root-band Mertens-prime-reciprocal mode and `B-B*` ⇔ RH. The analytic no-go/necessity statements were **paper proofs self-audited by one AI**, not independently refereed; do not upgrade them to an impossibility theorem for every cutoff, arbitrary smooth main term, nonlocal signed transport or masked/clipped first-bad source.

**Current independent candidates:** a genuine signed reduction of the full Mobius `K1/K2/K3` hyperbola floor kernel (a Type II corner is only one proposed input, requiring other terms and full-prefix coverage); a separate Nyman positive-Hilbert norm/decay theorem; and any nonlocal owner/prime input with genuinely different source information and independent quantitative payoff. Finite A/C and CORR-4 remain eligible as distinct alternatives. Retain the full physical zero-target NNS statistic, once-only occurrences, clipped masks, source/anchor restoration and all quadratic mixed terms.

A new result is credited according to exact proof status and quantifier strength, not whether it sounds closer to RH. No canonical endpoint, Mertens exponent or finite A/C bound improved in this cycle.

## Merged #964: Hecke source-payment research contract (no independent 7/8 proof)

**PR #964 was human-merged on 2026-10-17. The unchanged endpoint remains `VFCanonicalSquareVonKochStatement`.** This independent-`7/8` milestone is a benchmark for genuine arithmetic savings, NOT a new assertion of `lambda_M <= 7/8` proved by RH_Lean or an equivalent replacement of the canonical goal.

Compiled on main by #919: `a6(n)=1_(gcd(n,6)=1) * (mu*(chi_{-3}mu))(n)`, the original 36-period quotient kernel `K`, `M(X)=sum_(m<=X)a6(m)*K(floor(X/m))`. At a large split prime p>=5, `a6(p)=-2` for p=1 mod 3 and 0 for p=2 mod 3; at p^2 the respective coefficients are +1 and -1. This mod-3 character **selects** surviving first-power split primes: it does not supply an oscillating large-prime phase. The existing bounded signed Abel primitive is an exact identity, not a signed variation estimate.

**Two paid independent paper sectors, distinct carriers:**

1. `BAD_y(X)`, the Hecke norm terms divisible by p^2 for some p>y: `|BAD_y(X)|<=2X(1+log X)/y` by `|a6|<=tau`, `|K|<=2` and the prime reciprocal-square sum. With y=floor(X^(1/8)), the bound is `<=4X^(7/8)(1+log X)` for X>=256.
2. The original odd open-square VF physical weight on seats with p^2|n, p>R^(1/4): `0<=H_R^{large square}<=10 R^(7/4)/log R` (elementary paper argument, all R>=2). Original weights and seats are required; **do not identify this with the Hecke BAD carrier or count it as a bound on the whole signed original ledger**.

**Core alternatives, both exact but quantitatively unpaid:**

- `CORE_(floor(X^(1/8)))=sum_(k=0..7)(-2)^k P_k(X;y)` where distinct large primes are split and first power; completed `|CORE|=O_epsilon(X^(7/8+epsilon))` is target-equivalent, not independent progress.
- At `y=floor(sqrt X)`, `BAD_y=0` **exactly**, hence `M(X)=P_0(X;y)-2P_1(X;y)`; `P_1` is a high split-prime `q>sqrt X` sum with cofactor `s<=X/q`. It is a simpler two-layer owner/Hecke interface, but difficult cancellation may be entirely transferred to `P_0`. The exact recurrence `C_q(X)=C_(q^-)(X)-2C_(q^-)(floor(X/q))` generates the large-prime layers. Upper-half split primes `q in (X/2,X]` inject `-2` each and have no local insertion neighbour; only **nonlocal** signed cross-owner/layer response can offset their macroscopic mass.

**Stronger sufficient independent inputs (OPEN):** a uniform bound on the **complete** signed quotient bucket variation `V_X=sum_t|B_X(t)-B_X(t+1)|=O_epsilon(X^(7/8+epsilon))` gives `|M(X)|<=4V_X` through the existing signed Abel theorem. Alternatively, genuine square-shell second moment `sum_(H<=r<2H)delta_r^2=O_epsilon(H^(5/2+epsilon))` for all dyadic H yields Mertens exponent <=7/8 by Cauchy–Schwarz; it is a different, stronger sufficient condition, not the native #915 masked-source statistic. Neither is proved, and neither can be inferred from finite measurements.

**Current comparative research obligation (refined by later cross-coordinate audit):** the Coordinator compares the full nonlocal `P_0-2P_1` cofactor/owner Gram, the signed quotient-bucket variation, the seven-layer baseline, and the separate shell-energy route against full K1/K2/K3, Nyman, finite A/C. Each of the seven specialists has a specific parallel assignment in `AGENTS.md` and `docs/DYNAMIC_RESEARCH_AGENTS.md` (same PR). Prove a **new uniform signed restriction** independent of OpenAI's theorem, preserving actual coefficient, physical prime/cofactor occurrence, cutoff, restoration and full covariance; check the R=317 rank obstruction before asserting single-rectangle moment admissibility. Historical first-bad returned admission needs its separate bridge. Keep every actual mathematical/CI status precise.

**Evidence and reproducibility:** [Hecke cutoff research note](research/HECKE_SPLIT_PRIME_CUTOFF_TRADEOFF_20261016.md), [separate shell-energy mechanism](research/INDEPENDENT_SEVEN_EIGHTHS_SQUARE_SHELL_ENERGY_20261016.md), and their C++/Python scripts in PR #964. Their finite census claims are to be independently reproduced before credit. These paper sectors are not automatically Lean compiled, the independent uniform signed core remains **OPEN**, and no improvement of the canonical endpoint is claimed.

## Cross-coordinate Hecke / original smooth-transport / low quotient — proposed clarified contract

**Mandatory full detail:** [cross-coordinate seven-agent directive](docs/CROSS_COORDINATE_LOW_QUOTIENT_RESEARCH_2026_10_17.md). Before invoking any bound, compare exact source declarations and current GitHub claim/CI status. All results below are genuine integer identities or separately labeled PAPER_PROOF; the open 7/8 signed input is not implied by a scalar equality. The previous square-endpoint low/high quotient split is **already in** `research/VF_QUOTIENT_VARIATION_FIRSTBAD_ATTACK.lean`; the October 17 Census extends the high-side control to general X with a boundary correction.

**Distinguish three uses of S=A-T:** per-block odd-prime survivor census `P_R=R-C_R` (counts); signed square-prefix `M(R^2-1)=A_R-T_R` (actual Möbius); and the #919 signed four-shift Hecke functional preserving sitewise `smooth-high=sharp` (arbitrary weighted finite linearity). They are not automatically termwise or normwise identical, and none is the original #915 zero-target NNS source.

At `X=R^2-1`, the **Hecke root cutoff is R-1**, not the historical original transport cutoff R. With positive cofactor transport `T_R=sum_(R<q<=X, prime)M(floor(X/q))`, historical split/inert parts `H_R,I_R`, `A_R=sum_(m<=X,P+(m)<=R)mu(m)`, the correct exact scalar crosswalk is:
```text
M(X)=A_R-T_R=P0(X;R-1)-2P1(X;R-1).
P0(X;R-1)=A_R+H_R-I_R
           +1_(R prime)*(1+chi_{-3}(R))*M(R-1).
```
When R is a **split prime**, q=R belongs to the Hecke large-prime layer but not the historical `q>R` transform; the last correction can be nonzero. The previously stated `P0=A_R+H_R-I_R` without an endpoint was false (independent integer witnesses R=7 and R=13); it happened to survive the **inert** R=317 example. When using a matched cutoff `y=floor(sqrt X)`, the exact simpler dictionary is `M=A_y-(H_y+I_y)=P0-2H_y`, hence `P0=A_y+H_y-I_y`. These are scalar relations; any original physical occurrence/weight, returned source mask or mixed covariance identification still requires separate proof.

Define for all integers `X>=256`, `r=floor(sqrt X)`,
```text
a6(n)=1_(gcd(n,6)=1)*(mu*(chi_{-3} pointwise mu))(n),
C6(z)=sum_(m<=z)a6(m),
B_X(t)=C6(floor(X/t))-C6(floor(X/(t+1))),
D_X(t)=B_X(t)-B_X(t+1)
      =C6(floor(X/t))-2C6(floor(X/(t+1)))+C6(floor(X/(t+2))),
V_low=sum_(t<=r)|D_X(t)|,  V_high=sum_(r<t<=X)|D_X(t)|.
```
The exact coefficient `a6` and quotient kernel K are the merged #919 objects; **retain buckets where K(t)=0**. Oct 17 Census `20261017-census-2` gave the new **PAPER_PROOF / REFEREE_PENDING** general-X formula `V_high=2sum_(n<=floor(X/(r+1)))|a6(n)|-|B_X(r+1)|<=2sqrt X`. The existing compiled Abel theorem then supplies `|M(X)|<=4(V_low+V_high)`.

The true unproved **stronger sufficient** quantitative target is a *uniform in X* genuine coefficient estimate `V_low(X)=O_epsilon(X^(7/8+epsilon))`. It is not implied by `S=A-T`, scalar `P0-2P1`, period-36 mean-zero, matched/transport correlation on a different carrier, a norm bound on only positive terms, or finite Census measurements. The separately viable weaker objective is a fully source-admitted signed original first-bad payment; its consumer, missing bridges and zero-target covariance remain distinct.

**Mandatory distinct research approaches:** (a) arithmetic low-bucket hyperbolic second-difference / genuine split-inert convolution estimate (Analytic, Wheel); (b) occurrence-faithful matched born-smooth / high-prime-owner cross-coordinate mixed response **before norms** (Owner, Analytic); (c) signed-variation controls and counterexamples (Census, Referee); (d) accepted nonduplicate formalization only (Lean); (e) genuine competing full K1/K2/K3, MU-LIFT, SB-7/8, finite A/C, Nyman, original VF carrier (Coordinator). See the linked document's detailed per-role deliverables and old source index.

**Known status:** PR #964 merged, Oct 17 Wheel and Census paper identities plus separate Referee acceptance of large-square constants 3 and 51/8, and draft PR #965 formally proves **only the floor-loss step** of the tail sharpening (its BAD source bound is an explicit hypothesis). At latest observed head `209eadf4cf1ae213bee6c2a55e165e22dfa5174c` all 12 CI checks are GREEN; PR #965 was still draft and unmerged. Refresh before final. No independently proved 7/8 Mertens bound, low variation, canonical VF von-Koch estimate or RH.

## Raw factor-depth ledger and exact scope

For natural R>=3, the raw odd-seat carrier is

```text
C_R = {(r,n): 2<=r<R, r^2<n<(r+1)^2, n odd}.
w_r = (2*r+1)/(r*log(r^2+r+1/2)).
c(r,n) = w_r - 1_Prime(n).
L_R = sum_(C_R) c(r,n).
```

For odd prime tags 5<=q<R^2, let X_R(q) sum `w_floor(sqrt(p*q))` over odd primes p<q with p*q<R^2; put `Y(q)=1-w_floor(sqrt(q))`, `G_R(q)=X_R(q)-Y(q)`, and `T_R=sum_q G_R(q)`. Let H_R be the positive native weight of the remaining composite seats: squareful seats and squarefree seats with at least three prime factors. Perfect squares excluded by the strict block convention must not be silently added.

The reported exact partition is `L_R=T_R+H_R` (`20261015-census-1`, referee accepted on paper). Under these displayed endpoint conventions, telescoping prime counts gives the elementary coordinate relation `L_R=F_R-pi(R^2)+2`, hence `D_can(R)=2-sqrt(2)-L_R`. This paragraph is paper-level algebra, not a newly compiled bridge. Verify its match to native definitions before a Lean/source transfer.

Thus an O(R log R) bound for the total mismatch is the endpoint problem in these coordinates, not an independently paid new lemma. The **masked/clipped first-bad returned-pair carrier remains a separate object**: raw-seat admission or eligible ancestry is not a theorem of returned-cell admission.

The complete square is `L_R^2=T_R^2+H_R^2+2*T_R*H_R`. Keep all within-tag, cross-tag, cross-depth, anchor and restoration interactions when using the full zero-target NNS statistic. This raw square must not be silently substituted for the compressed #915 normalization. A sum of tag squares, local signs or mean-centered empirical correlations is not the global statistic.

## Merged #958: exact one-ninth support and the remaining complete complement

**PROVED_IN_LEAN_ON_MAIN (2026-10-16):** [OddResidualCofactorSupport.lean](RHLean/Proof/OddResidualCofactorSupport.lean) is merged by PR #958. The exact final theorem `RHLean.Proof.nine_mul_canonicalLargestPrimeFactor_lt_sq` says

```text
1<m, Odd(canonicalCofactor m),
IsOddFactorDepthResidual m, m<R^2
  ==> 9*canonicalLargestPrimeFactor m < R^2.
```

The residual predicate explicitly excludes primes, distinct products of two primes and prime squares. This theorem is **not** an implemented set equivalence for the paper raw `H_R`, a signed-weight bound, a returned-cell admission lemma, or a proof of the canonical endpoint statement.

**Raw-paper applications (2026-10-16 Wheel/Census/Referee):** physical positive `H_R` occurrences uniquely have `n=a*q`, odd composite `a>=9`, `q=P+(n)<R^2/9`; the upper tag sector `A_R` consists of prime tags `q>R^2/3`. Hence a tag-preserving direct `A_R`-to-`H_R` transport has no edges. Define `B_R=L_R-A_R`, **including lower tag charges and all `H_R` occurrences**; the proved leading-order statement is `A_R~ -R^2/(3*log R)` and `B_R~+R^2/(3*log R)`, not `A_R+H_R=o(R^2/log R)`. These estimates are PNT-scale only and do not yield `O(R log R)`.

For a fixed finite composite-cofactor set `S`, `H_R(S)/H_R -> 0` is a referee-accepted **PAPER_PROOF**, sharpened for fixed `a` to `H_R(a)~2*R^2/(a*log^2(R^2))`. The cofactor-depth staircase `a^(j+1)>=(R^2)^j => Omega(n)>=j+2` is also a **PAPER_PROOF**. Neither is the Lean content of #958. Reject a fixed-cofactor-only or tag-preserving mechanism **at its stated raw-carrier scope**. The post-#961 manual cycle later showed that pure `A+B` cut reassembly is an identity and provisionally suspended that route absent a genuinely new independently provable signed input; see the newer section below.

At this partition retain `L_R^2=A_R^2+B_R^2+2*A_R*B_R`. At the nested partition retain `L_R^2=T_R^2+H_R^2+2*T_R*H_R`; neither alone is the complete original zero-target NNS returned-cell source. The owner-3 `q -> 3q` distinct-semiprime crossings remain in `T_R`, never reclassify them as `H_R`. A theorem asserting the full residual is `O(R log R)` without a genuinely independent arithmetic input is `TARGET_EQUIVALENT`. MU-LIFT is a separate, still-open route.

## Merged #961 and manually reported cut-mode/Type II results

**PROVED_IN_LEAN_ON_MAIN:** [RootWallCompleteFibre.lean](RHLean/Proof/RootWallCompleteFibre.lean), PR #961 merged, certifies for prime `q>=R` the greatest-prime complete fibre below `R^2`, multiplier `a<q`, non-square property, and explicit odd-residual characterization. Merged #958 separately supplies the one-ninth support theorem. Neither certifies the paper weighted `Phi_R` identity, a native signed/covariance estimate or returned-cell admission.

**Raw `A+B` paper identity** (October 16 Owner, same-session self-audit, independently review before retirement):
```text
x = R^2
A_R = sum_(prime x/3<q<x) (w(q)-1)
B_R = F_R + 2 - pi(x/3) - sum_(prime x/3<q<x) w(q)
L_R = A_R+B_R.
```
`B_R` contains the lower-tag sector and every positive `H_R` seat. The report proposes `|B_R-B*_R|=O(R log R)` **iff RH**, for its exact `B*_R` only. This is `PAPER_PROOF / INDEPENDENT_REVIEW_REQUIRED`, **not** a new independent subgoal, all-model equivalence or Lean theorem.

**Prime reciprocal band** uses `E_prime(y)=sum_(p<=y)1/p-log(log y)-M_Meissel`, which is **not** the Mertens summatory budget `E_mu(B)`. The reported formula for `[R,2R)` is
```text
T_R-M_R^band = F_R*(E_prime(2R-1)-E_prime(R-1)) + rho_R,
rho_R = O(R/log^2 R).
```
The companion `PAPER_PROOF / INDEPENDENT_REVIEW_REQUIRED` argues via a known zeta zero that `T_R-M_R^band` is not `O(R^(3/2-delta))` for fixed positive `delta`. Analytic's extension treats specified `x^theta` bands `1/2<=theta<2/3`. This limits a **band alone relative to that prime-free model**; it is not a universal ban on joint signed cross-band cancellation or explicitly oscillatory main terms.

**Genuine-Mobius hyperbola identity:** for `N=B-1` and `B<=X<B^2`, `M(X)=2M(N)+K1-K2+K3`, with exact summands in the amplification budget. A prospective signed Type II bound for `X/H<ij<=X` within `K3` must specify `H`, all other K3 ranges, `K1/K2`, integer-pair multiplicities, source normalization, full-prefix interpolation and the true input exponent `r<2`. A formal `ij -> X/(ij)` reflection is **not** an integer-lattice involution without a proved map and boundary defects. The corner is a candidate attack, not a proved unique necessary source.

**No quantitative improvement:** canonical endpoint, full zero-target source payment, genuine-Mobius gain, finite A/C, CORR-4 and RH remain OPEN.

## Verified Mertens baseline: do not re-prove the completed coordinate map

Live source, not the overnight report's old queue, is authoritative. PRs #948-#951 and #954 are merged at the reviewed baseline; a stale PR body may still say draft/unmerged.

- [Mertens converse identification](research/MERTENS_CONVERSE_IDENTIFICATION.lean), source blob `c15bdfcb0b050b26e3f0ea54775d8fd61d8af8bb`: `growthAtMost_iff_strip`, `growthExponent_eq_rightmost` and `logLimsup_eq_rightmost` identify the independently defined arithmetic growth exponent, literal natural-number logarithmic limsup and rightmost nontrivial-zero boundary. PR #949 head `982500b01f0f008b1164a172d06d28d14f8171d0` had all ten attached workflows successful. This is the **bidirectional** identification; the converse is no longer open. It gives no new numerical value of the common boundary.
- PR #950 establishes the finite positive-amplitude/complex-strip coordinate map. Constructed strip points are not asserted to be zeta zeros; the height is supplied independently. Zero amplitudes have no finite sample coordinate, while the separate asymptotic coordinate displays `max(1,|M(n)|)` explicitly. Finite lower-cone crossings do not imply a new upper exponent bound.
- [Finite-prefix extension](research/MERTENS_FINITE_PREFIX_EXTENSION.lean), source blob `0474a156e020dd11b32a9c023cc1ac25e48195ce`: in the integer Dirichlet convolution ring, `T(a)=2a-a*a*zetaInt` and `D(a)=1-a*zetaInt` satisfy `D(T(a))=D(a)*D(a)`. Agreement below B propagates below B^2; seed-only iteration reconstructs genuine coefficients. `guarded_interval_extension` consumes an explicitly checked finite anchor margin. Neither result proves an all-scale summatory norm estimate or perpetual guard availability. PR #951's finite computational certificates are not kernel-certified numerical data, and its optimized double-loop implementation is not silently identified with the formal convolution without the stated bridge.
- Merged #954: [signed higher-order lift](research/MERTENS_HEATH_BROWN_SIGNED.lean), blob `bb028fc18b8228412dafa21f990eeb84dc376b95`, proves `heathBrownLift_agrees_below_power`, exact signed geometric/defect formulas and the quadratic Newton specialization. [Signed hyperbola](research/MERTENS_SIGNED_HYPERBOLA.lean) proves the complete finite convolution split with overlap retained. These are exact identities, not an estimate for the remaining signed rows or alternating families. Its sparse artificial-prefix control excludes scalar-prefix-only arguments for arbitrary inputs, not genuine-Mobius estimates using additional arithmetic.

A new arithmetic gain theorem would be quantitative progress. Repackaging `MertensGrowthAtMost(1/2)`, a finite-A/C bound or universal certificate preservation as an assumed input is not. There is no new unconditional seven-eighths or half-exponent estimate in these coordinate/extension results.

## Relaxed MU-LIFT quantitative target

Let `E(B)=max_(1<=n<B)|M(n)|/sqrt(n)>=1`, for integer B>=2. On one chain `B_j=B_0^(2^j)`, an independently established whole-prefix recurrence

```text
E(B_j^2) <= G_j*E(B_j)^r,
1<=r<2 fixed, G_j>=1, log G_j/log B_j -> 0
```

is sufficient. Its normalized logarithmic budget satisfies `u_(j+1)<=(r/2)*u_j+g_j/2`, so u_j->0; full-prefix interpolation yields `MertensGrowthAtMost (1/2)`. Eventual validity and any finite initial budget suffice. The paper proof, polylogarithmic accumulation, target-equivalence audit and r=2/vanishing-gap countermodels are in the [amplification budget](docs/MERTENS_AMPLIFICATION_BUDGET.md); no new Lean theorem is asserted here.

The genuine signed input to seek for each chain member B is

```text
|2*M(B-1)-Q_(B-1)(X)| <= G_j*E(B)^r*sqrt(X)
for every integer B<=X<B^2,
Q_N(X)=sum_(1<=i,j<=N)mu(i)*mu(j)*floor(X/(i*j)).
```

The old prefix is included because G_j>=1, E(B)>=1 and r>=1. An endpoint-only bound needs a separately proved interpolation. A polylogarithmic G is sufficient, not necessary; do not reject a uniform larger subpower loss. Do not infer subpower growth from finite ratios, assume the actual-gain condition, silently vary r toward two, or drop signed overlap to change the arithmetic object. If a fixed-k whole-prefix estimate is independently proved using #954, replace the threshold by r<k; the larger interval and all dependence on k must be accounted for. Consistently squared energy inequalities must be converted to their final amplitude-budget exponent before this comparison.

## Frozen #915 source and no-narrowing safeguards

For the original raw implementation in its proved range, retain

```text
m_R=(2*R+1)/log(R^2+R+1/2), w_R=m_R/R,
P_R=pi((R+1)^2)-pi(R^2),
beta_R=m_R+(1-2*w_R)*P_R,
Source(R)=D_raw(R+1)=D_raw(R)+P_R-m_R,
TotalMass(R)=(|D_raw(R)|+beta_R)^2.
```

The historical fixed-2 first-bad payment is `2*Source(R)^2 <= TotalMass(R)` **under its exact first-bad hypothesis**. Merged #939 audits this condition; it is not an independent positive covariance budget. Merged #938 proves target equivalences for signed-late correction, VF tracking and actual-prime owner-escape admissibility. Check both compiled arrows before calling any reformulation a narrower last lemma.

Do not replace compressed `|D_raw(R)|` by an uncompressed historical absolute mass without the exact lost/restored terms. Owner-cell no-independent-persistence, rank descent and Sector Six reassembly are established infrastructure on their stated carriers, not actual-source admission or the missing uniform estimate. Multi-block child runs cannot be replaced by an unsupported pointwise bad-child selector.

The paper-level original-denominator limsup obstruction `EXT-20261014-5` concerns an **unconditional all-R strict-fraction bound**, not a disproof of a conditional first-bad strategy. Preserve this distinction and its paper status. New signed mechanisms are not excluded by a technique-specific no-go.

## Retained model and local-theorem warnings

Floor-Li's bounded rounding error is by construction, not prime-counting control. Actual-prime/floor-Li, Abel, Duhamel and Volterra transports are exact identities until an independent size estimate is supplied. The continuous-Li density quadratic collision budget is finite; the naive prime-indicator version contains divergent reciprocal-prime mass. The centered sitewise scalar correction has paper asymptotic `-(1/2)*log(log X)+O(1)` (analytic-6). That refutes this local summable correction, not every response-weighted/renormalized mechanism; compare any residual logarithm with the actual permitted endpoint loss.

Local same-tag spacing, sharp four-owner packets and isolated signed inequalities retain their exact local hypotheses. They do not cover unrestricted historical descendants or survive arbitrary quadratic regrouping. The brief records mandatory small regressions and a direct full-depth census. Reuse them; do not rerun unchanged large searches merely to rediscover an accepted obstruction.

## Sufficient alternatives and history

Finite A/C remain unproved sufficient alternatives on their genuine Mertens carrier; consult [scope and assumptions audit](research/FINITE_A_C_VF_ALIGNMENT_2026_10_11.md). Their existence equivalence does not make `Gamma_R<=B*R^2*K_R` an independently known bound. Preserve native K_R, all signed cross-family terms and the actual conditional consumer. Fixed-T density/CRT or ancestry statements need a uniform transfer to growing selected carriers. CORR-4 remains optional and open; its existing conditional Stokes/remainder consumer and #797-#800 no-rediscovery restriction are unchanged.

The entire pre-update contract is preserved **byte-for-byte**, at its original root-relative link depth, in [PROOF_CONTRACT_HISTORY_2026_10_15.md](PROOF_CONTRACT_HISTORY_2026_10_15.md), blob `90510f021cf3dda5ab981fed22e7747306fa80be`. Its older 'route lock', 'binding' and 'single remaining seam' language is historical and superseded by this live portfolio; no archived prose upgrades a theorem. `CURRENT_RESEARCH_HANDOFF.md` and `RESEARCH_ROUTE_REGISTRY.md` remain detailed contextual navigation. Existing Lean source, counterexample modules, original definitions and theorem hypotheses are untouched.

**Open quantitative obligations:** canonical endpoint bound; complete-source signed payment; finite A/C; CORR-4; new uniform Mertens gain/amplitude bound. The completed bidirectional exponent identification is not on that open list. A report must distinguish independently proved structural, quantitative, finite, conditional and formal implementation progress.
