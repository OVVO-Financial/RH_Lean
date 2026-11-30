# An integral retraction on the original physical range

Date: 2026-11-30. Scope: the continuing #1216 physical attachment.

Status: uniform mathematical argument and submitted Lean proof source in
[NativePhysicalIntegralRetraction.lean](NativePhysicalIntegralRetraction.lean).
The exact finite diagnostics below supplement that argument. Hosted Lean
verification must be recorded separately; no local Lean was executed.
The qualified arithmetic attachment and independent signed estimate remain
open.

## 1. The new construction

Keep every original address in the physical interval `Omega=(L,U]`, its
nonempty layers `Omega_i`, the original Hasse translation `T`, and its
integer inverse `R`. Write `E` for layer repetition, so `J=TE` is the
existing common anchored layer frame. The original retained depth frame
is `B_D=T X_D=J diag(D) star`. The existing
[physical transport](NativePhysicalJetTransport.lean) proves `RT=TR=I`
and both squared real operator norms at most `U^4`.

Let `g_a` be a prescribed nonnegative clearing degree, monotone in the
genuine prime-exponent profile: if `e_a<=e_b`, then `g_a<=g_b`. This
includes the existing paired Fourier degree

    g_a = (2 e_a(t) q + e_a(t) - q)_+.

Choose an actual address `sigma_i` attaining the greatest degree in each
layer; no address is inserted or removed. Let `S_g` read these addresses
and let `C_g=E S_g` copy their values through their respective layers.
Thus `S_g E=I` and `C_g^2=C_g`. Define

    K_g = S_g R,
    Q_g = J K_g = T C_g R.

All these matrices are integral. Direct multiplication proves

    K_g J=I,   Q_g^2=Q_g,   image(Q_g)=image(J),
    Q_g B_D=B_D                                           (1)

for **every** original depth profile `D`. In particular, the construction
does not depend on the signed depth difference or the target bound.
It uses the common anchored range but leaves all original retained star
columns, their rank, and their existing anchors unchanged. One-layer
blocks are included; their separate arithmetic scalar remains in the
complete certificate.

The Lean declarations `maxAddress`, `retraction_idempotent`,
`retraction_range`, and `retraction_columns` implement these statements
on the actual `Address (bands h v)` type. The maximum is the attained
finite supremum already used by `RetainedDegree.layer_dvd_iff`.

## 2. The original weighted clearing lattice is preserved

For an integer level `N`, put

    L_g(N)={z in Z^Omega : N^(g_a) divides z_a for every a}.

Every nonzero Hasse matrix entry `T_s(a,b)` satisfies `e_a<=e_b`.
Therefore `N^(g_a)` divides each term `T_s(a,b) z_b` whenever
`z` belongs to `L_g(N)`. This holds for both `s=1` and `s=-1`, so

    T L_g(N)=L_g(N),   R L_g(N)=L_g(N).

Maximality of `sigma_i` gives `g_a<=g_(sigma_i)` for `a` in its layer.
Copying that coordinate therefore also preserves the original lattice.
Consequently

    Q_g L_g(N) = image(J) intersect L_g(N).                (2)

The reverse inclusion uses `Q_g z=z` on `image(J)`; there is no extra
denominator or finite index. This is stronger than multiplying the
orthogonal projector by its Gram discriminant. It is proved by
`translation_cleared`, `retraction_cleared`, and
`retraction_cleared_range`. The theorem `paired_retraction_cleared`
discharges monotonicity for the actual paired degree using the original
factorization profile at a genuine prime axis; it has no monotonicity
assumption left for the caller.

Equation (2) concerns the common primitive layer range. It does not
assert that every output lies in the specified retained depth lattice
`B_D Z^r`. At the original pairwise-coprime prime-power depths that
star lattice is primitive, as its existing integral left inverse proves;
the anchored full-rank amplitude lattice has its separate index.
The retained intersection with degree clearing still has the
root constraint and index established in
[NativeRetainedDegreePreimage.lean](NativeRetainedDegreePreimage.lean).
Since (1) fixes `B_D`, this construction does not change that preimage or
pay its existing index for free.

The construction uses one prescribed scalar grading. It does not imply
that one selection preserves each of several incomparable grading
lattices separately. For a finite family of requirements at the same
level, however, their intersection is exactly `L_g(N)` for the
coordinatewise maximum grading `g`; if the original gradings are
monotone, so is that maximum. Applying the construction to this maximum
therefore preserves the joint requirements without strengthening them.
No analogous conclusion about distinct individual lattices is inferred.
For the displayed paired degree the axis and number of Fourier pairs
remain exactly those of the existing preimage construction.

## 3. The full retained coefficient table survives contragredient projection

For any integral test matrix `Y`, equation (1) gives

    (Q_g^T Y)^T B_D = Y^T Q_g B_D = Y^T B_D.             (3)

This is equality of every entry of the full table, before taking its
determinant. It uses all original rows, all retained columns and their
original amplitudes. The theorem `dual_retained_pairing` proves (3).
The new tests are integral at every finite place because `Q_g` is an
integer matrix. The coefficient attachment's `rowPair_eq` then preserves
the same nominal coefficient multiplier on each of these entries,
including both character readings. No factorial, class multiplier or
determinant-rank factor is erased.

There is also a concrete full-rank integral dual at the original coprime
prime-power depths. The existing `physical_lift_left_inverse` supplies
`Y B_D=I`; replacing it by `Y Q_g` gives
`(Y Q_g) B_D=I` and `(Y Q_g) Q_g=Y Q_g`. The new theorem
`exists_retracted_integral_dual` constructs that witness, so passing to
the selected dual range loses none of the original retained directions.
The previous real norm of the integral dual is still its actual norm;
this observation does not assign it an inexpensive one.

Over the rationals, the transpose also preserves the dual graded
lattice `L_g(N)^vee=diag(N^(-g)) Z^Omega` when `N` is nonzero. Indeed,
writing `D_g=diag(N^g)`, the proven integrality of
`D_g^(-1) Q_g D_g` implies integrality of its transpose
`D_g Q_g^T D_g^(-1)`. This dual-lattice statement is a direct consequence,
not an assertion that `Q_g^T` preserves the same primal grading.

## 4. The independent real price

The copying map obeys

    ||C_g||^2 <= max_i |Omega_i| <= |Omega| <= U.

The Lean proof uses the sufficient direct bound `|Omega|`, by bounding
each copied squared coordinate by the original total energy. Together
with the existing Hasse bounds this gives

    ||Q_g||^2 <= U^4 U U^4 = U^9.                       (4)

The declaration `retraction_energy` proves (4) in the original counting
metric. The transpose has the same real Euclidean operator norm.
For a rank-`k` test frame its squared Gram determinant can therefore
increase by at most `U^(9k)`, or its logarithmic covolume by at most
`(9/2) k log U`. If its rank drops, the Gram determinant is zero;
no positive-rank theorem is inferred for arbitrary test frames.

For the retained physical frame itself the cost is exactly zero:
`Q_g B_D=B_D`, so neither its Gram matrix nor its determinant changes.
The bound in (4) is needed for transformed tests or other vectors, not
as a fictional new cost on fixed physical rows. On the original
incidence population, the existing bound
`sum r_block <= k |tops| |P|` would convert this particular test-norm
cost under the original factor `6/(c k |tops|)` to at most
`27 |P| log U/c`, when a common endpoint bound `U` is valid. This is
an explicit allowance, not an assertion that an unmatched source
budget has already been discharged.

## 5. Why this is not the orthogonal projector

Let `P=J(J^T J)^(-1)J^T` be the original orthogonal projector. Both
operators have the same image, hence

    P Q_g=Q_g,   Q_g P=P.

Usually `Q_g` is not symmetric. In the existing three-address example,
with addresses `1,2,3`, layers `{2,3},{1}`, and degrees `g=(0,2,0)`,
the attained maxima select addresses `2` and `1`. The new matrix is

    Q_g = [[1,1,-1], [0,1,0], [0,1,0]].

The vector `y=(0,0,1)` belongs to `L_g(7)`. Here
`Q_g y=(-1,0,0)` still belongs to that lattice, whereas the old
discriminant-cleared orthogonal output `2P y=(0,1,1)` does not.
Thus (2) resolves the weighted physical retraction problem that the
orthogonal counterexample exposed.

This does **not** license replacing an orthogonal projector inside an
arithmetic theorem that specifically requires one. The equality
`B_D^T Q_g^T Y=B_D^T Y` is the allowed replacement at the coefficient
table, and (4) is its norm price. It does not imply equality of the
ordinary Gram matrix of `Y` and that of `Q_g^T Y`, nor an isometry or
an unproved spectral bound.

## 6. The remaining arithmetic condition

An external qualified test lies in the specific tested subspace built
from the source finite idempotent, Hecke-polynomial kernel and unwanted
lift complement. The construction above establishes integral physical
representatives and exact physical readings. It does not show that
`Q_g^T` preserves that source tested subspace, or identify its rows with
the actual short-form image.

For a tested subspace `V`, invariance of dual tests would require
`Q_g^T V subset V`, equivalently `Q_g(V^perp) subset V^perp` in the
fixed complex Hilbert realization. That condition must be derived from
the actual arithmetic maps. It cannot be inferred from integer entries,
idempotence, common physical range, or (3). The joint inclusion in
section 22.6 of the
[theta attachment](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md)
also retains its original short-module index and comparison scalar.

The useful advance is an explicit integral, degree-preserving physical
retraction with a proved norm price and an unchanged complete coefficient
table. It removes a physical projection obstruction while making the
remaining qualified arithmetic compatibility precise. It proves no new
RH criterion and changes no production acceptance gate.

## 7. Exact regression

The deterministic regression
[check_native_integral_retraction.py](../scripts/research/check_native_integral_retraction.py)
uses genuine Hasse matrices on complete consecutive physical intervals,
including nonzero lower endpoints and one-layer blocks. For each actual
paired degree it checks the integral left inverse, idempotence, common
range, unchanged retained columns, transpose pairing, primal and dual
graded integrality, and the exact rational positive-semidefinite norm
bound. It also reproduces the explicit failure of orthogonal graded
projection and the successful integral retraction on the same addresses.

These finite checks do not prove an asymptotic signed bound, qualify a
source test form, or replace hosted Lean verification.
