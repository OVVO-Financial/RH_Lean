# Exact signed Chebyshev repair and the source gain/index economy

This is a paper deduction on the original physical population and the
simultaneously rounded calibrated integer of
[NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129](NATIVE_CHEBYSHEV_COMPLEMENTARY_ROUNDING_20261129.md).
It makes explicit how the pinned nonterminal source estimate supplies a
cheap *signed* repair without requiring a cheap path in the complementary
graph. No source replay success, native-only gain estimate, or production
RH closure is claimed.

**Subsequent verification, 30 November 2026.** The closed source producer
and original native complete-window return were independently replayed at
`b30fbd9f5796e843641b31a7e0cb69b4c216aaa2`. The additional direct
closed psi error bound passed at
`930b8eac5a7dca8c828be05a2b74c26336a81586`. These later checks verify
the source input used by this paper deduction; they do not claim a new
Lean theorem for J^sharp or an independent native gain construction.
See the [source verification record](SOURCE_FORWARD_HEIGHT_CONSTRUCTION_20261129.md)
and [direct Chebyshev/Li return](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md)
for the current scope and exact receipts.

## 1. The signed integer repair exists without a flow assumption

Keep the original x,m,c,J_new, h_p=v_p(J_new), and complete P* (served
and unserved). Set d_p=floor(cx/p)-c on P*, and define the actual integers

\[
 A=\prod_{p\in P^*}p^{(d_p-h_p)_+},\qquad
 B=\prod_{p\in P^*}p^{(h_p-d_p)_+}.
\]

They are coprime, B divides J_new, and

\[
 J^\sharp=(J_{\rm new}/B)A\in\mathbb Z_{>0}.
\]

For every p in P*, v_p(J^sharp)=d_p; at every other prime its valuation
is unchanged. This is exact signed multiplication/division, not just
multiplication by A. It preserves the entire low-prime part of the
integer. The resulting integer need not itself be representable by
the original complementary split allocations; no such flow claim is
needed for the following comparison with the already constructed native
depths.

Using the exact simultaneous-rounding valuation formula,

\[
 \frac{\log(J^\sharp/J_{\rm new})}{c}
 =-\sum_{p\in P^*} E(p/m)\log p+O(\sqrt x)
 =S(x)-M(x)+O(\sqrt x).
\]

The first error follows from the per-prime bound 2/c+4/p (with the
endpoint truncation at m), Chebyshev theta(x)=O(x), and
sum_{p<=x}log(p)/p=O(log x). The second is the existing complete
fractional divisor comparison. In particular log J^sharp/c equals
S(x)+O(sqrt(x)), since log J_new/c=M(x)+O(sqrt(x)).

There is an even more direct exact relation to the old physical
comparison. Keep the already constructed

\[
 u_p=\lfloor d_p/6\rfloor,\quad
 v_p^*=\lfloor(h_p-1)_+/6\rfloor,\quad
 \beta_p=d_p-u_p,\quad\alpha_p=d_p-v_p^*.
\]

For R_new=product_{P*} p^(beta_p-alpha_p), the literal factorization gives

\[
 v_p((A/B) R_{\rm new}^6)=(d_p-6u_p)-(h_p-6v_p^*).
\]

The first remainder is in [0,5], the second in [0,6]. Hence

\[
 |\log(A/B)+6\log R_{\rm new}|\le6\vartheta(x).
\]

After division by c this is O(sqrt(x)), and keeps the original
physical half-capacity, determinant ratios, rank and complete unserved
scalar ledger. No need to realize the whole integer J^sharp by new
physical rows: the original two depth profiles already read the signed
repair, to the displayed fixed rounding allowance.

## 2. What the pinned arithmetic producer supplies

At compact source pin 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Columns/LocalStatement.lean, Data.exists_indexDvd_Bmu_divisible
constructs, for each prime p, a submodule S of the actual integral
columns such that IndexDvd(integralColumns,S,p^l) with
l <= allowedLoss(p)*finrank(Column), and for every good datum and
every twist prime to p, for ramified phi in S,

\[
 p^{-\beta} B_\mu(\vartheta,\Psi)\phi\ \text{is integral}
 \quad(\beta<\operatorname{gain}(p)-\operatorname{allowedLoss}(p)+1)
\]

where gain is taken to be zero outside the specified nonsplit set.
Thus the local gain is genuine divisibility of a constructed map;
the index is charged only for the allowed loss, not the entire gain.
New/Endgame/ShortAndEnough.lean, Data.short_forms, chooses the
common rational multiplier with exponent
floor(allowedLoss(p)-gain(p)), and the same gain/loss data yield
both the all-conjugate shortness bound and the uniform IndexLe
by IndexDvd.sup. This is not the claim that a rational number of
assigned valuations can be chosen: that part is elementary.

Theorem B obtains nearly full rank from these *same* short maps.
The forward height completes only k=d-n missing directions, and
the reciprocal height is on that same actual fitted family.
With H=mainHeight, L=logB*budget, D=rowDim, m_src=number of lifts,
the source integral_forms_long and exists_family_covolumeSq_le give

\[
 D(H-3L)\le V+2\delta,\qquad
 V\le n(H-m_{\rm src}\operatorname{remainder}+L).
\]

The original rank quota and loss budget yield
m_src*remainder <= logB^2*budget (star_inequality).
The square-root saving comes from m_src>=sqrt(x), not from merely
taking the floor of a prime-dependent rational multiplier.
The source analytic primeError concerns nonsplit classes, not
directly our unweighted high-prime flow. The existing native
principal transfer is essential for changing the reading.

## 3. Apply the existing native return, not the terminal RH theorem

RHLean/Analysis/AlpogeNativeBoundHandoff.lean defines statementOCGz
literally as S(x)-M(x), and proves its equality with the native
arithmetic source. The existing
scripts/alpoge_forward_height/NativeForwardHeightCut.lean.in
proves smallEpsilonWindow_of_forward and
principalCyclic_and_NNS_of_forward; the absolute real estimate
is obtained inside the latter from principalGz_abs_le_of_zero_exclusion
applied to principal_ne_zero forward. Thus the source's forward
comparison, with its original nonterminal hypotheses proved,
supplies for every 0<eps<1/4 one C_eps valid for all real x>=2:

\[
 |S(x)-M(x)|\le C_\varepsilon x^{1/2+\varepsilon}.
\]

This follows via the already implemented spectral return, without
using the terminal RiemannHypothesis declaration. Consequently the
actual integer repair has

\[
 |\log(A/B)|/c\le C'_\varepsilon x^{1/2+\varepsilon},\qquad
 \log J^\sharp/c\le M(x)+C''_\varepsilon x^{1/2+\varepsilon}.
\]

The preceding exact R_new identity gives the required signed bound
on the original native determinant ledger at the same scale.
The constants do not depend on the window location. There is no
new analytic target or conditional Lean interface here: this is
a paper application of the existing source comparison and return.

The source-derived proof text for the exact forward comparison
already exists in SourceForwardHeightConstruction.lean.in and its
return in SourceForwardHeightReturn.lean.in. At the time of this
note its isolated hosted replay is not certified. The native
acceptance target must not be changed to regard the source return
as a proof of the independent physical attachment.

## 4. Exact restriction on a native scalar-gain shortcut

The graph construction and Hasse transport are integrally reversible,
but that by itself cannot replace the source gain theorem.

For one block of d distinct owner-prime powers D_i and rank r=d-1
star matrix X with rows D_i times the standard incidence rows,
omit any owner row j. The resulting minor has determinant
+/-product_{i != j}D_i. For each prime p, choose j to omit the
only possible nonunit depth; if none exists choose any j.
The minor is a p-unit. Repeating band rows keeps this minor
(select one actual address in each nonempty nonpivot layer);
the integral invertible Hasse map preserves its unit-minor ideal.

Thus the actual retained star matrix, both before and after Hasse,
has an integral left inverse locally at every prime. If g>=0 is an
integer and O is a DVR over that prime with uniformizer pi, then

\[
 \{u\in O^r:\pi^{-g}TXu\in O^\Omega\}=\pi^gO^r.
\]

The proof is immediate by applying that local integral left inverse;
the converse follows from integral entries. The local index length
is exactly r*g. Over Z_p take pi=p. So no source-style scalar
division by p^g on these bare primitive retained rows can have
allowed loss much smaller than g per row. It would pay the entire
gain again. Restricting to the owner layer may exhibit the desired
power of p, but has at most one row direction and does not supply a
full-rank gain. In the source, the divisibility theorem applies
to the actual chain map B_mu before the uniform normalization,
not to a bare primitive incidence lattice.

This is an exact obstruction to that shortcut, not a counterexample
to the source or to all native maps. The right native use of our
coefficient and Fourier/jet machinery is to construct the gain-bearing
operator on the actual retained family BEFORE division, with a
genuine uniform small-index preimage. Any proposed such operator
must also have the corresponding measured norm and fitted reciprocal
reading. Merely multiplying a primitive frame by the desired prime
power and then dividing it out gives no signed economy.

The immediate benefit of sections 1--3 is that an independently
proved economic bound on an additional complementary graph flow
is not needed to apply the actual source estimate to our existing
native signed certificate. The open native-only part is supplying
that bound without substituting the external arithmetic chain.
