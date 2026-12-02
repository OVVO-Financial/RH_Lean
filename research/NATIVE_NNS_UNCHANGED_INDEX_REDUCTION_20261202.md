# NNS source compression: unchanged finite index

## Result and scope

The source-facing integral-span argument now reuses `Data.short_forms`
instead of copying its rational normalization, seesaw, short-form construction,
and local Hecke divisibility proof. Its theorem statement is byte-identical
to the previous statement. The proof body is five lines instead of thirty-five
(thirty-one noncomment lines). The integer-matrix corollary is four lines
instead of five and directly reuses the same source theorem.

The reusable step has an explicit proof, with hosted verification pending:

\[
 D.\operatorname{IndexLe}(z,\delta),\qquad
 y_j\in\operatorname{span}_{\mathbb Z}\{z_i\}
 \quad\Longrightarrow\quad D.\operatorname{IndexLe}(y,\delta).
\]

In particular, arbitrary rectangular integer recombinations cost no additional
finite index. The full file grows from 146 to 208 lines because it now proves
the general transport once. This is a reduction in duplicated arithmetic
reasoning and a stronger reusable interface, not a total line-count reduction
or deletion of the arithmetic supplier from the terminal proof.

Implementation: [SourceShortFormIntegralSpan.lean.in](../scripts/alpoge_forward_height/SourceShortFormIntegralSpan.lean.in).

Hosted verification is being performed on the isolated
`research/nns-index-reduction-1216` branch. The production candidate on #1216
remains `c7e366b1afd4124cadd7de8b31c3fb2261b696cc`; its automated proof checks
have passed, while independent human mathematical review remains pending.
This note does not approve or merge that candidate.

## 1. The exact unchanged-index argument

Recall that `D.IndexLe z δ` supplies one function
\(e:\mathbb N\to\mathbb R\) satisfying

\[
 \sum_{l\in U} e_l\le\delta
 \qquad\text{for every finite set }U,
\]

and, at every original prime, embedding and eligible twist, a clearing matrix
\(u\) whose determinant has norm at least \(\exp(-e_l)\). Its recombined rows
are integral after the actual map \(D.\Theta_\vartheta\).

Fix one such place and put \(O=\mathrm{embValRing}_\iota\). For
\(z=(z_1,\ldots,z_m)\), define

\[
 T:O^m\longrightarrow D.\mathrm{rows},\qquad
 T(c)=\sum_i c_i z_i,
 \qquad
 N=(D.\Theta_\vartheta)^{-1}(\mathrm{integralForms}_\iota).
\]

The old clearing condition says that every row of \(u\) maps into \(N\).
Equivalently,

\[
 \operatorname{im}(u^{\mathsf T})\subseteq T^{-1}N.
\]

Apply the source valuation-ring lemma `IndexDvd.of_det_dvd` with
\(A=u^{\mathsf T}\) and divisor \(\det u\). Its determinant condition follows
from \(\det(u^{\mathsf T})=\det u\). Then push the resulting `IndexDvd`
statement through \(T\). It controls the entire \(O\)-span of the original
family, with the same divisor \(\det u\).

Every target vector in the integer span belongs to that \(O\)-span. For the
whole finite target family, `IndexDvd` therefore produces one square matrix
\(v\) with

\[
 \det v\mid\det u,
 \qquad
 D.\Theta_\vartheta\left(\sum_j v_{ij}y_j\right)
 \in\mathrm{integralForms}_\iota.
\]

The divisor direction is essential. Write \(\det u=\det v\,a\), with
\(a\in O\). Since \(|\iota(a)|\le1\),

\[
 e^{-e_l}\le|\iota(\det u)|\le|\iota(\det v)|.
\]

Use the original function \(e\) at every place. Its finite-sum bound is
unchanged. No factor depending on the output rank, the number of coefficients,
or their sizes enters this finite-place estimate. Empty and dependent target
families are included; no invertibility assumption on the recombination is
used.

The implementation separates this into:

- `indexDvd_span_of_clearing_matrix`: a clearing matrix controls the full span;
- `indexLe_of_mem_int_span`: reuse the same all-place allowance;
- `indexLe_integer_recombination`: the arbitrary rectangular matrix corollary.

## 2. Reuse the source producer once

Let

\[
 S_t=\{B_s\varphi:s\in t,\ \varphi\in D.\mathrm{integralRamified}\}.
\]

Given finitely many \(y_j\in\operatorname{span}_{\mathbb Z}S_t\), choose all
the finite supports needed for their expressions and combine them into one
finite family \(z_i\in S_t\). This happens before choosing any index allowance.
Then use the original `Data.short_forms` once on the entire family \(z\), and
apply unchanged-index transport to \(y\).

The actual replacement body is:

```lean
  obtain ⟨q, q0, B, hB, hS, hI⟩ := D.short_forms
  refine ⟨q, q0, B, hB, hS, ?_⟩
  intro t n y hy
  obtain ⟨m, z, hz, hyz⟩ := exists_finite_span_family hy
  exact indexLe_of_mem_int_span (hI t m z hz) hyz
```

Thus the rational normalizer, projected Poincare maps, and original short
spanning set are precisely those already constructed by the source. The
allowance is still

\[
 |t|\,\dim_{\mathbb C}D.\mathrm{Column}\,D.\mathrm{budget}.
\]

Choosing a separate allowance for each output row would not justify this
conclusion. The common finite-family choice is the quantifier-sensitive step.

The provenance audit now requires `Data.short_forms`, the new transport lemmas,
and the original arithmetic leaves. It continues to forbid the original
forward-height theorem and terminal RH/GRH suppliers, and its full kernel
closure audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## 3. The signed cancellation that is preserved

Use the source notation

\[
 d=D.\mathrm{rowDim},\quad H=D.\mathrm{mainHeight},\quad
 \mathcal B=D.\mathrm{budget},\quad L=(\log b)\mathcal B,
 \quad \mathcal R=D.\mathrm{remainder}.
\]

The supplied argument compares one retained family from both sides:

\[
 d(H-3L)\le V+2\delta,
 \qquad V\le n(H-m\mathcal R+L).
\]

The same family satisfies

\[
 (1-4b^{-2})d\le n\le d,
 \qquad \delta\le5d\log(1+b^2)\mathcal B.
\]

Put \(h=H-m\mathcal R+L\). The established magnitude estimate gives
\(-h\le b^2x^{99}\). Consequently

\[
 \begin{aligned}
 d(H-3L)
 &\le nh+2\delta\\
 &=dh+(d-n)(-h)+2\delta\\
 &\le d\bigl(H-m\mathcal R+L+4x^{99}
                  +10\log(1+b^2)\mathcal B\bigr).
 \end{aligned}
\]

Since \(d>0\), cancel the common \(H\) and divide by \(d\):

\[
 m\mathcal R\le4L+4x^{99}+10\log(1+b^2)\mathcal B
 \le(\log b)^2\mathcal B.
\]

This is the source's main-term cancellation for its weighted nonsplit-prime
residual. The short-form norm already contains \(-m\mathcal R\); the lower
determinant supplies the matching main amount. The replacement keeps the
finite-index term \(\delta\) unchanged in this calculation. Section 5 records
the existing analytic return to the original native signed sources; no
identity between \(D.\mathrm{remainder}\) and the frozen native residual is
being asserted here.

Source: [ForwardHeightSpine.lean](../vendor/alpoge_forward_height/ForwardHeightSpine.lean),
`Data.integral_forms_long_of_forward`, `Data.exists_family_covolumeSq_le`,
and `star_inequality_of_forward`.

## 4. Four sectors: restrict before estimating

For

\[
 \mathcal O(M,X)=\frac12
 \begin{pmatrix}M+X&M-X\\M-X&M+X\end{pmatrix},
\]

the exact restriction to the signed graph is

\[
 \mathcal O(M,X)(v,-v)=(Xv,-Xv).
\]

At infinite places one may use the isometric inclusion
\(J_-v=2^{-1/2}(v,-v)\). For every compatible translation \(\rho(s)\),

\[
 J_-^*\mathcal O(M,X)^*\operatorname{diag}(\rho(s),\rho(s))
       \mathcal O(M,X)J_-=X^*\rho(s)X.
\]

This transports the signed mixed moment before taking its Hilbert--Schmidt
norm. A bound on the total doubled Gram would also contain the unrelated
unsigned contribution and does not replace this restriction.

At finite places use the integral graph \(\{(v,-v)\}\), with first-coordinate
projection as its integral inverse. It is primitive, being the kernel of
the surjection \((v,w)\mapsto v+w\). The graph restriction introduces no
factor of two into the finite index. It does not assert that the normalized
Hadamard change of coordinates is integral at two.
The original paired-determinant charge \(2\delta\) remains; this observation
prevents an additional charge from the sign lift.

For the actual source map, the first- and mixed-moment estimates yield, for
every target subspace \(F\), a translate satisfying

\[
 \dim B_s^{-1}F\le
 d_{\rm col}\left(\frac{1+\phi}{2}+\frac{19}{2}b^{-4}\right),
 \qquad \phi=\frac{\dim F}{d_{\rm row}}.
\]

The constant comes from

\[
 5\epsilon+\sqrt{(1+9\epsilon)\phi}
 \le\frac{1+\phi}{2}+\frac{19}{2}\epsilon.
\]

This all-subspace assertion is what permits the original few-translates
selection and its logarithmic index budget. A total-orbit effective-rank
estimate alone is weaker. Reusing the existing selection requires an actual
identification of the signed mixed kernel with the source kernel; the
four-sector algebra by itself does not identify the native and source lattices.

Source: [Moments.lean](../vendor/alpoge_forward_height/New/Filling/Moments.lean),
[OneDeterminant.lean](../vendor/alpoge_forward_height/New/Heights/OneDeterminant.lean),
and [NativeSignSchurHandoff.lean](NativeSignSchurHandoff.lean).

## 5. Existing NNS, Chebyshev, and original high-residual constraints

These scalar conclusions are already supplied. They are constraints on a
replacement, not new assumptions to be independently re-proved before using
the source-derived argument.

The closed source return supplies the complete Chebyshev error for \(x\ge2\)

\[
 |\psi(x)-x|\le C_\psi\sqrt{x}(1+\log x)^2.
\]

Its exact centered-tail identity gives the following paper-level sharp
consequence for \(x\ge2\); this reduction does not add a new Lean declaration
for the explicit logarithmic polynomial:

\[
 G_z(x)=-x\int_x^\infty\frac{\psi(t)-t}{t^2}\,dt,
 \qquad
 |G_z(x)|\le2C_\psi\sqrt{x}
              \bigl((\log x)^2+6\log x+13\bigr).
\]

At integer endpoints \(N\ge2\), the existing NNS identity is

\[
 \frac{G_z(N)}N=U_N-L_N+H_N-\log N+\gamma.
\]

It therefore controls the signed difference directly. The supplied theorem
states the following for \(0<\epsilon<1/4\):

\[
 U_N\le L_N+\log N-H_N-\gamma+C_\epsilon N^{-1/2+\epsilon}.
\]

For arbitrary \(\epsilon>0\), apply that theorem with
\(\min(\epsilon,1/8)\) and use \(N\ge2\). No zero-loss endpoint is asserted.

Once the Chebyshev estimate is supplied, this downstream NNS step needs no
additional height construction. A proposal to remove height from the source
producer itself must still replace the argument that supplied Chebyshev.

### The original rounded certificate already suffices at the target exponent

This shortcut is already recorded in the November 28--30 notes, particularly
the uniform statement in §19.2 of the theta-jet attachment note and the
Chebyshev return in the November 30 note. It is a baseline to reuse, not a
new result of this refactor.

For the original coordinatewise-rounded certificate, the existing paper
comparison has the weaker, sufficient allowance

\[
 \left|G_z(x)+\frac6{c(x)}\log R_{\rm full}(x)\right|
 \le K\sqrt{x}\log(2x)
\]

for all sufficiently large real \(x\), with one fixed \(K\). Keep its actual
original exponents and population. Since \(x\ge2\), the sharp tail bound
above gives

\[
 \left|\frac6{c(x)}\log R_{\rm full}(x)\right|
 \le(26C_\psi+K)\sqrt{x}(1+\log x)^2.
\]

Here \((\log x)^2+6\log x+13\le13(1+\log x)^2\), and
\(\log(2x)\le(1+\log x)^2\). For every \(\epsilon>0\), the elementary
bound \((1+\log x)^2\le(1+2/\epsilon)^2x^\epsilon\) then supplies the
original \(x^{1/2+\epsilon}\) window scale.

Thus the stronger simultaneous rounding used to define \(J_{\rm new}\) and
obtain an \(O(\sqrt{x})\) calibration error can be omitted when the objective
is this exponent or the \(\sqrt{x}\log^2x\) bound. Its extra logarithmic
saving is unnecessary for either conclusion. It remains a separate task if
the requested object is specifically the new integer \(J_{\rm new}\) and its
exact new exponents. This does not improve the old certificate's calibration
error to \(O(\sqrt{x})\).

This is a simplification of the downstream paper argument. Formalizing the
old deterministic calibration remains necessary before claiming a new Lean
theorem for this physical certificate. The existing `nativeRounded_total`
rounds the log-weighted residual itself, and cannot be substituted for the
integer-valued prime-exponent construction.

References: [original complete population, §5](NATIVE_SPARSE_ANCHOR_GLOBAL_HEIGHT_20261128.md),
[uniform real calibration and source return, §19](NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md),
and [the established Chebyshev return](NATIVE_CHEBYSHEV_LI_FAN_VON_KOCH_20261130.md).

The original high residual has its separate exact return. At its unchanged
threshold \(R\ge56\), put \(X_R=R^2-1\). Then

\[
 S_R=A_R-T_R=M(X_R),\qquad |S_R+F_R|\le10R.
\]

The already-supplied Mertens estimate, with loss \(\epsilon/2\) at \(X_R\),
gives

\[
 |F_R|\le10R+|M(R^2-1)|\le(C_{\epsilon/2}+10)R^{1+\epsilon}.
\]

The complete signed source is retained before its norm is taken. No separate
bound for \(A_R\) and \(T_R\) is inserted.

Sources: [SourceForwardHeightReturn.lean.in](../scripts/alpoge_forward_height/SourceForwardHeightReturn.lean.in),
[NativeForwardHeightCut.lean](../RHLean/Analysis/AlpogeThin/NativeForwardHeightCut.lean),
and [SourceMertensFrozenReturn.lean](../RHLean/Analysis/AlpogeThin/SourceMertensFrozenReturn.lean).

## 6. Exact power traces: what must be controlled

For a finite high-prime set, let \(U_p\) be the cyclic permutation restricted
to its nonconstant subspace. For any fixed finite exponent profile
\(\delta_p=\beta_p-\alpha_p\) and \(0<r<1\),

\[
 \operatorname{tr}(U_p^j)=p\mathbf1_{p\mid j}-1,
 \qquad \det(I-rU_p)=\frac{1-r^p}{1-r}.
\]

Writing

\[
 \Delta_j=\sum_p\delta_p\operatorname{tr}(U_p^j),
 \qquad R_{\rm new}=\prod_p p^{\delta_p},
\]

the exact representation is

\[
 \log R_{\rm new}
 =-\lim_{r\uparrow1}\sum_{j\ge1}\frac{r^j}{j}\Delta_j.
\]

Thus a trace replacement has a concrete signed, weighted boundary expression
to explain. A radius-one statement for these cycles is already true and does
not control this logarithmic ratio. For example, \(\delta_p=1\),
\(\delta_q=-1\) makes all traces with \(j<\min(p,q)\) vanish while
\(\log R_{\rm new}=\log(p/q)\). This example diagnoses information lost by
truncating the traces; it is not asserted to be an admissible profile of the
actual NNS construction. The observation concerns that fixed cyclic
representation, not all possible arithmetic power-trace constructions.

For the actual prescribed arithmetic profile \(\delta_p=\beta_p-\alpha_p\),
the established calibrated NNS bound constrains the complete logarithmic
expression. It is not a bound for arbitrary exponent profiles. A shorter
trace proof must preserve that signed information in its actual arithmetic
count or bound; an unsigned norm bound is insufficient.

## 7. What has and has not been replaced

The concrete change removes a duplicated source arithmetic producer and
proves that integral-span recovery incurs no additional finite-place cost.
It preserves every prime, embedding, eligible twist, and the original
summable allowance.

Integer recombination can still change rank and Archimedean norms. Those
must be measured on the actual recombined family. The new lemma does not
assert that arbitrary native Hasse rows already lie in the source short-form
lattice, nor that arbitrary retained Gram determinants inherit the full
source inverse-height estimate.

The next native substitution is therefore precisely an actual restricted
lattice and mixed-pairing comparison, with its rank and norm costs. It is not
a request for another independent scalar NNS, Chebyshev, or original
high-residual bound.
