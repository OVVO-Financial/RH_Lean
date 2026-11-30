# Exact relative spectrum on the original anchored physical family

Date: 2026-11-30. Scope: #1216, following source head
`d981dc2169af4f63f4bed6e5153bccbe6d9f43af`.

Status: uniform finite-dimensional paper proofs, with exact rational
diagnostics. No new Lean theorem, arithmetic comparison with an external
family, or independent signed prime bound is claimed here. The separate
source-derived return keeps its existing verification status.

The common-range argument previously identified the relative determinant.
This continuation constructs the full relative operator on that same range,
computes every coefficient of its characteristic polynomial and every
positive power trace, and transports them to every original physical
address. Its quotient spectrum is a positive compression of the literal
depth ratios. This also permits an exact test of whether a trace comparison
can be substituted for the measured Gram comparison: in general it cannot.

## 1. The operator is on the existing physical family

Use the notation of
[the common-range construction](NATIVE_COMMON_RANGE_ARITHMETIC_ATTACHMENT_20261129.md).
There are `d >= 1` nonempty physical layers, the complete original address
set has size `m`, `E` repeats layer amplitudes, and `T` is the actual
prime-exponent Hasse translation. Put

\[
 J=TE,\qquad H=J^T J>0,\qquad
 A_D=[\mathbf1,\operatorname{diag}(D)\operatorname{star}],\qquad U_D=JA_D.
\]

All `D_i,E_i` below are positive depths; to avoid confusing the depth
profile `E_i` with the repetition matrix, the latter occurs only inside
`J`. The anchored amplitude is the existing `TrueZeroSchur.amplitude`;
its non-anchor columns are literally the original star columns, by
`anchoredColumns_star`. Its positive determinant is

\[
 a_D=\det A_D=\sum_i\prod_{j\ne i}D_j.
\]

Define, without an assumed arithmetic comparison,

\[
 C=A_DA_E^{-1},\qquad r_i=D_i/E_i,\qquad
 t_i=1/E_i,\quad S=\sum_i t_i,\quad w_i=t_i/S.
\]

Then

\[
 \boxed{C=\operatorname{diag}(r)+(\mathbf1-r)w^T},\qquad
 C\mathbf1=\mathbf1.                                      \tag{1.1}
\]

To prove this, the anchor coefficient of a vector `u` in the `A_E`
basis is `a=w^T u`, since its star part has `t`-weighted sum zero.
The other coefficients are `(u_i-a)/E_i` for `i>0`. Replacing that
basis by `A_D` therefore sends `u` to
`diag(r)(u-a 1)+a 1`, proving (1.1).
In particular, this relative operator changes one actual profile to the
other. It is not an arbitrarily chosen matrix encoding their determinants.

For integer depths the original amplitude index clears it:

\[
 a_E C=A_D\operatorname{adj}(A_E)\in M_d(\mathbf Z).       \tag{1.2}
\]

This is a sufficient denominator; it need not be the minimal one. It
does not assert that `a_E` is within the original height allowance.

Choose one existing address in every layer, let `S_0` be its coordinate
selector, and put `L=S_0T^{-1}`. Then `L` is integral and `LJ=I_d`.
The same argument works for the degree-maximizing selector in the
[integral retraction construction](NATIVE_PHYSICAL_INTEGRAL_RETRACTION_20261130.md).
On the complete physical address space define

\[
 \mathscr C=JCL.
\]

It satisfies

\[
 \mathscr C U_E=U_D,\quad \mathscr C J=JC,\quad
 \mathscr C^k=JC^kL\quad(k\ge1),\quad
 \operatorname{tr}\mathscr C^k=\operatorname{tr}C^k.       \tag{1.3}
\]

Indeed `LJ=I` proves the power identity by induction, and rectangular
trace cyclicity proves its trace. The whole address space is the direct
sum `range(J) + ker(L)`; `mathscr C` is `C` on the first summand and
zero on the second. Consequently

\[
 \det(zI_m-\mathscr C)=z^{m-d}\det(zI_d-C),\qquad
 \det(I_m-z\mathscr C)=\det(I_d-zC).                    \tag{1.4}
\]

Every original address remains present. The `m-d` zero modes are
explicit, and (1.2) clears `mathscr C` without an additional index.
The reduced determinant is taken on the existing anchored range of
dimension `d`; it is not the zero ordinary determinant on all `m`
addresses when `m>d`.

The original rational operator can still have a growing denominator
under iteration. For example, `D=(2,9)`, `Edepth=(4,3)` gives
`tr(C^k)=1+(11/7)^k`, of exact denominator `7^k`. The integral
rectangular transport adds no denominator; it does not replace that
original power denominator by one fixed clearing integer.

## 2. Exact characteristic polynomial and the retained quotient

Write

\[
 p(z)=\sum_i w_i\prod_{j\ne i}(z-r_j).
\]

The complete characteristic polynomial is

\[
 \boxed{\det(zI-C)=(z-1)p(z).}                          \tag{2.1}
\]

For `z` different from all `r_i`, the determinant lemma applied to
(1.1) gives

\[
 \det(zI-C)=\prod_i(z-r_i)
 \left(1-\sum_i\frac{w_i(1-r_i)}{z-r_i}\right)
 =(z-1)\prod_i(z-r_i)\sum_i\frac{w_i}{z-r_i}.
\]

Both sides are polynomials, so the identity holds at the excluded
values as well, including repeated depth ratios. No division by a
difference of ratios is part of (2.1).

The factor `z-1` is exactly the existing anchor. Let

\[
 V=\{v:w^Tv=0\},\quad P=I-\mathbf1w^T,\quad
 \langle u,v\rangle_w=\sum_i w_i u_i v_i.
\]

The positive weights sum to one. Thus `P` is orthogonal projection
onto `V` for this displayed metric. Identifying the quotient by the
anchor with `V`, the induced operator is

\[
 B=(P\operatorname{diag}(r))|_V.                        \tag{2.2}
\]

It is self-adjoint and positive in that metric, since for `u,v` in `V`,

\[
 \langle u,Bv\rangle_w=\sum_i w_i r_i u_i v_i.
\]

Its characteristic polynomial is `p`. Therefore, with the ratios
sorted increasingly and multiplicities kept, its `d-1` eigenvalues obey

\[
 r_{(j)}\le\lambda_j\le r_{(j+1)},\qquad 1\le j<d.    \tag{2.3}
\]

This is the ordinary min-max interlacing for the codimension-one
compression of the positive diagonal operator, after the isometry
`v -> diag(sqrt(w))v`. It retains the full quotient rank `d-1`.
The original physical Hasse Gram `H` has not been replaced by this
auxiliary metric in any determinant or norm estimate.

The full `C` need not be diagonalizable: the fixed anchor can have a
nontrivial extension by a quotient eigenvalue `1`. Section 6 gives an
example within the literal physical construction. Positivity and
self-adjointness in (2.2) are statements about the quotient operator.

## 3. All powers and all exterior powers are explicit

Set `mu_k = sum_i w_i r_i^k`, so `mu_0=1`. In formal power series,

\[
 \det(I-zC)=(1-z)\prod_i(1-zr_i)M(z),\qquad
 M(z)=\sum_i\frac{w_i}{1-zr_i}=\sum_{k\ge0}\mu_kz^k.    \tag{3.1}
\]

There is no analytic convergence assumption in this identity. Define
rational coefficients recursively by

\[
 q_k=k\mu_k-\sum_{j=1}^{k-1}q_j\mu_{k-j}\quad(k\ge1).
\]

The recurrence is the coefficient identity for `z M'(z)/M(z)`. Taking
the logarithmic derivative of (3.1) gives the exact trace producer

\[
 \boxed{\operatorname{tr}C^k
 =1+\sum_i r_i^k-q_k
 =1+\operatorname{tr}B^k\quad(k\ge1).}                \tag{3.2}
\]

For example,

\[
 q_1=\mu_1,\quad q_2=2\mu_2-\mu_1^2,\quad
 q_3=3\mu_3-3\mu_1\mu_2+\mu_1^3.
\]

Equation (1.3) gives exactly the same powers on the complete original
physical address space with one fixed operator, one fixed retraction,
and no growing transport denominator. Tensor powers introduce no
additional arithmetic identity: their traces are powers of these
already computed traces.

For exterior powers put

\[
 e_k^{\rm quot}=\sum_iw_i e_k(r_1,\ldots,\widehat r_i,\ldots,r_d),
 \quad e_{-1}^{\rm quot}=e_d^{\rm quot}=0.
\]

Then at the unchanged anchored rank

\[
 \operatorname{tr}(\bigwedge^k C)
 =e_k^{\rm quot}+e_{k-1}^{\rm quot},\qquad 0\le k\le d. \tag{3.3}
\]

This follows by taking coefficients in (2.1). In particular all
these coefficients are positive except the specified out-of-range
terms. The top exterior power preserves the signed logarithmic
information exactly:

\[
 \det C
 =\left(\prod_i r_i\right)\sum_i\frac{w_i}{r_i}
 =\frac{a_D}{a_E},\qquad
 \log\det C=\sum_i\log r_i+
              \log\left(\sum_iw_i/r_i\right).         \tag{3.4}
\]

The last correction is between `-log(max r)` and `-log(min r)`.
Thus the complete trace/exterior calculation recovers the exact
existing determinant and its independently priced normal correction.
It does not improve that signed bound by itself.

For the inverse, exchange `D` and `E`. The reciprocal ratios have
the necessarily changed weights

\[
 r_i'=1/r_i,\qquad w_i'=
 \frac{w_i/r_i}{\sum_jw_j/r_j}.                        \tag{3.5}
\]

The same formulas compute every power trace of `C^{-1}`. Using
`1/r_i` with the original weights would generally be incorrect.

## 4. The compression correction is not a removable positive multiset

Interlacing is weaker than the submultiset inclusion used in the
external Ramanujan-Petersson assembly. In general the eigenvalues of
`B` are new interlaced values, not a selection of the `r_i`.
The difference of their first two power traces is

\[
 \sum_i r_i-\operatorname{tr}B=\mu_1,\qquad
 \sum_i r_i^2-\operatorname{tr}B^2=2\mu_2-\mu_1^2.
\]

Deleting one spectral root of value `mu_1` would give second-power
difference `mu_1^2`. The discrepancy is `2 Var_w(r)`, strictly
positive whenever the ratios are nonconstant. For example, with
`D=(3,5,7)` and `E=(1,1,1)`, the quotient polynomial is

\[
 p(z)=z^2-10z+71/3,
\]

and neither of its two roots is one of `3,5,7`. There is no positive
one-root multiset that can be canceled to obtain all powers of this
compression. Positive power-trace differences alone do not supply
the exact common `bigMain` submultiset of the external proof.

The correction also has a precise exponential scale. Interlacing gives

\[
 (\min_i r_i)^k\le q_k\le(\max_i r_i)^k.
\]

If `r_* = max_i r_i` has multiplicity `ell` among the original ratios,
it has multiplicity exactly `ell-1` in `p`: factor out
`(z-r_*)^(ell-1)` in its displayed formula and evaluate the remaining
factor at `r_*`. The result is the strictly positive sum of the
maximal weights times the positive product over the smaller ratios.
Consequently

\[
 \lim_{k\to\infty}\frac{q_k}{r_*^k}=1.                 \tag{4.1}
\]

Thus this single compression correction cannot be absorbed into a
fixed polynomial-in-`k` error times `rho^k` with `rho<r_*`. A small
rank difference does not make its complete-power error inexpensive.
This identifies the exact term an additional arithmetic comparison
would have to cancel or bound at its original scale.

## 5. Relation to the actual relative Gram and four-sector pairing

Keep the actual `H=J^T J`. The positive relative Gram is

\[
 A=(A_E^T H A_E)^{-1}(A_D^T H A_D).
\]

It is similar to `H^{-1}C^T H C`; consequently

\[
 \det A=(\det C)^2.                                  \tag{5.1}
\]

The eigenvalues of `A` are the squares of the singular values of `C`
in the physical `H` metric. The eigenvalues of `C` in (2.1) do not,
in general, give those singular values. In particular the valid
positive-relative-Gram argument in
[the Ramanujan-Petersson audit](RAMANUJAN_PETERSSON_NATIVE_COMPARISON_20261130.md#3-why-the-power-sum-method-is-enough-without-an-ambient-isometry)
cannot replace its operator `A` by the operator `C` in (3.2).

One necessary obstruction is explicit:

\[
 \lambda_{\max}(A)\ge\rho(C)^2
 =\max(1,\lambda_{d-1})^2
 \ge\max(1,r_{(d-1)})^2\quad(d\ge2).                 \tag{5.2}
\]

The first inequality is spectral radius bounded by operator norm
in the physical metric, and the last is (2.3). This is a diagnostic
on the actual chosen depths. It is not an assertion that arbitrary
test profiles belong to the calibrated factorial population.

For the existing four-sector observation with the same unsigned
profile on both sides, the fixed sum/difference decomposition gives
the relative map `diag(I_d,C)` on the two anchored ranges. It adds
`d` to every positive power trace and leaves the determinant ratio
unchanged. Its inverse uses (3.5). The factors of two in an integral
sum/difference change remain part of the original local normalization;
the spectral decomposition does not remove them.

## 6. Exact physical counterexample to exchanging trace and Gram bounds

Take `r=1`, `h(0)=2`, `h(1)=1`, `v=0` in the literal `bands`
definition. Then `S_0={2}`, `S_1={1}`. Order the complete physical
addresses by the actual integers `1,2`. The repetition and genuine
prime-exponent Hasse matrices are

\[
 E=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 T=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
 J=TE=\begin{pmatrix}1&1\\1&0\end{pmatrix},\quad
 H=J^T J=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
\]

Use the distinct-prime depth profiles `D=(2^3,3)=(8,3)` and
`Edepth=(2,3^2)=(2,9)`. Their actual amplitudes and relative operator
are

\[
 A_D=\begin{pmatrix}1&-8\\1&3\end{pmatrix},\quad
 A_E=\begin{pmatrix}1&-2\\1&9\end{pmatrix},\quad
 C=\frac1{11}\begin{pmatrix}17&-6\\6&5\end{pmatrix}.
\]

Here `a_D=a_E=11`, `C` is not the identity, and `(C-I)^2=0`.
Therefore every positive power has trace exactly `2`, and every
eigenvalue is `1`. On the same physical family, however,

\[
 H^{-1}C^T H C=
 \frac1{121}\begin{pmatrix}943&-162\\-1068&199\end{pmatrix},\qquad
 \operatorname{tr}A=\frac{1142}{121}>2,\quad\det A=1.
\]

Its largest eigenvalue is greater than one. Complete power traces
of the relative frame map can thus agree with the identity while
the measured relative Gram has a large singular-value distortion.
No artificial diagonal metric or different population occurs here.

This small band example tests a uniform matrix inference; it is not
claimed to be an actual calibrated factorial window. The structural
failure persists for every positive physical `J^T J`: a nonidentity
unipotent operator cannot be unitary in a positive definite metric.
For the same two-layer depth profiles one may, for example, take
`h=(128,256/3)` and `v=0`, giving all original addresses `1,...,128`.
The numerical first-prime layer parameters `p=(2,3)`, `x=4`, `b=64`
and both top heights `a_i=256` satisfy the displayed size and
separation inequalities of `firstPrime_slots`. This observation
does not assert the remaining host/fitting or calibrated-profile
conditions; it shows the mismatch is independent of tiny layer size.

## 7. Consequence for the continued attack

There is now an explicit all-power producer on the unchanged native
anchored family, including its full physical transport, reciprocal
and exterior powers. It gives the common determinant without an
ambient isometry. The complete positive-relative-Gram comparison
still needs its actual adjoint/qualified arithmetic attachment, or
a separate direct estimate of the signed determinant.

Neither tensoring (3.2) nor taking exterior powers supplies new
arithmetic cancellation: every resulting coefficient is already
determined by the literal ratios and the same anchor correction
in (3.4). An external arithmetic comparison would have to prove an
additional equality for the actual positive Gram powers, or for
the determinant with all signed factors and finite-place costs
preserved. It cannot be supplied by treating the interlacing
correction as a positive submultiset or by ignoring nonnormality.

At `d=1`, the quotient has dimension zero, `C=(1)`, and all formulas
above still hold. The complete certificate's separate rank-zero
normal factors remain as in the existing ledger. No conclusion
about them follows from the trivial anchored matrix.

## 8. Exact diagnostic receipt

Run:

```bash
python scripts/research/check_native_anchored_spectrum.py
```

The companion diagnostic checks 32 complete physical profiles,
including a single layer, coincident profiles, nonzero lower
endpoints, and repeated eigenvalues. It checks the actual integral
Hasse retraction, relative operator and denominator, full characteristic
polynomial, positive quotient metric, all eight tested power traces,
reciprocal weights, every exterior-power trace, and the original
relative Gram determinant. It includes the exact Jordan/Gram
counterexample and the failed positive-submultiset cancellation.

Observed totals: 256 positive-power trace checks, 122 exterior-power
trace checks, 32 checks each of the five profile-level identities,
and three counterchecks; 541 reported checks grouped by these mathematical
identities. These finite rational diagnostics supplement the proofs
above; they do not prove a bound on the actual complete arithmetic
windows. No Lean was run locally.
