# A quantitative dimension bound for the actual good-form endpoint

## Result and status

At the pinned upstream source revision
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, let

\[
d=\dim_{\mathbf C}\operatorname{goodForms}(W_m),\qquad
M=\dim_{\mathbf C}\operatorname{principalForms}(W_m),\qquad
\varepsilon=b^{-4}.
\]

The first and second moment estimates already proved for the source Poincare
map imply the following additional finite-dimensional inequality:

\[
\boxed{\quad
\frac dM\ge
\alpha_b:=\frac{(1-5\varepsilon)^2}{1+9\varepsilon}
\ge 1-19\varepsilon.
\quad}                                                    \tag{1}
\]

The source has \(b\ge1000\), so all denominators and the first-moment lower
bound used below are positive. In particular,

\[
\boxed{\quad
\frac Md\le\frac{1+9b^{-4}}{(1-5b^{-4})^2}
\le\frac1{1-19b^{-4}}.
\quad}                                                    \tag{2}
\]

This is a complete paper derivation from the actual supplied source
estimates. It is not a separately named or replayed Lean theorem in the
inspected files. No local Lean invocation and no remote mutation was used.
The dimension conclusion is stronger than the previously extracted bound

\[
d\ge(1/2-b^{-2})\dim\operatorname{Column}.
\]

That weaker bound follows from `ramifiedColumns_fill_rows` with the zero
subspace, but compares a different ambient space. The proof here compares
the precise principal-form space on \(W_m\).

## 1. Exact source objects and normalizations

Put \(S=D.\mathrm{filling}\), and let

\[
\begin{aligned}
C&=S.\mathrm{columnDim}
  =\#S.\mathrm{Classes}\,\#S.\mathrm{BesselCoord},\\
q&=\#G,\\
B&=S.\mathrm{besselDegree}\,\mathrm{mass}(E,r).
\end{aligned}
\]

Here \(G\) is the actual finite level group, identified with
`S.GRes` by currying the chosen places. All sums over \(G\) below are
unnormalized sums, with exactly \(q\) summands. The compact setup defines

\[
S.\mathrm{mainEnergy}=C^2/B.                         \tag{3}
\]

Let \(V=\operatorname{principalForms}(Y_0)\), with its source Petersson
inner product, and let \(\rho:G\to U(V)\) be the source level action.
Let \(Q:\mathbf C^C\to V\) be the unnormalized Poincare map in the
specified column coordinates. Its actual unfolding identity is

\[
\langle\rho(s)Qe_y,Qe_x\rangle
=c\,\mathrm{amplitudeSum}(x,s,y),
\qquad c=\operatorname{vol}(\text{principal level})>0.
\]

With \(\nu=S.\mathrm{unipCovolume}>0\), define

\[
P=(c\nu)^{-1/2}Q.
\]

Then the matrix entries are exactly

\[
\langle\rho(s)Pe_y,Pe_x\rangle
=\nu^{-1}\mathrm{amplitudeSum}(x,s,y).          \tag{4}
\]

This is the normalization used in the compact proof of
`Filling.Fits.exists_translate_finrank_comap_le`: it chooses a real \(t\)
with \(t^2c\nu=1\) and puts \(P=tQ\). The original source names the same
normalization `Data.poincareScale` and `Data.scaledPoincare`.

Let \(R\) be the orthogonal projection onto the actual good forms on
\(Y_0\). It is the representation of the source central projection
\(e_0\). It commutes with every \(\rho(s)\). Its rank is \(d\), because
the proved transfer theorem identifies the good-form dimensions on
\(Y_0\) and \(W_m\).

There is no assumption that \(P\) is an isometry or that its rank equals
\(C\). Only its actual normalized first and second moments are used.
The source column space is nonzero; the compact proof of
`Data.finrank_rows_ne_zero` explicitly uses
`D.columnCoords.nontrivial`. Thus \(C>0\), as needed when cancelling
\(C^2\).

## 2. The two supplied estimates

### 2.1 The first moment on the good part

The existing estimates give

\[
\|RP\|_{\mathrm{HS}}^2\ge(1-5\varepsilon)C.        \tag{5}
\]

The original source explicitly states the stronger subspace version as
`Data.isNearIsometry_e₀_comp_scaledPoincare`:

\[
\|RP\operatorname{pr}_U\|_{\mathrm{HS}}^2
\ge\dim U-5b^{-4}C.
\]

Taking \(U=\mathbf C^C\) gives (5).

The identical constants can be read directly from the compact source:

1. `Filling.amplitudeSum_besselS_one` makes the Bessel-subgroup contribution
   to \(P^*P\) exactly the identity. `Filling.sum_norm_amplitudeSum_le`
   with the identity central projection bounds the sum of the Euclidean
   row norms of the complementary matrix by \(\varepsilon C\).
   In particular,
   \[
   \operatorname{tr}(P^*P)\ge(1-\varepsilon)C.
   \]
2. For each of the **two** level-prime factors, put
   \(R_i=\rho(g_i)\), extended to the full product group. The source
   hypothesis is
   \(\Re(1-g_i)(1)\le b^{-8}/2\).
   `Filling.re_trace_besselS_le` bounds the Bessel-subgroup trace of
   \(1-R_i\) by \(\varepsilon C\), while
   `Filling.sum_norm_amplitudeSum_le` bounds its complementary trace by
   another \(\varepsilon C\). Therefore
   \[
   0\le\operatorname{tr}\bigl(P^*(1-R_i)P\bigr)
   \le2\varepsilon C.
   \]
3. The two projections commute, and \(R=R_0R_1\). The elementary positive
   operator inequality
   \[
   1-R_0R_1\le(1-R_0)+(1-R_1)
   \]
   yields a total loss at most \(4\varepsilon C\). Subtracting it from
   the previous \(1-\varepsilon\) estimate gives (5).

The compact proof records step 2 in `hb'`, and its final use of the
nonnegative product of the two bad projections is exactly step 3.

### 2.2 The second moment, with the group factor checked

The actual estimate is

\[
\sum_{s\in G}\|P^*\rho(s)P\|_{\mathrm{HS}}^2
\le(1+9\varepsilon)\frac{C^2}{B}.                \tag{6}
\]

There is **no additional \(q\)** on the right-hand side of this
unnormalized sum. The original source states precisely this in
`Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le`, with
`mainSecondMoment = C^2/B`.

In the compact source, `Filling.energy` in `SchurTest.lean` is defined by

\[
\mathrm{energy}(A,\Omega)
=\nu^{-2}\sum_{c,c'}\sum_{s\in\Omega}\|A(c,s,c')\|^2.
\]

Equation (4) therefore identifies the singleton energy with the squared
Hilbert-Schmidt norm in (6). The coefficient
\(\Theta(s)=\|P^*\rho(s)P\|_{\mathrm{HS}}^2\) has positive type, using
the orbit of the positive operator \(PP^*\) in Hilbert-Schmidt space.
`Filling.sum_le_of_positive_type` with its selected-place set empty gives

\[
\sum_s\Theta(s)\le(1+9b^{-4})S.\mathrm{mainEnergy},
\]

which is (6). This is also the precise specialization used inside
`Filling.Fits.exists_translate_finrank_comap_le` before it inserts the
upper bound for the dimension of the rows.

## 3. A finite-group rank lemma

The following argument is independent of the arithmetic construction.

Let a finite group of order \(q\) act unitarily on a finite-dimensional
Hilbert space \(V\), let \(R\) be a commuting orthogonal projection of
rank \(d\), and let \(P:\mathbf C^C\to V\) be any linear map. Define

\[
A=\sum_{g\in G}\rho(g)PP^*\rho(g)^*.
\]

Then \(A\) is positive and self-adjoint, and

\[
\operatorname{tr}(RA)
=q\operatorname{tr}(RPP^*)
=q\|RP\|_{\mathrm{HS}}^2.                         \tag{7}
\]

The first equality uses \(\rho(g)^*R\rho(g)=R\). The second uses
\(R^2=R=R^*\), so
\(\operatorname{tr}(RPP^*)=\operatorname{tr}(P^*RP)=\|RP\|_{\rm HS}^2\).

Expanding the square of \(A\) and using cyclicity of trace gives

\[
\begin{aligned}
\|A\|_{\mathrm{HS}}^2
&=\sum_{g,h}\operatorname{tr}
 \bigl(\rho(g)PP^*\rho(g)^*\rho(h)PP^*\rho(h)^*\bigr)\\
&=q\sum_{s\in G}\|P^*\rho(s)P\|_{\mathrm{HS}}^2.  \tag{8}
\end{aligned}
\]

For each \(s=g^{-1}h\), exactly \(q\) ordered pairs \((g,h)\) occur.
The adjoint/inverse in the trace expression does not change the norm:
\(\|P^*\rho(s^{-1})P\|_{\rm HS}=\|(P^*\rho(s)P)^*\|_{\rm HS}\).

Hilbert-Schmidt Cauchy-Schwarz, together with
\(\|R\|_{\mathrm{HS}}^2=d\), gives

\[
\bigl(q\|RP\|_{\mathrm{HS}}^2\bigr)^2
 =|\operatorname{tr}(RA)|^2
 \le d\,q\sum_s\|P^*\rho(s)P\|_{\mathrm{HS}}^2.    \tag{9}
\]

Substitute (5) and (6). Since \(1-5\varepsilon>0\), both sides of (5)
can be squared in this direction. After cancelling \(qC^2>0\),

\[
d\ge qB\frac{(1-5\varepsilon)^2}{1+9\varepsilon}.  \tag{10}
\]

The elementary comparison

\[
(1-5\varepsilon)^2
 -(1-19\varepsilon)(1+9\varepsilon)=196\varepsilon^2\ge0
\]

proves the second inequality of (1).

## 4. Why the exact principal-form dimension is \(qB\)

This identification does not assume that every relevant stabilizer at
maximal level is trivial. The chosen **principal level** is free, and
the source supplies exactly the class-number and formal-degree
calculation needed there.

The original source's `Data.finrank_principalForms_spaceW` proves

\[
M=q\,\mathrm{mass}(E,r)
 \prod_v\mathrm{formalDegree}(\mathrm{toHCParam}(1,\mathrm{paramW}(v))).
\]

In the very next theorem,
`Data.targetDim_le_card_mul_besselDegree_mul_mass`, the named local fact
`h_deg` proves equality of that product with
`D.filling.besselDegree`, using the actual discrete-series Bessel degree
formula and the source gap hypothesis. Thus

\[
M=qB.                                                   \tag{11}
\]

The compact source implements the same equality as the rewriting portion
of `Data.finrank_rows_le_mass`. Its only inequality is the initial
`Submodule.finrank_le`, comparing good forms to all principal forms on
\(W_m\). The subsequent calculation is equality throughout:

- `Space.algFormEquiv` identifies definite principal forms with the
  algebraic form space;
- `finrank_levelSpace_smoothFormRep` uses the proven freeness of the
  principal level;
- `card_classes_eq_classSum`, `classSum_one_of_le`, and
  `relIndex_levelOf` give the finite-group index times the standard mass;
- `classSum_stdRatPoints_eq_mass` identifies that standard mass;
- `Module.finrank_pi`, `h.prod_formalDegree`, and
  `Orbital.harish_chandra_degree_and_orbital` identify the fiber
  dimension with `besselDegree`.

No comparison between the Column space and principal forms is needed.
The source identity
`Data.finrank_rows_eq_finrank_goodForms` supplies
\(d=\dim\operatorname{goodForms}(W_m)\), and (10)+(11) proves (1).

## 5. Consequence for a whole-space Gram determinant estimate

If an independent determinant argument for the actual \(M\)-dimensional
principal-form space gives a selected-subspace height bound of the form

\[
H(U)\le \frac Md\,L,
\qquad U=\operatorname{goodForms}(W_m),
\]

then this new dimension deduction replaces the unknown ratio by

\[
H(U)\le
\frac{1+9b^{-4}}{(1-5b^{-4})^2}\,L.                       \tag{12}
\]

The source's central good projection and the endpoint's population have
not been changed. The exact height notion, lattice saturation, exterior
power metric, and all finite-place denominator factors remain separate
obligations of the determinant argument; (12) resolves the dimension
ratio alone.

It would be incorrect to obtain (1) merely from a small regular
representation share of bad types. Here it follows because the actual
Poincare vectors retain almost all their mass under the good projection
and their group orbit has the sharp second moment (6). Those two
statements provide the information about this specific representation.

## 6. Exact source locations and a minimal formalization plan

All links below are pinned to the examined revision.

| Input or conclusion | Primary source |
|---|---|
| `columnDim`, `mainEnergy`, `besselDegree` | [compact Filling/Setup.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean) |
| Normalized matrix coefficients | [compact Filling/PoincareSeries.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/PoincareSeries.lean), `Filling.Fits.petersson_poincare`; normalization is in the proof of `Fits.exists_translate_finrank_comap_le` |
| Identity Bessel term | [compact Filling/AmplitudeSums.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/AmplitudeSums.lean), `Filling.amplitudeSum_besselS_one` |
| Exact energy normalization | [compact Filling/SchurTest.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/SchurTest.lean), `Filling.energy` |
| First and second moment ingredients | [compact Filling/Moments.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean), `Filling.re_trace_besselS_le`, `Filling.sum_norm_amplitudeSum_le`, `Filling.sum_le_of_positive_type`, proof of `Filling.Fits.exists_translate_finrank_comap_le` |
| Actual application to source good forms | [compact Filling/FillingTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean), `Data.ramifiedColumns_fill_rows` |
| Good dimension transfer | [compact Trace/GoodFormTransfer.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodFormTransfer.lean), `Data.finrank_rows_eq_finrank_goodForms` |
| Principal dimension calculation | [compact Filling/RowDimension.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/RowDimension.lean), equality calculation inside `Data.finrank_rows_le_mass` |
| Individually named versions of both moment estimates and the principal dimension equality | [original Spanning/SecondMoment/SpanningTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean), `Data.isNearIsometry_e₀_comp_scaledPoincare`, `Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le`, `Data.finrank_principalForms_spaceW`, and `h_deg` inside `Data.targetDim_le_card_mul_besselDegree_mul_mass` |

The original and compact source trees use different names for a few
objects: `chosenGL`/`G`, `sourceDim`/`columnDim`,
`mainSecondMoment`/`mainEnergy`, and `targetDim`/`rowDim`. The proof above
was checked against each normalization; it does not import a theorem
across the two Lean namespaces by a presumed definitional equality.

A minimal compact formalization would:

1. Extract the exact principal dimension equality from the existing
   rewriting proof in `RowDimension.lean`.
2. Package (5) and (6) as named lemmas from the already used statements
   in `Moments.lean`, without changing the Poincare scale.
3. Prove the finite-group Hilbert-Schmidt identities (7) and (8) and the
   rank consequence (9), then instantiate with the same representation
   and central projection already used in `FillingTheorem.lean`.

This uses the existing source estimates as supplied. It does not prove
the larger requested native arithmetic construction by itself.
