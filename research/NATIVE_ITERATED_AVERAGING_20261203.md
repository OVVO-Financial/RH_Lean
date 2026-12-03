# Iterated scale aggregation: quantitative saving and the variable-order trap

Date: 2026-12-03. Further paper analysis for the native NNS attack.
This is a paper analysis, not a new Lean verification receipt. It supplements
[NATIVE_FOURTH_POWER_SIGNED_LEDGER_20261203.md](NATIVE_FOURTH_POWER_SIGNED_LEDGER_20261203.md)
and uses exactly its calibrated residual E from the original complete native profiles.

## Findings

* Every fixed number k of scale integrations preserves the arithmetic
  mode and leaves genuine positive and negative prime bills of order X.
* The constants shrink polynomially in k. More precisely, they are
  Theta(k^(-r/2)), where r is the first nonzero logarithmic moment of E.
* This prime-bill asymptotic remains uniform when k<=c log X with fixed
  0<c<1. In that range the cost is at least X divided by a fixed power of
  log X, so denominator positivity gives no square-root saving.
* A much larger variable order **can make the entire absolute bill tiny**.
  With k=ceil(4 log X), a factorial bound gives O(X^-0.545...) for every
  bounded E, independently of primes or cancellation.
* That last fact does not prove RH: it also suppresses a function with
  explicit poles of real part 3/4. The fixed-order Mellin implication no
  longer applies. Endpoint polynomial terms, calibration errors, and
  discrete iteration coefficients must not be treated as fixed constants.
* The same loss of information can occur for the exact inclusive discrete
  averages, with rational weights and a fixed starting index. Thus it is
  not merely an artifact of replacing a discrete construction by an integral.

These are restrictions on particular proposed arguments. They do not rule
out a new variable-order analytic theorem with suitable normalization and
additional hypotheses, nor a richer signed source/subspace construction.

## 1. Definitions and exact convolution model

Let a=1/6. The actual calibrated E satisfies E(t)=0 for t>=a,
E(t)=O(t) at zero, integral_0^a E=0, and E is nonzero and continuous.
It is bounded. Define

    F_0=E,
    F_k(t)=integral_t^a F_{k-1}(u) du/u,      0<t<a,
    F_k(t)=0,                               t>=a.

For k>=1, finite repeated integration gives the exact formula

    F_k(t)=1/(k-1)! integral_t^a
              E(u) [log(u/t)]^(k-1) du/u.                 (1.1)

For k>=2, F_k need not be bounded at zero. This does not cause an
integrability problem: its growth there is at most a polynomial in log(1/t).

Make the logarithmic change of variables

    f(s)=a exp(-s) E(a exp(-s)),           s>=0,
    f_k(s)=a exp(-s) F_k(a exp(-s)),
    h_k(s)=exp(-s)s^(k-1)/(k-1)!,         s>=0,

and extend these functions by zero to negative arguments. Then

    f_k=f*h_k,                            k>=1,            (1.2)
    integral_0^a |F_k(t)|dt=||f_k||_1.                     (1.3)

The density h_k is Gamma(k,1), the k-fold convolution of exp(-s) on
the positive half-line. The actual bound E(t)=O(t) gives
|f(s)|<=C exp(-2s). All its absolute moments are finite and its Laplace
transform is analytic in a neighborhood of zero.

Since integral f=integral E=0, every f_k has zero integral. It is
nonzero: convolution multiplies the Laplace transform by (1+z)^-k,
which cannot annihilate a nonzero analytic transform. Thus

    kappa_k=(1/2)||f_k||_1
           =integral (F_k)_+ = integral (F_k)_- >0.        (1.4)

Convolution with a probability density contracts L1. In fact the
contraction is strict here: the positive and negative parts of a nonzero
zero-mass f_k both have positive measure, and convolution with exp(-s)
overlaps them on a set of positive measure. Hence

    0<kappa_{k+1}<kappa_k.

This is a real improvement in the constant, with all signs retained.

## 2. An elementary explicit O(k^-1/2) bound

Write M_1=integral_0^infinity s|f(s)|ds. Because integral f=0,

    f*h_k = integral f(v)[h_k(.-v)-h_k(.)]dv.

For k>=2, h_k has an L1 weak derivative and translation gives

    ||f*h_k||_1 <= M_1 ||h_k'||_1.

The gamma density rises to its mode k-1 and then decreases, so exactly

    ||h_k'||_1=2h_k(k-1)
       =2 exp(-(k-1))(k-1)^(k-1)/(k-1)!
       =sqrt(2/(pi k))(1+O(1/k)).                         (2.1)

Therefore kappa_k<=M_1 h_k(k-1)=O(k^-1/2).

If the first signed moment mu_1=integral s f(s)ds is nonzero, this
also gives the exact leading asymptotic:

    kappa_k=|mu_1|/sqrt(2 pi k)+O(1/k).                   (2.2)

For completeness, Taylor translation gives

    ||f*h_k+mu_1 h_k'||_1 <= (M_2/2)||h_k''||_1,

where M_2=integral s^2|f(s)|ds. One explicit bound for k>4 is

    ||h_k''||_1
       <=sqrt(2(k+2)/[(k-2)(k-3)(k-4)])=O(1/k).

It follows by Cauchy--Schwarz after writing h_k''/h_k as
`(k-1)(k-2)/s^2 - 2(k-1)/s + 1` and evaluating gamma inverse moments.
Equation (2.2) is conditional on mu_1!=0; none of the main conclusions
below requires a numerical assertion about that moment.

## 3. General polynomial rate, without guessing the first moment

There is a finite first nonzero signed moment

    r=min{m>=1 : mu_m=integral s^m f(s)ds !=0}.            (3.1)

If all moments vanished, the analytic Laplace transform of f would
vanish near zero, and uniqueness of the Laplace/Fourier transform
would force f=0. This contradicts the actual nonzero residual.

**Proposition.** For this fixed residual and r,

    kappa_k=Theta(k^(-r/2)) as k tends to infinity.        (3.2)

An elementary upper-bound proof avoids asymptotic estimates of Laguerre
polynomials. Taylor translation through order r-1, using the vanishing
moments, gives

    ||f*h_k||_1 <= (M_r/r!) ||h_k^(r)||_1.                (3.3)

For k>=2r, let m=floor(k/r). Decompose h_k into r convolutions of
h_m and one remaining gamma probability measure (a point mass if the
remaining index is zero). Distribute one derivative to each h_m.
Young's inequality and (2.1) give

    ||h_k^(r)||_1 <= ||h_m'||_1^r <= C_r k^(-r/2).

For the lower bound, use the Fourier transform at omega=k^-1/2.
The first nonzero moment gives

    fhat(omega)=mu_r(-i omega)^r/r!+O(|omega|^(r+1)).

The modulus of the gamma transform is

    |hhat_k(k^-1/2)|=(1+1/k)^(-k/2)>=exp(-1/2).

Since a Fourier coefficient is bounded by the L1 norm,

    ||f*h_k||_1 >= |fhat(k^-1/2)hhat_k(k^-1/2)|
                 >=c_r k^(-r/2)

for all sufficiently large k. This proves (3.2). In particular the
full continuous L1 constants cannot decay exponentially in k.

## 4. The range in which the continuous mass still samples large primes

For fixed k, ordinary PNT gives

    sum_p (F_k(p/X))_+ log p ~ X kappa_k,
    sum_p (F_k(p/X))_- log p ~ X kappa_k.                 (4.1)

These formulas admit a useful uniform extension: for every fixed 0<c<1,
they remain valid uniformly over integers 1<=k<=c log X. Thus in this
range each bill is at least

    C X/(log X)^(r/2),                                   (4.2)

for a fixed positive C and sufficiently large X. This is larger than
X^(1/2+epsilon) for every fixed epsilon<1/2.

Here is a proof of the uniformity rather than an unsupported exchange of
limits. Fix 0<c<1. Choose fixed delta with 0<delta<1-c and then a
fixed tau in (0,1) sufficiently small that

    nu=tau(1-delta)+c log(1-tau)>0.                       (4.3)

Such tau exists because the derivative of the right-hand expression
at tau=0 is 1-delta-c>0. These parameters are chosen before X and k.
Write U=log X and split the prime sum at Y=X^delta. The lower t interval
t<Y/X corresponds under
t=a exp(-s) to

    s>(1-delta)U+log a.

Positivity of the gamma kernel and the exponential tail of |f| give

    integral_{s>s_0}|f_k(s)|ds
       <= C_tau exp(-tau s_0)(1-tau)^-k.

With the fixed choice (4.3), this is O(X^-nu), uniformly k<=cU.
The same holds for f_{k-1}, including f_0=f when k=1.
The point value |f_k(s_0)| has the same type of bound, using
`f_k'=f_{k-1}-f_k` and integration from s_0 to infinity.

These bounds and Chebyshev control the discarded small-prime interval,
including its boundary term, by O(X^(1-nu)). More explicitly, partial
summation bounds it by a fixed multiple of

    X [|f_k(s_0)|+integral_{s>s_0}|f_{k-1}(s)|ds].

This also handles the possible logarithmic growth of F_k at zero;
boundedness there is not being assumed. For the remaining primes,
ordinary PNT gives the uniform relative error

    epsilon(Y)=sup_{y>=Y}|theta(y)/y-1| ->0.

Stieltjes partial summation, with
`t |(F_k)_+'(t)| <= |F_{k-1}(t)|` almost everywhere, bounds the
remaining error by

    C X epsilon(Y) kappa_{k-1}.

The upper and lower bounds in (3.2) imply
`kappa_{k-1}/kappa_k=O(1)`; the finitely many small k cause no issue.
The discarded exponential tail is also o(kappa_k). In particular, there
are fixed constants C and X_1, depending only on E and the fixed choices
c,delta,tau, such that for every real X>=X_1 and every integer
1<=k<=c log X, writing S_{k,+} and S_{k,-} for the two prime sums
in (4.1),

    |S_{k,sigma}(X)/(X kappa_k)-1|
      <= C [epsilon(X^delta)
              +X^-nu (1+log X)^(r/2)]    (sigma=+ or -). (4.4)

Both the positive part and the negative part have integral kappa_k.
Both terms on the right tend to zero independently of k in this range.
This proves the asserted
uniform relative asymptotic without a quantitative PNT error estimate.

The qualification c<1 matters. It leaves the gamma mass in a range of
prime arguments tending to infinity. The argument is not extended here
to k near or above log X.

It would therefore be wrong to extrapolate (4.1) to every growing k.
If one formally used kappa_k~k^(-r/2), the square-root target would
suggest k of polynomial size in X. That extrapolation is invalid:
well before then the mass moves below the smallest prime.

## 5. Large variable order really does make the absolute bill tiny

Let M=||E||_infinity. For an actual prime p>=2 and p<aX, (1.1) gives

    |F_k(p/X)| <= M [log(aX/p)]^k/k!
                 <= M (log X)^k/k!.                     (5.1)

For p>=aX the term is zero. Take

    k(X)=ceil(4 log X).

Using k!>=(k/e)^k and k>=4 log X,

    (log X)^k/k! <= (e/4)^k
                  <=X^{-4(log4-1)}.                     (5.2)

Chebyshev then proves the entire absolute bound

    sum_p |F_{k(X)}(p/X)| log p
       <=C M X^{1-4(log4-1)}
       =C M X^{5-4log4}.                                (5.3)

The exponent is approximately -0.545177444. In particular this is far
smaller than a square-root allowance. It holds for **every bounded E**,
without zero mean, special arithmetic, or prime cancellation.

More generally k=ceil(C log X), C>e, gives exponent

    1+C-C log C.

The reason this does not contradict section 4 is concrete. In (1.2)
the gamma mass is around s=k with width sqrt(k), corresponding to

    t around a exp(-k).

For k=4 log X this is around a X^-4, below the smallest available
prime argument 2/X. The continuous numerator and denominator mass has
moved largely outside the sampled arithmetic population.

Thus a variable-order denominator bound is feasible. Its smallness
alone has lost the information needed by the existing RH criterion.

## 6. Explicit pole countertest

Take the elementary logarithmic source

    g(u)=exp(3u/4) cos u,                 u>=0.

Its Laplace transform is

    Phi(s)=(s-3/4)/[(s-3/4)^2+1],

with poles at 3/4+i and 3/4-i. These lie strictly to the right of 1/2.
The function satisfies the generic native `PoleData` growth shape,
meromorphic continuation, discrete poles, and right boundary below one.
The positivity condition on residues at real poles is vacuous here.

For a fixed integer k>=1, let I^k denote k-fold integration from zero:

    I^k g(u)=1/(k-1)! integral_0^u
                    (u-v)^(k-1) g(v)dv.

Its transform is Phi(s)/s^k, retaining both poles for each fixed k.
Nevertheless the elementary absolute estimate is

    |I^k g(u)| <= exp(3u/4) u^k/k!.

For k(u)=ceil(4u), this becomes

    |I^{k(u)}g(u)|
       <=exp([3/4-4(log4-1)]u),                          (6.1)

whose exponent is approximately -0.795177444. Thus the variable-order
quantity decays exponentially despite the two explicit off-line poles.
An implication from this variable-order square-root bound to absence of
those poles would be false even within the generic `PoleData` class.

The exact complex exponential formula exposes the endpoint terms:

    I^k exp(rho u)
       =rho^-k [exp(rho u)
                  -sum_{ell=0}^{k-1}(rho u)^ell/ell!].    (6.2)

For fixed k, the second term is a harmless endpoint polynomial.
When k grows with u, its degree and coefficients grow as well, and it
cannot be discarded. Formula (6.1) used the exact integral, including
this cancellation, rather than estimating only the isolated pole term.

There is also a simpler positive-real-pole countertest g(u)=exp(beta u),
1/2<beta<1. Its residue is positive, and the same extinction occurs.
The oscillatory test above is closer to the actual nonreal-zero setting.

## 7. Exact calibration accounting under iteration

Let the original complete native calibration be written

    G(x)=C_native(x)+epsilon(x),
    |epsilon(x)|<=K sqrt(x)(1+log x),

where `C_native(x)=-(6/floor(sqrt x)) log R_full(x)` and every
original external factor stays included. This calibration is only needed
on its original range x>=X_0. Do not invent the construction below X_0.
In the full primitive of G, split the integral at X_0 and retain the
initial contribution

    P_{init,k}(X)=1/(k-1)! integral_1^{X_0}
             G(y)[log(X/y)]^(k-1) dy/y.

If M_0=integral_1^{X_0}|G(y)|dy/y, then

    |P_{init,k}(X)|<=M_0 (log X)^(k-1)/(k-1)!.

The two calibration integrals below run from X_0 to X. Their upper
bounds can be enlarged to the full positive kernel interval without
assigning native data at the earlier scales. For fixed k the initial
term is a polynomial in log X. For k=ceil(4 log X), X>=e, its bound
is at most `5 M_0 X^{-4(log4-1)}`. Thus it is explicitly retained
even in the variable-order calculation.

For fixed k, multiplicative integration from 1 gives

    |I^k epsilon(X)|
       <=K 2^k sqrt(X)(1+log X).                         (7.1)

Indeed in logarithmic coordinates u=log X, the kernel integral is
bounded by the full gamma integral with decay exp(-w/2), equal to 2^k.
For k=o(log X), this factor is X^o(1), which can be absorbed in an
arbitrarily small exponent loss. For k proportional to log X, it is
a genuine additional power of X and must be charged.

In the large-k regime a sharper truncated estimate is available:

    |I^k epsilon(X)|
       <=K sqrt(X)(1+log X)(log X)^k/k!.                 (7.2)

This also becomes tiny for k=ceil(4 log X). The actual source itself
does too: elementary native bounds give |G(y)|<=C y, so

    |I^{k(X)}G(X)|<=C X(log X)^{k(X)}/k(X)!
                  <=C X^{5-4log4}.                      (7.3)

Thus no calibration term has secretly been dropped in the extinction
argument. The complete source, its calibrated representative, and its
error can all become small because the operator depends on the endpoint.

For the prime residual S_E(x)=sum_p E(p/x)log p, the identity

    I^k S_E(X)=sum_p F_k(p/X)log p                       (7.4)

is exact. There is no lower-endpoint contribution from primes because
E(p/y) is zero until y>=p/a>=12. By contrast, the actual G has a
nonzero initial value, and its fixed-order pole formula includes the
endpoint polynomials represented in (6.2).

## 8. Discrete iteration has atoms; its exact variable-order bound is still vacuous

Blindly iterating the sampled operator is not literally the same as
continuous k-fold integration. For a fixed starting index J set

    (Dg)(T)=sum_{j=J}^T (4/j)g(j),
    w_j=4/j.

The coefficient of a fixed g(j) in D^k includes w_j^k, from repeated
use of the same endpoint. Such atoms are endpoint constants for fixed k,
but not for k depending on T. In particular, starting at J=1 includes
4^k, which cannot be hidden as a fixed initial-scale error.

This is a qualification, not a claim that all variable-order discrete
schemes fail. The exact inclusive operator can also exhibit trivial
extinction after a fixed sufficiently late start, with no quadrature
approximation at all.

Take any fixed integer J>=32 and T>=J. Let h_k(w_J,...,w_T) be the
complete homogeneous symmetric polynomial. Enumerating the
nondecreasing chains of indices gives

    D^k 1(T)=h_k(w_J,...,w_T),
    sum_{k>=0}h_k z^k=product_{j=J}^T (1-w_j z)^-1.       (8.1)

At z=4, each 16/j<=1/2. Since -log(1-t)<=t+t^2 for 0<=t<=1/2,

    product_{j=J}^T (1-16/j)^-1
       <=exp(16 sum 1/j+256 sum 1/j^2)
       <=C_J T^16.                                      (8.2)

All coefficients are nonnegative, so

    h_k(w_J,...,w_T)<=C_J T^16 4^-k.

Set X=T^4 and k=ceil(4 log X). For any input satisfying
|g(j)|<=C j^4, positivity of D gives the exact bound

    |D^k g(T)|<=C X h_k
              <=C' X^{5-4log4}.                         (8.3)

This applies equally to the elementary pole countertest sampled at
j^4, and to any complete bounded-growth native source. For a vector
of local prime contributions, the same argument can be applied to
the sum of their absolute log-prime values, using triangle inequality
after the exact common weights have been formed.

For the actual calibrated certificate, choose the fixed starting index
`J>=max(32,ceil(X_cal^(1/4)))` so every used scale is within its
established calibration range. The O(j^4) local-vector norm here is
that of the **normalized complete-source contributions**

    q_p(j)=-(6/j^2) delta_{p,j} in Q,
    c_p(j)=q_p(j) log p,
    C_native(j^4)=sum_p c_p(j).

Their total absolute value is O(j^4) by the bounded residual and the
proved rounding allowance. The unnormalized `delta_{p,j} log p`
instead has an O(j^6) total bound and must not be substituted into
the O(j^4) assertion. Enlarging the fixed J preserves (8.2)--(8.3).

All scale weights and coefficients q_p(j) in this discrete aggregate
are rational. Clearing the denominators of the common scale weights
after the exact factor -6/j^2 has been included gives one rational
product of the original scale certificates; no independent
prime-dependent witness is needed.
This is bookkeeping across the original populations, not a claim of a
new physical incidence family or a native source-map identification.

The conclusion is stronger than a quadrature warning: an exact sampled
variable-order bound may be easy and still be incapable of supplying
the fixed-order analytic premise.

## 9. What a viable variable-order proposal would still need

For fixed k, the Mellin multiplier is s^-k and is nonzero at every
nontrivial zero. For k depending on X there is no single Mellin
transform `M(s)/s^k` governing the resulting diagonal family.
The original native `PoleData` does not automatically transport to it.

At the level of an isolated formal zero term, multiplication by rho^-k
can itself lower its apparent power when k is proportional to log X.
The exact countertest in section 6 also includes all endpoint terms,
so this is not only a heuristic about a single exponential.

Renormalizing by k!/(log X)^k removes the trivial total-mass suppression,
but leaves a normalized kernel concentrated near the initial logarithmic
scales when k is large. Recentering its mass, or using normalized complex
moments, changes the analytic premise and requires its own proven
pole-detection theorem and complete error accounting. The repository's
existing weighted-positive-moment Landau interfaces are examples of
carefully normalized variable-order analytic statements; they cannot
be replaced by an unnormalized denominator estimate.

### 9.1. Factorial normalization converges to an ordinary Laplace value

There is an exact limit explaining the initial-scale concentration.
Let g be measurable on the nonnegative real line, with
|g(v)|<=C exp(A v), and let k(U)>=1 be integer-valued with
k(U)/U tending to a fixed c>max(A,0). Then

    [k(U)!/U^k(U)] I^k(U) g(U)
       -> c integral_0^infinity exp(-cv)g(v)dv.          (9.1)

Indeed, the expression on the left is exactly

    [k(U)/U] integral_0^U (1-v/U)^(k(U)-1)g(v)dv.       (9.2)

For fixed v the kernel tends to exp(-cv). Choose a fixed epsilon>0
with c-epsilon>A. For all sufficiently large U,
(k(U)-1)/U>=c-epsilon. The inequality log(1-t)<=-t gives,
almost everywhere on 0<=v<=U,

    |(1-v/U)^(k(U)-1)g(v)|
       <=C exp(-(c-epsilon-A)v).

After extending the integrand by zero for v>U, this is one integrable
dominating function independent of U. Dominated convergence and
k(U)/U->c prove (9.1). All constants and epsilon are fixed before U.

For the actual native source g(u)=G(exp u), the elementary bound is
g(u)=O(exp u). Hence every fixed c>1 gives the limit c Phi(c) in
the known absolutely convergent Laplace region. This is the same
transform already supplied by `alpogeNativeGzTransform_laplace`,
whose hypothesis is Re(s)>1.

Thus finite convergence or boundedness after this simple normalization
is automatic for every source with the same growth class. In the
explicit countertest g(u)=exp(3u/4) cos u, the limit is

    c(c-3/4)/[(c-3/4)^2+1],

although its two off-line poles remain. This rules out using mere
boundedness of this factorial-normalized diagonal average as a pole
exclusion criterion. It does not assert that a whole family of Laplace
values contains no information, or rule out another properly proved
normalized-moment consumer.

The quantitatively useful division from this attack is:

1. In the range k<=c log X, 0<c<1, the same-prime positive bills still
   have size X/polylog(X); iterating the known averaging cannot close
   the original square-root allowance by denominator positivity.
2. At k=4 log X the whole absolute bill is tiny, even for sources with
   explicit off-line poles. This bound has no RH implication by itself.
3. Other intermediate orders or normalized moment schemes remain
   legitimate research possibilities. They need a new valid analytic
   implication and an arithmetic supplier for exactly its input. No
   broad impossibility claim is made here.



---

# Independent mathematical review of iterated scale aggregation

Reviewed analysis: sections 1–9 of this note, December 3, 2026.
This is an independent paper review. No local Lean was executed.

## Overall conclusion

The central results are valid for the fixed actual calibrated residual E.
Two native-instantiation qualifications have been incorporated directly
into the reviewed file, and the uniform PNT statement now includes an
explicit relative error with its quantifiers and constants.

The result is a limitation of particular positive-part and unnormalized
iteration strategies, not an impossibility theorem for native NNS.

## Gamma model and polynomial rate

The logarithmic change of variables gives the exact convolution
f_k=f*h_k, with h_k the Gamma(k,1) density. The bound E(t)=O(t)
implies |f(s)|<=C exp(-2s), so the analytic-transform argument establishes
a finite first nonzero signed moment r>=1. Its numerical value is not
identified by this proof and should not be presented as computed.

The upper bound uses global W^{r,1} Taylor translation of h_k. For
k>=2r, write k=rm+q with m=floor(k/r)>=2 and 0<=q<r. Distributing one
weak derivative to each of r Gamma(m,1) factors gives

    ||h_k^(r)||_1 <= ||h_m'||_1^r = O_r(k^(-r/2)).

Young's inequality and the finite absolute moment M_r justify the
Taylor remainder bound. The Fourier transform at k^(-1/2) gives the
matching lower bound because its first term has coefficient mu_r/r!
and |hhat_k(k^(-1/2))|>exp(-1/2). Hence kappa_k=Theta(k^(-r/2))
with constants depending on the fixed residual and r.

The explicit second-derivative estimate in section 2 is also correct:
the relevant gamma inverse-moment calculation gives
2(k+2)/((k-2)(k-3)(k-4)) before the square root.

## Uniform PNT: complete quantified form

Fix 0<c<1, then choose 0<delta<1-c and a sufficiently small fixed
tau in (0,1) so that

    nu=tau(1-delta)+c log(1-tau)>0.

These choices precede X and k. With
epsilon(Y)=sup_{y>=Y}|theta(y)/y-1|, there exist C and X_1 such that
for all real X>=X_1 and every integer 1<=k<=c log X, both signs obey

    |S_{k,sign}(X)/(X kappa_k)-1|
       <= C [epsilon(X^delta)+X^-nu(1+log X)^(r/2)].

The Chernoff bound for f_k and f_{k-1}, together with
f_k'=f_{k-1}-f_k, controls both the small-prime interval and its
boundary value. In particular, Chebyshev bounds the small-prime
contribution by a constant times

    X (|f_k(s_0)|+integral_{s>s_0}|f_{k-1}(s)|ds),
    s_0=(1-delta)log X+log(1/6).

This avoids any false boundedness assumption on F_k at zero. On the
remaining interval, partial summation uses
t |(F_k)_+'(t)|<=|F_{k-1}(t)|, and identically for the negative part.
The ratio kappa_{k-1}/kappa_k is uniformly bounded by the proved
Theta estimates and the finitely many small orders. Thus ordinary
PNT is sufficient; no effective PNT rate is silently assumed.

## Endpoint polynomial and large-order suppression

The formula for the k-fold primitive of exp(rho u) is exact, including
the endpoint polynomial of degree k-1. The exponential pole countertest
fits the actual repository's generic PoleData conditions: measurability,
exp(2u) growth on u>=0, its Laplace transform, discrete poles with real
part below one, and the real-pole residue condition. For the nonreal
pair that condition is vacuous; the positive-real-pole version satisfies
it nonvacuously.

The inequality with k=ceil(4u) includes all endpoint terms and is valid.
It therefore disproves an inference from that unnormalized variable-order
bound alone to absence of poles with real part above one half.

The initial-calibration polynomial in section 7 is explicitly retained.
Its factor-five estimate follows from k/u<=5 for u>=1. Both the full
source and the truncated calibration error estimates are valid.

## Exact discrete iteration and native normalization

The complete homogeneous polynomial identity for the inclusive operator
D is exact. At z=4 and any fixed J>=32, the generating-product estimate
gives h_k<=C_J T^16 4^-k. For X=T^4 and k=ceil(4 log X), this implies
the stated X^(5-4 log 4) bound for inputs with |g(j)|<=C j^4.

For the actual native certificate, the reviewed file now specifies:

- Fix J>=max(32,ceil(X_cal^(1/4))) before T and k, so all certificate
  scales lie in the established construction/calibration range.
- Use q_p(j)=-6 delta_{p,j}/j^2 and c_p(j)=q_p(j)log p. These are the
  normalized complete-source contributions, whose absolute prime sum
  is O(j^4). Raw delta_{p,j}log p has only the larger O(j^6) bound.
- The common aggregate coefficients are rational after including the
  exact -6/j^2 normalization. A single common denominator therefore
  produces a rational product of the original scale certificates.

These qualifications preserve the result. No claim is made that the
operator starting at J=1 has the same extinction, or that changing the
starting index supplies the existing fixed-order RH premise.

## Factorial normalization limit

The added section 9.1 is valid. If g is measurable, |g(v)|<=C exp(Av),
k(U)>=1 and k(U)/U->c>max(A,0), then the exact normalized kernel is

    [k(U)/U] integral_0^U (1-v/U)^(k(U)-1)g(v)dv.

For fixed epsilon>0 with c-epsilon>A, its integrand is eventually
dominated by C exp(-(c-epsilon-A)v). Dominated convergence proves
the limit c times the ordinary Laplace transform at c.

The native source satisfies the A=1 growth bound; the existing
alpogeNativeGzTransform_laplace theorem has hypothesis Re(s)>1.
Consequently the stated native application for c>1 is accurate.
Boundedness or finite convergence of this normalized diagonal quantity
is automatic for the whole growth class, including the explicit
off-line-pole example. The note correctly avoids the stronger and false
claim that an entire family of Laplace values contains no information.

## Residual scope

For 1<=k<=c log X with fixed c<1, the remaining positive and negative
prime bills have order at least X/polylog(X). For k=ceil(4 log X),
their smallness follows from suppression that also destroys pole
detection. The intermediate regime and differently normalized analytic
consumers are explicitly left open. The reviewed argument does not
establish the required native signed arithmetic bound.
