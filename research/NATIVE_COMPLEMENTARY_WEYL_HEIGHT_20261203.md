# A smaller integral Weyl construction and an intrinsic Gram determinant bound

## Scope

This is a paper construction against the actual source definitions at
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.
It improves the fixed endpoint input used in native research sections
13--17. It does not change the original physical metric or population,
does not use a terminal RH theorem, and is not asserted Lean-verified.

The principal result is an exact integral isometry between the source
Weyl lattices whose column heights are complementary. It replaces the
large input degree with a much smaller one without introducing an inverse
Gram, hook denominator, determinant-character unit assumption, or a
change of the original level after transporting the constructed forms
back. A second result bounds the actual full Weyl Gram determinant
directly, without selecting a short basis.

The improved short-basis certificate still does not close the native
quantitative bound. Its precise remaining excess is computed below.
The intrinsic determinant route instead gives the selected good-input
height bound and the actual untwisted image-height upper bound in
sections 7--8. The relative signed image-index comparison and its fit
to the complete original native budget remain to be proved.

## 1. The actual source normalization

Fix the input rank R and one place first. For column multiplicities
kappa(h), only 1<=h<R contributes to the rank-R Weyl coordinate module.
The height-R determinant weight is kept in the separate determinant
exponent e. Put

    c = sum_{1<=h<R} kappa(h),
    ell = sum_{1<=h<R} h kappa(h),
    kappa_dual(h)=kappa(R-h),  1<=h<R,
    ell_dual=R c-ell.

The source basis b_i is the actual integral basis of products of flag
minors supplied by `PolyRep.exists_minorProduct_basis` in
`Lib/GLn/SchurModule/MinorBasis.lean`. It is a basis over every
commutative ring. It is NOT an arbitrarily orthonormalized basis.

The source `weylGram` is the integer coefficient matrix of the kernel

    K_kappa(X,Y)=prod_h det((Y^t X)_[h],[h])^kappa(h)
               = b(X)^t G_kappa b(Y).                       (1.1)

This is the kernel identity behind `toPoly_weylEval` in
`Lib/GLn/SchurModule/Gram.lean`. The same file proves positivity and

    G_kappa F_kappa=hookNumber(kappa) I,                    (1.2)

where F_kappa is the Fock pairing matrix of that minor basis.
Consequently swapping G with its inverse would have a real arithmetic
price. The construction below does NOT make that swap.

## 2. Complementation is an integral isometry, with no hook price

Let J be the R-by-R column-reversal permutation matrix. On the
determinant localization of the polynomial ring define

    C_kappa f(X)=(det X)^c f(X^(-t) J).                     (2.1)

Jacobi's complementary-minor identity sends each flag minor of height h
to, up to sign, a flag minor of height R-h divided by det X. The right
factor J turns the complementary last columns into the first R-h
columns. A basis product contains exactly c such minors. Therefore all
the denominators in (2.1) cancel, and C_kappa sends each integral minor
product to an integral product of complementary flag minors.

Let F(X)=X^(-t)J. Then

    F(F(X))=X,
    det F(X)=(det J)/(det X).

Since complementation preserves c,

    C_kappa_dual C_kappa=(det J)^c I.                      (2.2)

Both maps preserve the integral polynomial modules, so their matrices
in the actual integral minor bases are invertible over Z. In particular
their determinants are units. This proves the lattice assertion without
assuming a particular tableau basis or estimating straightening
coefficients. Universal polynomial identities over Z give the same
statement after every base change.

For A=Y^t X,

    F(Y)^t F(X)=J A^(-t)J.

Principal minors are unchanged by transpose. Jacobi on these leading
principal minors therefore gives

    C_kappa,X C_kappa,Y K_kappa(X,Y)=K_kappa_dual(X,Y).      (2.3)

If the basis convention is C_kappa b_kappa=U b_kappa_dual, then

    G_kappa_dual=U^t G_kappa U,    U in GL_D(Z),             (2.4)

where D is the dimension of either coordinate module. Thus the map
v -> Uv is an EXACT isometry of the actual Weyl Gram forms. In particular

    det G_kappa_dual=det G_kappa.                           (2.5)

At every finite place, U and U^(-1) are integral, so this change has zero
index price. At infinity it preserves the original Gram norm. Because
U has integer entries, the norm identity also holds after every complex
field automorphism of the coefficients. No period, vacuum, hook, or
positive scalar has been discarded.

For several CM places, apply this construction independently in every
block. The integral isomorphisms tensor together, or equivalently the
kernel calculation can be performed on the colored minor basis. Equations
(2.4)--(2.5) remain valid for the full source Weyl module.

### Representation and determinant exponent

The corresponding representation identity is, with a consistent choice
of U,

    rho_(kappa,e)(g) U
      = U rho_(kappa_dual,e_dual)(g^(-t)),
    e_dual=-e-c.                                         (2.6)

Indeed complementation contributes (det g)^c, and
det(g^(-t))=(det g)^(-1). Equation (2.6) retains the determinant
character exactly. For the standard unitary group, g^(-t)=bar g.

It would be incorrect to discard this determinant character as a local
unit. A norm-one unitary determinant can have nonzero valuation at a
split embedding. Finite integrality is preserved by the WHOLE identity
(2.6), including e_dual, rather than by a pointwise unit assertion.

## 3. A smaller short spanning family on the original level

Let K be the original free principal level on the standard definite
rank-R space. Define the conjugate level

    K_dual={bar g:g in K}.

Conjugation is an automorphism of both the rational unitary group and
its finite adelic group, respecting the rational embedding. It maps
the double class set at K bijectively to that at K_dual and maps each
class stabilizer isomorphically to the corresponding stabilizer.
Therefore K_dual is a valid free level whenever K is. It need not equal
K, and no equality is assumed.

Apply the actual general theorem

    New/Columns/ChainValuation.lean::span_isShort_eq_top

at K_dual, the complementary weight, and determinant exponent e_dual.
This theorem is stated for arbitrary weights, determinant exponents and
free levels; its size exponent depends on R times the number f of CM
places and on boxes(kappa,R), not on |e|.

Set

    C_bas=6 N_E(fR)^2,
    M_dual=fR+boxes(kappa_dual,R).                          (3.1)

The same nonzero integer N_E in the different of E is used. The theorem
supplies a spanning family psi on the conjugate level, integral in the
original source gauge and satisfying

    weylNormSq_(kappa_dual)(sigma psi(g))
       <= C_bas^(6 M_dual)

for every sigma and every g.

Now define, on the ORIGINAL level,

    phi(g)=U psi(bar g).                                  (3.2)

Equation (2.6) proves the required rational transformation law with the
original kappa,e. Right K invariance follows because bar K=K_dual.
This map is a linear isomorphism of the two level-form spaces.

The finite gauge is preserved by its exact representation intertwiner:
local frames and finite points are conjugated together, determinant
characters remain in (2.6), and U,U^(-1) are integral at every place.
The original all-place integrality quantifier is stable under the
permutation of places induced by conjugation. More explicitly, the actual
`weylGauge` definition is the supremum norm of rho(g^(-1)) applied to
the embedded coordinates. Equation (2.6), the unitary identity
(bar g)^(-1)=g^t, and ||Uv||_p=||v||_p give

    weylGauge_(kappa,e),iota(g,Uv)
      =weylGauge_(kappa_dual,e_dual),iota(bar g,v).

Both inequalities in the norm equality follow from integrality of U and
U^(-1). This is an equality in the actual gauge. No local unit argument for
det g is needed. The archimedean and all-sigma bounds follow directly
from (2.4), since sigma(U)=U. Thus the original level is spanned by
forms with

    IsShort (C_bas^(6 M_dual)) phi.                        (3.3)

After this transport, apply the ORIGINAL |G| e0 projector, just as in
the previous endpoint construction. Its same integrality argument and
same coefficient norm bound give the projected input estimate

    |G|^4 C_bas^(6 M_dual).                               (3.4)

The selected good space, its dimension, and its original idempotent are
unchanged. There is no need to identify a conjugated good projector.

These are paper compositions of the source definitions. The new
complement-intertwiner and gauge lemmas have not been submitted to Lean.

## 4. The exact smaller degree at the actual endpoint

Use the original endpoint parameters

    R+1=k+m,  100m<=k,  m>=10000,  k even,
    S=sum_tau w0(tau)>0.

The pinned definitions `rowParameter` in `New/Seesaw/IndexTypes.lean`
and `auxPair` in `New/Trace/GoodIdempotent.lean` give the positive
input jumps

    kappa_tau(k-1)=w0(tau)+R^8-k/2,
    kappa_tau(h)=2R^8-1        for k<=h<R,

with no other positive input heights. The height-R contribution
R^8-(5R+1)/2 belongs to the determinant exponent and is not included in
the input coordinate degree. Its contribution to the separate OUTPUT
degree remains exactly as before.

Under complementation, height k-1 becomes m, and heights k,...,R-1
become m-1,...,1. Hence

    boxes(kappa_dual,R)
      = m sum_tau(w0(tau)+R^8-k/2)
        + f(2R^8-1) sum_{u=1}^{m-1}u
      = m S + f(m^2 R^8-mR/2).                            (4.1)

This is an integer since m and k are even in the original data. Every
nonzero original input height exceeds R/2, so its complementary height
is strictly smaller. The old leading term (k-1)S is replaced by mS.

The fixed endpoint B construction is otherwise unchanged. In particular
the source scalar c_pi, the actual theta output operator, all factorials,
the output degree ell, both class counts, and the original finite/native
credits stay as they were. Its explicit column-norm allowance becomes

    b_pi_dual(L)
      = b_pi(L)-6[boxes(kappa,R)-boxes(kappa_dual,R)]log C_bas.
                                                               (4.2)

Thus this is a real, quantified reduction in the chosen certificate,
not just a renamed normalization.

### 4.1. The improved short-basis certificate still has positive excess

The existing row factorial calculation still gives at least
(k-1) sum_tau log(w0(tau)!) in the output operator bound. The same
degree and direction-cost bounds that yielded equation (16.17) of the
anchored research note therefore now give

    b_pi_dual(L)-k dirCost
       >= S[6m log C_bas-24 log b].                       (4.3)

Here M_dual>=mS by (4.1), whose polynomial remainder is positive for
the actual parameters. No comparison between source and native cutoff
variables has been inserted.

The original scale hypothesis gives log b<=sqrt x<=m. Also
C_bas>=6R^2 and R>=10000, so log C_bas>6. Consequently

    b_pi_dual(L)-k dirCost > 12 m S > 0.                 (4.4)

The old particular certificate had a lower excess proportional to kS;
the new construction greatly reduces that cost, but its remaining
positive overhead is still real. With the same nonnegative beta supplier,
the complete source additions remain dominated by the sharp native-only
certificate. This is a comparison of the displayed certificates, not a
lower bound on the actual optimal frame norm or intrinsic image height.

## 5. A genuine full-lattice determinant bound without a short basis

Let D be the dimension of the actual colored Weyl coordinate module,
and write G for its source integer Gram. Let ell_dual be the total
complementary degree from (4.1), or the analogous degree for arbitrary
weights. Then

    0 <= (log det G)/D <= ell_dual log R-log D.            (5.1)

The left inequality follows because G is a positive definite integer
matrix, so det G is a positive integer. Here is a direct proof of the
upper inequality from the source kernel normalization.

Take the entries of each square matrix X_tau independently on the
complex unit circle, with normalized Haar measure. Let b_i(X) be the
actual integral minor basis polynomials. Their torus Gram is

    F0_(i,j)=int b_i(X) overline(b_j(X)) dX
             =sum_alpha coeff_alpha(b_i) coeff_alpha(b_j).

The equality is Fourier orthogonality of monomials. Therefore F0 is a
positive definite integer matrix: the source minor polynomials are
linearly independent. In particular det F0>=1.

Use the Hermitian diagonal K_H(X)=K_kappa(X,bar X) of the bilinear
kernel (1.1). It satisfies

    K_H(X)=b(X)^* G b(X),
    int K_H(X) dX=tr(G F0).

Each column of X_tau has squared length R. For its first h columns,
Hadamard gives det(X_[h]^*X_[h])<=R^h. Multiplying the factors of the
kernel yields

    K_H(X)<=R^ell,
    tr(G F0)<=R^ell.

Apply arithmetic-geometric mean to the positive matrix
G^(1/2) F0 G^(1/2):

    (det G det F0)^(1/D) <= tr(G F0)/D <= R^ell/D.

Using det F0>=1 proves (log det G)/D<=ell log R-log D.
Finally apply the EXACT complementary isometry (2.5) to take ell=ell_dual.
This proves (5.1).

No local lattice is changed in this proof. F0 is an auxiliary integral
coefficient Gram used to bound det G; it is not substituted for the
source Fock pairing, the source Weyl Gram, or the original physical metric.
The source dimension satisfies D<=R^ell_dual automatically by the same
inequality, so the displayed upper bound is nonnegative.

The torus proof works directly for the full colored basis. It does not
need an unproved factorization of the actual basis into local bases.

## 6. Check on the actual symmetric-power normalization

For kappa(1)=a and all other input heights zero, the source basis is the
set of degree-a monomials, up to permutation, and its kernel is
(sum_i X_i Y_i)^a. Therefore the actual Gram is diagonal:

    G_alpha,alpha = a!/(alpha_1! ... alpha_R!),
    D=binomial(a+R-1,R-1).

The EXACT mean logarithmic determinant is

    g(a,R)=log(a!)-(R/D) sum_{t=0}^a
                         binomial(a-t+R-2,R-2) log(t!).    (6.1)

For R>=2 it obeys the useful uniform bounds

    max(0,a(H_R-1)-log D) <= g(a,R) <= a(H_R-1),           (6.2)

where H_R=1+1/2+...+1/R. A short proof also verifies the leading
coefficient without a fixed-R-only asymptotic claim.

Choose T uniformly on the simplex (Dirichlet parameters all 1), and
conditional on T choose A with the multinomial distribution of a trials.
The beta integral shows that A is uniform on the D weak compositions.
Thus E log binomial(a;A)=g(a,R). Moreover E(A_i|T)=a T_i and
E[-sum_i T_i log T_i]=H_R-1, again by the beta integral. Expanding the
conditional log probability gives

    g(a,R)=a(H_R-1)-E_T Entropy(Multinomial(a,T)).          (6.3)

The conditional entropy lies between 0 and log D, proving (6.2).
This is an exact calculation for the source's multinomial Gram, not a
claim that it has identity Gram. For fixed R it implies
g(a,R)=a(H_R-1)+O_R(log(a+1)).

Complementation shows the same Gram determinant for a columns of height
R-1. Thus degree a(R-1) need not imply an intrinsic metric price of that
size. This illustrates why the complementary kernel calculation matters.

## 7. Intrinsic height of the actual good input space

This section supplies the input-height bridge on paper. It explicitly
uses the source's CLASS-SUM Weyl metric; the conversion to the
Petersson-normalized `Space.Form` metric is recorded in section 7.4.
It is not a new hosted Lean theorem.

### 7.1. The finite evaluation model and its full height

Let V be the full principal-form space at the original free definite
level, expressed as algebraic forms by its finite class values. Put
M=m_W D. Freeness of this ORIGINAL level makes evaluation at one
representative of each class an isomorphism with M coordinates.
There are no stabilizer constraints on these values.

Choose a finite Galois CM coefficient field containing the normal closure
of E, the cyclotomic coefficients of e0, and the finitely many rational
transition matrices for the finite group action on class representatives.
The latter representation entries are algebraic because the rational
unitary transitions lie in E and the Weyl representation is defined
integrally. Complex conjugation j is central on this coefficient field.

The actual `weylGauge` at a representative g_c is the supremum norm of
A_c,nu times its coordinate vector, where A_c,nu is the image of
rho_(kappa,e)(g_c^(-1)) at the stated local embedding. Therefore the
local lattice is exactly

    Lambda_nu = direct_sum_c A_c,nu^(-1) O_nu^D.           (7.1a)

Each gauge matrix belongs to the appropriate completion K_nu: the
relevant completion of E embeds there. The adelic representatives g_c
are NOT asserted to have globally algebraic entries. Their almost
everywhere standard local lattices form a coherent O_K lattice by local
commensurability and approximation at the finitely many exceptional
places. The source gauge invariance under
rational left translation and integral right translation, proved in
`ClassReps.lean::weylGauge_embFin` and `weylGauge_mul`, shows that these
conditions on the finite class list are equivalent to the original
all-gauge conditions. This is the actual coherent adelic lattice,
not a lattice selected to make a desired norm small.

The source `LevelForms.lean::innerAt_eq_stdClassSum` and `normSqAt`
make the class-sum metric exactly the direct sum of G over these free
classes. The local Weyl unitary identity, with conjugate completions
identified, gives

    A_c,nu j^t G A_c,nu = G.                              (7.1b)

This is the identity underlying
`LevelForms.lean::gramForm_mem_embValRing`; the full determinant character
is retained. Taking determinants in (7.1b) gives

    log|det A_c,nu|+log|det A_c,nu j|=0.

Conjugation permutes the local embeddings, so the average of these
gauge determinant logarithms is zero at each rational prime. Individual
split-place determinants need not be units.

Use the standard coordinate wedge to compute the full height. Its
archimedean squared volume is (det G)^m_W, while its finite gauge norms
are det A_c,nu. Their averages cancel as just proved. Thus

    H_class(V)=m_W log det G.                             (7.1)

The actual class-sum pairing is integral on Lambda at paired places:
after applying the gauges this is the integral matrix G, by (7.1b).
This also follows directly from the source's `norm_inner_le_one` with
class clearing integer 1 at this free level. Consequently every
algebraic subspace has nonnegative intrinsic CLASS-SUM height, by the
determinant pairing and product formula.

### 7.2. The exact projection-index bound

Let E0=e0 be the original central orthogonal projector onto U=goodForms,
dim U=d. Its conjugates are orthogonal for their actual conjugate
class-sum metrics: the finite group action is unitary and the conjugate
central character idempotents are again orthogonal projectors. The
existing source integral-character argument gives

    N E0 Lambda subset Lambda,  N=|mathsf G|.

This is the same original clearing factor used in the endpoint
construction. Put Lambda_U=Lambda intersect U and
Lambda_perp=Lambda intersect U^perp. The quotient

    Lambda/(Lambda_U+Lambda_perp)

is isomorphic to E0 Lambda/Lambda_U, and also to
(1-E0)Lambda/Lambda_perp. It is killed by N and embeds into both the
rank-d and rank-(M-d) N-torsion lattice quotients. Its normalized
determinant length i_nu, using v_nu(p)=1, therefore obeys

    i_nu <= min(d,M-d) v_nu(N).

The exact orthogonal volume/index identity is

    H_class(U)+H_class(U^perp)
       =H_class(V)+2 sum_p average_nu i_nu log p.

Use H_class(U^perp)>=0 and (7.1). This proves

    H_class(U)/d <= (m_W/d) log det G
               +2 min(1,(M-d)/d) log|mathsf G|.           (7.2)

This argument retains the full original gauge and class metric. The
orthogonal complement is a proof device and is not added to the native
retained population.

### 7.3. The original moment estimates supply the dimension fraction

A separate paper deduction from the first and second moment estimates
at the same pinned source revision proves

    d/M >= rho_b,
    rho_b=(1-5b^(-4))^2/(1+9b^(-4)).                     (7.3a)

The proof uses the actual Poincare operator and its finite-group average;
it does not infer a regular representation from freeness of the
principal level. The detailed calculation is in
[NATIVE_GOOD_FORM_DIMENSION_20261203.md](NATIVE_GOOD_FORM_DIMENSION_20261203.md). Its original named inputs are
`isNearIsometry_e0_comp_scaledPoincare`,
`sum_hilbertSchmidtNorm_scaledPoincare_sq_le`, and
`finrank_principalForms_spaceW`, in the original-layout
`grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean` and its
imports at the same commit. The compact source has the corresponding
moment identities. The deduction itself has not been replayed in Lean.

Combining this verified-on-paper fraction with (5.1)--(7.2) gives

    H_class(U)/d
       <= rho_b^(-1) [ell_dual log R-log D]
           +2[rho_b^(-1)-1] log|mathsf G|.                (7.3)

All original source parameters have b>=4. Writing epsilon=b^(-4),

    rho_b^(-1)-1
       =epsilon(19-25epsilon)/(1-5epsilon)^2
       <=20epsilon.

Thus the explicit convenient bound is

    H_class(U)/d
       <=(1+20b^(-4))[ell_dual log R-log D]
           +40b^(-4)log|mathsf G|.                       (7.4)

This closes an intrinsic input-height estimate on paper. It removes
the generic 6 M_W log C_bas SHORT-BASIS cost from this subspace-height
route, while keeping the actual metric determinant and a quantified
projection-index correction. It does not assert a small bound for the
actual theta-image height or its relative finite contents.

### 7.4. Keep the Petersson normalization when invoking the theta map

The class-sum metric above is exactly the source `LevelForm`/`normSqAt`
normalization used in the endpoint column estimates. It is not the
unscaled Petersson metric of `Space.Form`. At the free input level K,
`AlgebraicForms.lean::integral_mul_eq_classIntegral`, specialized with
the conjugate of the other algebraic form, gives the scalar

    lambda=1/[D stdLevelIndex(K)].

Thus a d-dimensional good input space in that Petersson metric has

    H_Petersson(U)=H_class(U)+d log lambda.                (7.5)

When the actual theta operator is measured from the Petersson input
space to the output `LevelForm` class-sum space, its adjoint/volume
factor must use exactly those metrics. Equation (7.5) may be used
together with that conversion, not retained as a second independent
negative credit. The original harmonic/period scale in the actual
theta formula is also unaffected.

## 8. An intrinsic upper bound for the actual untwisted theta image

There is a further consequence using the actual cleared endpoint kernel,
still without a short-basis certificate. Let

    T=c_pi K_1,

where K_1 is the literal untwisted class-sum kernel of the endpoint
construction and c_pi is its original algebraic-level/vacuum/period
clearing scalar. This notation does NOT assert c_pi is algebraic.
The range descent in section 17 of
`NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md` (the recovery note),
by itself, does not show that T has an algebraic matrix. That stronger
fact follows directly from the actual all-place kernel integrality,
as follows. The endpoint note below is
`NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md`.

Choose a finite class-coordinate K-basis (phi_j) of the original free
principal-form space V from section 7.1. The coherent input gauge
lattices are standard away from finitely many primes. At the remaining
primes they are commensurable with the coordinate lattices, uniformly
over the finitely many embeddings of K. Thus one positive integer z
makes every z phi_j integral in the original input Weyl gauges at
EVERY rational prime and EVERY p-adic identification. This choice uses
the actual input lattices, without asserting that the adelic class
representatives themselves have globally algebraic entries.

The cleared-kernel implication of endpoint sections 13.4 and 17.1,
with untwisted conductor 1, makes T(z phi_j) integral in the actual
output gauges at every prime and every identification. Choose one
rational prime p outside the finite exceptional set for all target
class representatives. Each of those finitely many representatives is
then integral and invertible above p. By
`ClassReps.lean::weylGauge_le_one_iff`, every actual Weyl coordinate x
of every T(z phi_j) at those target representatives satisfies

    |iota(x)|_p <= 1   for EVERY identification iota : C ~ Cp.

Apply the field-extension proof of
`Lib/CM/Genus/QuadraticZeta.lean::isAlgebraic_of_padic` at this chosen
prime, exactly as in recovery section 17.3. A hypothetical
transcendental x could be sent to a transcendental p-adic element of
norm greater than 1 and that identification extended, contradicting
the displayed all-identification bound. Hence each such coordinate x
is algebraic. Dividing by the nonzero rational integer z proves that
all entries of T in the finite input/output class-coordinate models
are algebraic. There are only finitely many entries, so one finite
normal coefficient extension contains them; this output extension need
not be CM. The output stabilizer relations
are algebraic; using a basis of their solution space preserves this
conclusion. This proves algebraicity of the MAP, without a claim that
the clearing scalar c_pi is algebraic. The original all-place gauge
integrality now applies to this algebraic map and is the finite-place
nonexpansion used below.

The exact lift identity gives

    T phi = u_1[(c_pi D I_W/beta_h) ofAlgForm(phi)],

so T(U) is the actual complex image of the good endpoint lift. Its
algebraic structure is supplied by the just-proved matrix descent.
Injectivity of the original good lift gives rank d.

For every pair of an original input class and target class, let the
cleared kernel operator between their actual Weyl metrics have norm at
most C_L, uniformly over coefficient embeddings. This is the actual
operator multiplier in equation (17.7) of
`NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md`. The input
classes have stabilizer weight 1; the target class weights are at most 1.
For a class-value vector z=(z_i), Cauchy--Schwarz gives

    ||(Tz)_j||^2 <= m_W C_L^2 sum_i ||z_i||^2,
    ||Tz||^2 <= m_V m_W C_L^2 ||z||^2.                    (8.1)

Thus the operator price is log m_V+log m_W+2log C_L, rather than the
old log m_V+2log m_W arising from a pointwise bound on each input
column. The actual class-count and metric weights have been retained.

At the untwisted endpoint the cleared-kernel integrality assertion in
the original section 13.4 holds at EVERY finite place, since the twist
conductor is 1. It says T sends the actual input gauge lattice into
the actual output gauge lattice. Therefore its induced wedge map is
nonexpanding at each finite place. At infinity, (8.1) bounds squared
wedge volume by (m_V m_W C_L^2)^d. Summing the actual height terms gives

    H_output(TU)/d
      <= H_class(U)/d+log m_V+log m_W+2log C_L.             (8.2)

This uses an integral map to bound the finite terms; it does not remove
the source image's genuine saturation gain or assign it a zero index.
The full signed relative index remains in any lower comparison.

For explicit evaluation, the original source multiplier gives

    2log C_L =
      2f q_H log g+2P.c(P.N1(s)q_H+1)^2
      +2f q_H log(2L+2)+ell/L
      +sum_(tau,i) log(w_(tau,i)!)
      +ell log(g d0^2/Omega),                            (8.3)

with exactly the original output degree, diagram rows, level generator,
vacuum/period normalization and source parameters. Here q_H=R n is
the original source rank product, distinct from the group mathsf G.

Combining (8.2) with (7.3) or (7.4) supplies an explicit upper bound on
the actual untwisted source image's intrinsic height. In particular the
term 4log|mathsf G|+6M_W log C_bas is replaced by the intrinsic input
bound, and one log m_W is saved by the operator calculation.

This is an AVERAGED adelic-height bound of the kind used by Holtz. It is
not automatically an all-complex-automorphism maximum for a particular
algebraic Gram witness. The old formal `HeightLe` endpoint expects its
stated maximum quantifier. Equation (8.2) belongs in the signed
subspace-height comparison unless that formal interface is separately
extended and checked. No existing theorem's hypothesis is silently
weakened.

## 9. The relative theta-image quantity still required

Even a successful bound for the actual input U is not a bound for its
single-lift image with all relative terms removed. For an injective
actual theta map u, the intrinsic image height has the schematic exact
form

    H(uU)=H(U)+average log det(u^*u)
                -2 sum_p average_nu image_index_nu log p, (9.1)

with the actual input and saturated output lattices and their actual
metrics; fractional image indices are retained with sign if needed.
This is just the determinant and saturation formula, not a new estimate.

Thus the next arithmetic datum is the signed, relative image-index or
saturated pairing determinant on the actual selected family. The source
full-chain short-form supplier cannot be silently applied to a different
single-lift image. Conversely, a direct intrinsic source pairing theorem
could control that datum without selecting another badly conditioned
basis. The complementary isometry and determinant bound make that
question cleaner, but do not prove the necessary relative arithmetic.

## Source files inspected

* [MinorBasis.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/MinorBasis.lean): universal integral minor basis.
* [Gram.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/Gram.lean): kernel identity, Gram positivity, Gram/Fock relation.
* [WeightRepBasic.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/WeightRepBasic.lean): actual determinant-twisted representation, conjugate Gram invariance and integral entries.
* [ChainValuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean): `IsShort`, `span_isShort_eq_top`, exact gauge and all-sigma quantifiers.
* [IndexTypes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean): endpoint row parameters.
* [GoodIdempotent.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean): actual endpoint auxiliary weight, original good subspace and projector.
* [Magnitudes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean): k and m even, R+1=k+m, source rank and scale inequalities.
* [ClassReps.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/ClassReps.lean): exact gauge covariance and finite class-value evaluation.
* [LevelForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean): the actual class-sum `innerAt`, `normSqAt`, and integral-pairing bound.
* [AlgebraicForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/AlgebraicForms.lean): exact Petersson/class-sum conversion under `ofAlgForm`.
* [Original-layout SpanningTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean): first and second moments and the exact principal-space dimension used in the companion paper deduction.

---

## Independent review of the complementary Weyl and intrinsic-height attack

### Verdict and scope

The revised construction in this report is valid on paper through
the intrinsic upper bound for the actual untwisted theta image in section 8.
I independently checked the complementary polynomial construction, its
integral Gram isometry and gauge intertwiner, the torus determinant argument,
the coherent class-coordinate lattice calculation, the projection index,
the finite-group dimension deduction, and the final operator-height argument.

Three material issues in earlier drafts have been repaired: the transpose
in the complementary kernel identity; the distinction between the actual
class-sum metric and the Petersson metric; and the need to prove algebraicity
of the cleared theta **matrix**, rather than infer it from algebraicity of
its range. None of these repairs requires declaring a period scalar
algebraic or assigning a desired norm to the native object.

These are paper deductions from the pinned source
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.
They are not newly replayed Lean theorems. This review does not claim the
resulting upper bound closes the signed native budget or supplies a relative
theta-image determinant estimate.

### 1. Polynomial complement and the exact metric

For column multiplicities at proper heights, put

\[
c=\sum_{1\le h<R}\kappa(h),\qquad
\ell=\sum_{1\le h<R}h\kappa(h),\qquad
\kappa^\vee(h)=\kappa(R-h).
\]

The map
\[
C_\kappa f(X)=(\det X)^c f(X^{-T}J)
\]
preserves the integral polynomial modules: Jacobi complementation introduces
one determinant denominator for each of the exactly \(c\) minor factors.
Its square is \((\det J)^c I\). Consequently its matrix in the actual
universal integral minor bases is unimodular. No bound for a straightening
matrix and no unproved choice of a special tableau basis is needed.

For \(A=Y^TX\), the correct identity is
\[
F(Y)^TF(X)=JA^{-T}J,\qquad F(X)=X^{-T}J.
\]
The transpose matters in this displayed formula, although it does not
change the principal minors used in the kernel proof. Applying complement
in both variables to the actual source kernel proves
\[
G_{\kappa^\vee}=U^TG_\kappa U,\qquad U\in\mathrm{GL}_D(\mathbb Z).
\]
This is an integral isometry of the original Gram forms. It is not an
identification with an inverse Gram form or with the Fock form. Tensoring
the construction over the colored places preserves the same assertion.

The determinant-twisted intertwiner is
\[
\rho_{\kappa,e}(g)U
 =U\rho_{\kappa^\vee,-e-c}(g^{-T}).
\]
For unitary \(g\), use \(g^{-T}=\bar g\). In the actual finite gauge,
\((\bar g)^{-1}=g^T\) and the integrality of both \(U\) and \(U^{-1}\)
give an exact supremum-norm isometry. The determinant character must remain
inside this formula; a norm-one unitary determinant need not be a unit
at an individual split place.

The short-form supplier is applicable to the conjugate free level and the
complementary weight. Transporting the forms back and only then applying
the original good projector preserves the required original level and
good space. The endpoint calculation
\[
\ell^\vee=mS+f(m^2R^8-mR/2)
\]
is correct. It reduces this particular certificate, but its positive excess
in section 4.1 remains a statement about that certificate, not a lower
bound for the optimal intrinsic height.

### 2. Torus determinant bound

The auxiliary torus coefficient Gram
\[
(F_0)_{ij}=\int b_i(X)\overline{b_j(X)}\,dX
 =\sum_\alpha c_{i,\alpha}c_{j,\alpha}
\]
is positive definite and integral, so \(\det F_0\ge1\). It is used only
as a proof device. Fourier orthogonality, the actual kernel identity, and
Hadamard's inequality give
\[
\operatorname{tr}(GF_0)\le R^\ell.
\]
Applying arithmetic-geometric mean to \(G^{1/2}F_0G^{1/2}\), then using
the exact complement, proves
\[
0\le D^{-1}\log\det G\le\ell^\vee\log R-\log D.
\]
The colored-basis proof does not require the chosen basis to factor into
local bases. The symmetric-power calculation in section 6 also checks:
the Dirichlet mixture is uniform on weak compositions, and the conditional
entropy identity gives the stated bounds with the correct coefficient
\(H_R-1\).

### 3. Actual class metric, coherent gauges, and projection index

At the original free level, the finite evaluation model has dimension
\(M=m_WD\), and `LevelForm.innerAt_eq_stdClassSum` makes its metric
the direct sum of \(m_W\) copies of \(G\). This is the class-sum metric.
The Petersson metric has the additional scalar
\(1/[D\operatorname{stdLevelIndex}(K)]\); section 7.4 now preserves that
factor and correctly prevents counting it again as a separate saving.

The local lattice really is
\[
\Lambda_\nu=\bigoplus_c A_{c,\nu}^{-1}\mathcal O_\nu^D,
\qquad A_{c,\nu}=\rho(g_c^{-1})_\nu.
\]
Adelic representative entries need not be globally algebraic. The relevant
completions of the source field embed into the chosen coefficient-field
completions, which is enough to define these matrices. They are integral
invertible away from finitely many places; local commensurability gives a
coherent global lattice. The source left/right gauge invariances identify
these finitely many class conditions with the original all-point condition.

The contravariant unitary identity pairs \(\nu\) and \(\nu j\):
\[
A_{c,\nu j}^{T}GA_{c,\nu}=G.
\]
Thus the averaged finite determinant terms cancel at each rational prime,
including the full determinant character. They need not vanish separately.
The resulting full-space height is exactly
\[
H_{\rm class}(V)=m_W\log\det G.
\]
The same integral pairing, together with the product formula, gives the
nonnegative class height used for the orthogonal complement. The pertinent
source pairing lemma is in `LevelForms.lean`, not `ClassReps.lean`.

For the original projector \(E_0\), the source clearing factor is
\(N=|\mathsf G|\). Its conjugates remain orthogonal, since the coefficient
field can contain the original finite action and central character
coefficients in a Galois CM field. The index quotient is both
\(E_0\Lambda/\Lambda_U\) and
\((1-E_0)\Lambda/\Lambda_{U^\perp}\). It is killed by \(N\), hence its
normalized local length is at most
\(\min(d,M-d)v_\nu(N)\). The orthogonal volume/index identity therefore
gives exactly
\[
\frac{H_{\rm class}(U)}d\le
\frac{m_W}d\log\det G+
2\min\!\left(1,\frac{M-d}d\right)\log|\mathsf G|.
\]

### 4. The new dimension fraction is correctly normalized

I checked [NATIVE_GOOD_FORM_DIMENSION_20261203.md](NATIVE_GOOD_FORM_DIMENSION_20261203.md) against the original
`Spanning/SecondMoment/SpanningTheorem.lean` and the compact
`Filling/RowDimension.lean`. The second-moment group sum is unnormalized:
there is no additional group-order factor in its supplied upper bound.
For \(q=|\mathsf G|\),
\[
A=\sum_g\rho(g)PP^*\rho(g)^*,\quad
\operatorname{tr}(RA)=q\|RP\|_{\rm HS}^2,\quad
\|A\|_{\rm HS}^2=q\sum_s\|P^*\rho(s)P\|_{\rm HS}^2.
\]
Hilbert-Schmidt Cauchy-Schwarz supplies the asserted rank lower bound.
The original principal-space dimension theorem and its subsequent local
formal-degree calculation give the equality \(M=qB\), not merely an
upper bound. Thus
\[
\frac dM\ge\rho_b=\frac{(1-5b^{-4})^2}{1+9b^{-4}}
\]
is valid, with \(C>0\) and \(1-5b^{-4}>0\) satisfied by the actual
parameters. The bound \(\rho_b^{-1}-1\le20b^{-4}\) is valid already
for \(b\ge4\). Combining it with the preceding index estimate proves
the numerical bound (7.4) without an unknown dimension ratio.

### 5. Matrix algebraicity and the actual theta-image upper bound

Range descent alone would not prove that \(T=c_\pi\mathcal K_1\) is an
algebraic map. The revised argument supplies the missing assertion:

1. Choose a finite class-coordinate basis over the input coefficient
   field. One nonzero rational integer clears it in all the coherent
   input lattices, simultaneously at every prime and embedding.
2. Untwisted conductor one makes the actual cleared-kernel integrality
   apply at every finite place. This implication uses integrality of the
   input; it does not require its earlier short-basis norm bound.
3. Choose one prime where the finitely many fixed output representatives
   are integral invertible. `weylGauge_le_one_iff` bounds every output
   coordinate under **every** field identification with the p-adic field.
4. The field-extension proof of `isAlgebraic_of_padic` works at this
   chosen prime. A transcendental coordinate could otherwise be sent
   to a transcendental p-adic element of norm greater than one.
5. Divide by the fixed rational clearing integer. The finite matrix is
   algebraic and its entries belong to one finite extension.

No claim about algebraicity of \(c_\pi\) by itself follows or is needed.
The output extension need not be CM: an ordinary finite normal enlargement,
the actual all-embedding metrics, and the all-place map bound suffice for
the height comparison.

I independently fetched `MemberKernels.lean`. The second conclusion of
`Parameters.norm_jet_le_of_isAdmissibleComb` quantifies over **every input
vector**. It is therefore a genuine operator estimate for each class pair.
With free input weights equal to one and target stabilizer weights at most
one, Cauchy-Schwarz yields
\[
\|Tz\|^2\le m_Vm_W C_L^2\|z\|^2.
\]
The class count is \(m_W\), not \(m_W^2\), in this operator comparison.
Finite integrality makes the exterior map nonexpanding. Consequently
\[
\boxed{\quad
\frac{H_{\rm output}(TU)}d\le
\frac{H_{\rm class}(U)}d+\log m_V+\log m_W+2\log C_L.
\quad}
\]
The explicit multiplier retains every factor of the actual anchored
endpoint equation (17.7), including the output weight factorials and
the algebraic-level, vacuum, and period normalization.

The two source-note references should always be distinguished:
`NATIVE_ANCHORED_SOURCE_REALIZATION_20261203.md` supplies that operator
multiplier in (17.7); `NATIVE_THETA_JET_RECOVERY_ATTACHMENT_20261129.md`
section 17 supplies the earlier range descent. Their equation numbers
refer to different assertions.

### 6. What this establishes, and what it does not

The revised paper argument supplies an intrinsic height bound for the
actual good input and then for the actual cleared untwisted theta image.
It avoids the previous short-basis cost in this particular height route,
while retaining a quantified projection index and the original operator
normalization. It does not set the true output saturation index to zero.

The bound is an **averaged adelic subspace height**. It is not a proof of
the old `HeightLe` interface's maximum over all complex automorphisms of
a chosen Gram witness. A native use must preserve that distinction.
The selected-family signed relative determinant, its finite contents,
and the final comparison with the native budget remain separate tasks.

All the newly composed complement, intrinsic-height, dimension-fraction,
matrix-descent, and operator-height conclusions still need their own
native formalization and hosted kernel replay before being described as
Lean-verified. No local Lean was used in this review.

### Primary source links

- [Minor basis](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/MinorBasis.lean), [Gram kernel](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/Gram.lean), and [weight representation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/WeightRepBasic.lean).
- [Short-form supplier](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean).
- [Actual class metrics and pairing](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean), [gauge invariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/ClassReps.lean), and [Petersson conversion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/AlgebraicForms.lean).
- [Original named moment and dimension theorems](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean) and [compact exact dimension calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/RowDimension.lean).
- [All-identification algebraicity lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/CM/Genus/QuadraticZeta.lean) and [actual all-vector kernel estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MemberKernels.lean).
