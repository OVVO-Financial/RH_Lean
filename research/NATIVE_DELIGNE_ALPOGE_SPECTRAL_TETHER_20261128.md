# Exact Deligne–Alpoge spectral protection on the native NNS source

**Scope.** Complete mathematical synthesis USING the pinned upstream
quantitative height proof, not a new independent proof of its height
supplier in RH_Lean. No terminal RH/GRH theorem is imported, no new
conditional production interface or terminal declaration is added. The
strict #1214 native acceptance remains open. This is distinct from
Stage 1's extraction from the original 17-million-line proof: here the
compact edition's actual fixed-discriminant height comparison, spectral
isolation, and the native centered Gz observable are connected explicitly.
All formulas below are mathematical deductions; the new analytic
derivation has not been kernel-verified in RH_Lean.

## 1. Retain the furthest exact native observable

For every real x>=1 keep the literal statementOCGz from #1205:
 G(x)=sum_{n<=x} Lambda(n)(x/n-1)-x log x+(1+gamma)x.
No prime powers are deleted. At each positive integer N the existing
nativeAlpogeGz_eq_NNSHistory identifies G(N)=N H(N), where
 H=U-L+harmonic(N)-log(N)+gamma.
Thus the full NNS history, its partial-moment synthesis, the native
principal cyclic source, and G have already been identified exactly.
The three-scale residual E has the same critical pole reading; its
paper O(1) transfer and square-block weighted mismatch transfer are
consistent with the same observable. No need to invoke either
approximate transfer for the proof of the square-root bound.

For Re(s)>1 the Mellin integral from 1 to infinity is
 M_G(s) = -zeta'(s)/[zeta(s) s(s-1)]
          -1/(s-1)^2+(1+gamma)/(s-1).
This follows by absolute convergence and
 integral_n^infty (x/n-1) x^(-s-1) dx=n^(-s)/[s(s-1)].
The apparent singularity at 1 is removable. At any nontrivial zero
rho of multiplicity m_rho,
 Res_rho M_G = m_rho/[rho(1-rho)].
This is the exact invariant to protect, not a generic sum of signs.

## 2. The actual upstream source and quantitative constraint

Source pin: lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
Use grh-compact/src/New/Main.lean:121–167 and its actual dependencies:
 * Rows/HeckeValueHeight.lean:154–238, heightLe_inv_ratio and aggregation
 * Rows/ComparisonForms.lean:194–227, common comparison table
 * Rows/LiftVolumeHeight.lean:103–127, the independent ratio height
 * Endgame/LongForms.lean:18–96, reciprocal and forward height bounds
   on the SAME family, and existence of sufficiently many short rows.

For admissible fixed Parameters P and Data D, put d0=rowDim,
H=mainHeight, R=remainder, B=budget, L=logB B. On the same rows
the independently proved inequalities are
 d0(H-3L)<=V+2delta
 V<=n(H-mR+L)
 delta<=5 d0 log(1+b^2) B
 d0-n<=4d0/b^2, -(H-mR+L)<=b^2 x^99.
They imply mR<=4L+4x^99+10 log(1+b^2)B<=logB^2 B.
This is the upstream square-root saving: m is in [sqrt x,2 sqrt x].
The proof of the second-scale selection in
Endgame/OneSidedCriterion.lean and the exact remainder_eq give
 eventually primeError(d,M,x)<=x^(-1/2+8 epsilon)
 for every fixed admissible P=(M,d), 0<epsilon<1/100.
This uses no terminal theorem and is not inferred from RH.
The full supplier is used with its actual geometric witnesses,
not asserted to hold on our measured star or a count tensor.

For chi_d the Legendre character mod d, the actual lambdaClass is
 Lambda(n) 1_{n=1 mod M}(1-chi_d(n)).
Therefore x primeError is the same ramp functional as G, with this
actual multiplier and the exact compact centering
 x log x/phi(M)+x Re(logDerivMean d M 1).
Equivalently by finite character orthogonality, its ramp part is
 (1/phi(M)) sum_{xi mod M} sum_{n<=x} Lambda(n)
            xi(n)(1-chi_d(n))(x/n-1).
This is an exact arithmetic bridge at every real x, including all
ramified prime powers (character value zero where required).
It is NOT equality with the untwisted G itself; do not substitute
the native moving discriminant for the compact fixed parameters.
The prior ledger already documents their incompatible size hypotheses.

## 3. Deligne signal protection: exact spectral injection, not a
##    unitary similarity, a tensor sign assumption or a twist average

Assume a nontrivial zeta zero rho has Re(rho)>1/2. Choose
 1/2 < beta < Re(rho), beta<1, and set M=18480, a=M/2-1=9239.
This a is a unit mod M (M divisible by 4); each prime d in a
is 7 mod 8 and coprime to M, and satisfies Parameters.d_congr.
Use the independent quadratic-twist zero-density lemma
exists_entireL_quadTwist_ne_zero in
Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean.
It gives ONE fixed such d with every twisted entire L(s,xi chi_d)
nonzero in Re(s)>=beta, |Im(s)|<=|Im(rho)|.
The choice is before sending x to infinity. This is the precise
analogue of protecting the original eigenvalue in the Deligne
injection; it is not generic Fourier orthogonality.

By Endgame/PrimeError.lean:isPolar_primeError, the Mellin
transform of x primeError (equivalently the Laplace transform
of primeError(exp(v)) with factor exp((1-s)v)) has residue
 r_d(s) = [sum_xi ord_s entireL(xi) -
           sum_xi ord_s entireL(xi chi_d)]/[phi(M) s(1-s)].
At rho the second sum vanishes. The principal character modulo M
has L(s)=zeta(s) prod_{p|M}(1-p^(-s)); its entire normalization
and these finite Euler factors are nonzero multipliers at rho.
Thus sum_xi ord_rho entireL(xi)>=m_rho>0. The complex common
factor rho(1-rho) is nonzero, so phi(M) rho(1-rho) r_d(rho)
is a positive integer. In particular the original native pole
cannot cancel in the actual upstream comparison.

On the entire real ray s>beta the residues have nonnegative real
part: for beta<s<1 the twisted orders vanish and s(1-s)>0;
for s>=1 all orders vanish and s=1 is removable. Pick a fixed
0<epsilon<min(1/100,(beta-1/2)/8). The actual height-derived
bound in section 2 gives primeError(d,M,x)<=x^(beta-1) eventually.
Apply IsPolar.landau in Lib/Analytic/Landau/PolarLandau.lean:
all residues for Re(s)>beta must be zero. This contradicts the
nonzero residue at rho. The proof uses the actual quantitative
estimate and the actual twist-isolation lemma, not New.grh,
New.zeta_zeros_on_line, or any terminal RH declaration.
Functional equation symmetry now places every nontrivial zero
on Re(s)=1/2.

## 4. Earn the literal native square-root bound

Apply the classical smoothed explicit formula directly to the
unchanged native G. For x>=1, Perron's kernel x^s/[s(s-1)]
and the log derivative give
 G(x)=log(2 pi)+sum_rho x^rho/[rho(1-rho)]
           -sum_{j>=1} x^(-2j)/[2j(2j+1)].
For x>1 shift the integral from Re(s)>1 to the left using the
standard zeta contour estimates: the double pole at 1 gives
x log x-(1+gamma)x; the pole at zero gives log(2 pi);
nontrivial zeros and trivial zeros give exactly the displayed
residues. N(T)=O(T log T) ensures absolute convergence of the
smoothed zero series. The endpoint x=1 follows by continuity
and absolute convergence, since the ramp is continuous even
at integral endpoints. No unsmoothed prime count or truncated
prime powers were substituted.

By section 3, rho(1-rho)=1/4+(Im rho)^2>0.
The classical xi Hadamard product and log derivative at 0 and 1
give sum_rho 1/[rho(1-rho)]=2+gamma-log(4 pi)=c0
(zeros counted with multiplicity). Therefore
 |G(x)-log(2 pi)+sum_{j>=1}x^(-2j)/(2j(2j+1))|<=c0 sqrt x.
In particular G(x)<=c0 sqrt x+log(2 pi) for EVERY real x>=1.
Since the trivial-zero sum is between 0 and 1-log 2,
 |G(x)|<=c0 sqrt x+log(2 pi) as well.
c0 is about 0.046191418. This is a true square-root bound,
stronger than the original x^(1/2+epsilon) window target.
The classical explicit formula and xi identity are used as
standard mathematical results, not claimed to be newly
kernel-formalized in RH_Lean.

The exact existing native NNS equivalence now gives, for EVERY N>=1,
 |U_N-L_N+harmonic(N)-log N+gamma|
 <= c0/sqrt N + log(2 pi)/N.
At N=R^2-1 this is O(1/R), with explicit constant. The complete
candidate-removal inequalities follow through the existing
nativeAlpogeGz_eventual_rpow_iff_candidateRemoval, including the
original proper-power term. The #1205 complete-window type is
mathematically satisfied (take K=1, C=c0+log(2 pi), Y>=max(Y0,1)).
This uses the external upstream height proof; it must NOT be
declared a dependency-clean native supplier for #1214.

## 5. Return to the actual Li fan and tensors, no new cutoffs

The classical von Koch implication of the zero location established
in section 3 gives |pi(x)-Li_2(x)|=O(sqrt x log x).
With floor rounding <1 and the existing O(1) square-endpoint
VF/Li quadrature, the true prime-count path is contained in
a sufficiently wide canonical O(log^2 R)-shift Li/VF fan.
No pointwise local block equality is inferred.

On the actual ternary floor-Li mismatch from 4 to x=R^2,
let A=P-N and D=P+N as in NATIVE_TENSOR_LI_FAN_PERSISTENCE.
The diagonal count has D comparable to x/log x, not just an
upper bound. Here is an elementary lower bound that avoids
assuming independence of actual primes and Li arrivals:
Let f be the inverse of Li_2 on t>=2. At integer level j the
floor-Li jump occurs at ceil f(j); f'=log f.
For large x choose an odd integer m with
 [m,m+1/4] subset [log x-4,log x] (possible since odd
 integers are spaced by 2). Restrict consecutive Li levels to
 f(j) in [exp m,exp(m+1/4)] subset [x exp(-4),x].
There are J comparable to x/log x consecutive transitions
whose real gaps belong to [m,m+1/4]. The integer ceiling gaps
are m or m+1. By telescoping the sum of the gaps, at most
J/4+1 are m+1, so at least 3J/4-1 are odd. Each odd gap
has an even endpoint, counted at most twice. At least
(3J/4-1)/2 Li arrivals therefore occur at even integers >2;
each is a literal unmatched negative mismatch. This proves
D>=c x/log x for some absolute c>0; the upper bound is
D<=pi(x)+floor Li_2(x)+O(1)=O(x/log x).

With |A|=O(R log R), the already-proved paper Krawtchouk
persistence converse for 0<|A|<=D/2 gives first nonpositive
degree k_*<=ceil(2 A^2/D)+1=O(log^3 R) in either orientation
(the orientation with nonpositive first moment has k_*=1).
This supplies the formerly requested tensor compensation
conclusion USING the actual independent upstream spectral
constraint. It does not prove it independently by tensor algebra.

## 6. Exact dependency boundary and next decision

The hybrid proof at mathematical level is complete; its
inputs include the compact geometric quantitative theorem,
quadratic twist zero-density, Landau, and standard explicit
formula. No terminal theorem is invoked. The strict native
bottleneck has NOT been solved. A completely native proof
must replace the independent reciprocal/forward height supplier
on compatible objects, not the above spectral injection or
already exact NNS/VF arithmetic. Importing this note's
conclusion as an axiom or naming the compact quantitative
estimate a native theorem is prohibited.

The reason this synthesis differs from the generic tensor
attempts is that the actual protected pole is a nonnegative
integer multiplicity after division by its common nonzero
factor. The comparison preserves it while the geometric
height argument controls the real quantity. The two distinct
independent suppliers are explicit. There is no remaining
gain to be earned by further partitions of the native source.
No #1214 acceptance criterion, workflow, pin, or terminal
declaration changed. The associated Lean change only repairs
the existing Li tensor compilation errors from run 46202095660.
