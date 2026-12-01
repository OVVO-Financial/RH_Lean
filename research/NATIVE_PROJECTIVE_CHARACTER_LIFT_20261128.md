# Cross-coordinate attack: projective primitive character lift

Single active PR #1214. No terminal theorem imported. This attacks the
finite/real asymmetry in pinned compact Alpoge LiftCharacters.lean:41-51,
128-169 and the paired recovery in NamesAtSplitLevel.lean:212-255.
The construction is an elementary level-prime analogue, not an asserted
reconstruction of the entire theta lift or its Hecke scalar.

## 1. Genuine projective character transport
Let p be an odd prime, chi a nontrivial character of F_p^* with chi(0)=0.
On p affine seats and an additional infinity seat define B(s,t)=chi(s+t),
B(infty,t)=B(s,infty)=1, B(infty,infty)=0. This is an actual projective
bilinear character matrix, not an ordinary cyclic DFT. For t!=u the
affine correlation sum is -1 (Jacobi sum, or the bijection
(s+u)/(s+t) to F_p minus {1}); infinity adds +1. Diagonal correlation
is p-1+1. Thus B^*B=p I, for EVERY nontrivial character and all complex
conjugates. If X is any physical frame padded by zero at infinity,
Y_chi=B_chi X/p satisfies Y_chi^*Y_chi=X^*X/p. For rank r this earns
r log p in squared log volume, independently of the depth profile.
The actual wheel rows can be divided into affine blocks of p consecutive
quotient seats, with their original layer labels, and the leftover
rows unchanged. There is no rank gain from adding the zero seat.

## 2. Local one-sided economy
Choose a primitive multiplicative character with coefficients in
Q(zeta_(p-1)). This field splits completely at p. At each embedding
choose the character whose reduction is t -> t, via the Teichmuller
identification of (p-1)th roots with F_p^*. Its reduction B_1 has
exactly two moments: for v=(v_t,v_inf),
  A=sum_t v_t, C=v_inf+sum_t t v_t,
  (B_1 v)_inf=A, (B_1 v)_s=s A+C.
The map v -> (A,C) is surjective on the full seat space. On any fixed
source column frame, imposing these two congruences costs index at
most p^2. For this chosen embedding B_chi/p is integral on that
submodule; outside p all coefficients are integral (p is a unit).
The real squared volume saving r log p exceeds the single-sided
index bill 4 log p when r>4. This is a genuine independent
archimedean contraction and one-sided local preimage estimate;
it is not yet a global height comparison.

## 3. Conjugate cost, exact on the physical affine block
At the same embedding the conjugate character reduces to t^(p-2).
With v_inf=0, the reduced coordinates of B_bar chi v are the
values of the polynomial
  P(s)=sum_{j=0}^{p-2} binom(p-2,j) s^(p-2-j) sum_t t^j v_t.
Every binomial coefficient is nonzero mod p. Since deg P<p, vanishing
on F_p forces all p-1 moments zero. The Vandermonde evaluation of
polynomials of degree <=p-2 has rank p-1; its orthogonal kernel is
exactly the constant vectors (sum_t t^j=0 for 0<=j<=p-2).
The infinity equation is the j=0 condition. Constants also satisfy
the two degree-one equations. Thus joint clearing of the SAME
affine block at the embedding and its conjugate is precisely
the equality v_t = v_u modulo p for all seats t,u. On a padded
subset of fewer than p affine seats this means v=0.
The earlier apparent inexpensive all-place gain on arbitrary
rows fails. Choosing separate twists for the two conjugate factors
does not establish the upstream Hermitian common-table scalar.

There IS a genuine all-place cheap contraction on constant
full affine blocks: B_chi (a,...,a,0)=p a e_inf, by the character
sum, so after division by p the output is a single integral a.
Real energy drops from p |a|^2 to |a|^2; no finite clearing.
Both conjugates, every character, every place share this identity.
The source multiplicity pays for it, not signed Euler exponents.

## 4. Exact two-sided index on the actual wheel
For a site with d=r+1 layers, amplitudes y_0=-D_0 sum u_j,
y_i=D_i u_i (i>=1), choose p coprime to all D_i. The amplitudes
are exactly the hyperplane sum_i y_i/D_i=0 over F_p. Draw edges
between the layer labels of seats in the same full affine block.
Let the graph have k connected components C. Joint clearing
forces y_i=z_C on each component. Its intersection with the
physical hyperplane has dimension k-1 if at least one
sum_{i in C} 1/D_i !=0 mod p, else dimension k. Thus the exact
index exponent is d-k or d-k-1, respectively (r=0 interpreted
by the same dimension formula). Both actual beta and alpha
profiles on the same block partition have identical graph;
their index exponents differ by AT MOST ONE per site.
For a full block of actual slots all in one layer the cost
is zero. A mixed block pays only the actual equality constraints,
not the maximum degree. This supplies a new arithmetic dependent
rank statistic; no hypothesis of independent residue signs.

For equal block choices the contracted real metric depends on
the layer occupancy, not the profile: n'_i= (#untransformed seats)
+ (#transformed seats)/p. The actual squared Gram is the star
Gram with n'_i. If every row is transformed the signed volume
ratio cancels the contraction exactly. With some left over, use
the cofactor formula: the common product of layer counts
cancels in the relative log volume, and the residual normal
quadratic form changes by at most log(p)/2 per log volume
since n_i/p <= n'_i <= n_i. This cannot be relabelled an
extensive signed height gain. The reciprocal sums are an actual
potential new local asymmetry, but their uniform arithmetic
control and normalization remain unproved.

## 5. Coordinate audit
Square blocks/VF: actual consecutive slot addresses and their
repeated layer labels are preserved. NNS: exact full Gram
contraction, hence Co-Div synthesis before and after; separate
Co and Div may change, do not transport them independently.
Euler/prime exponents: the hyperplane relation is sum y_i/D_i=0,
and joint index is a modular reciprocal-depth rank test.
Fourier/Ramanujan: character autocorrelation -1 plus projective
seat, not cyclic DFT; full pure-block cancellation exactly.
Fock/jets: degree-one reduction and conjugate degree-(p-2)
moment filtration; this is the missing mean-vs-max local
calculation in explicit rank two, not the full upstream
degree-changing branching. Integral lattice/height: independent
one-sided index and exact conjugate index on the physical star.
Analytic/Mellin: contractions common to D/E cancel; no new
estimate on the nonzero critical-zero reading of L_x+U_x.

The unproved supplier is still the separate compatible reciprocal
height of the actual row lifts, as in upstream
ComparisonForms.exists_comparison_forms, HeckeValueHeight.heightLe_inv_ratio
and LiftVolumeHeight.heightLe_liftVolume_ratio. We cannot conclude
RH from the one-sided contraction. This is a new explicit local
model of why conjugate recovery and the common-table scalar matter.
No claim that the original required level prime fits within every
physical slot interval. Full-block compression can be applied at
eligible smaller fresh primes; uniform admissibility at the upstream
level remains a separate requirement.

Lean proof text covers the complex Gram, contraction, two moments,
and constant affine block. The p-adic reduction, polynomial rank,
physical graph index, and signed relative bound above are paper
deductions. Hosted compilation must pass before calling those Lean
declarations verified. The existing terminal acceptance is unchanged.
