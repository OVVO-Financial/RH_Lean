# Native partial-moment tensor: distinct prime sectors and conditional energy

Single frontier #1214. No new terminal interface. This attacks the
second square root in the previous Deligne readout with signed
partial moments on the ACTUAL calibrated prime residual
(PrimitiveCertificate.residual), not on independent prime occurrence
variables. The twist space below is an explicitly distinct finite
arithmetic construction.

## 1. One-sided aggregation and arbitrary-order sign synthesis

For child totals a,b, write u(a)=max(a,0), l(a)=max(-a,0),
P=u(a)+u(b), N=l(a)+l(b), c=min(P,N). Then
  u(a+b)^2=u(a)^2+u(b)^2+2u(a)u(b)-c(2P-c).
The actual merge compensation is nonnegative. Telescoping over
any binary partition of the original labels proves that root UPM2
equals leaf UPM2 plus the sum of convergent gains minus divergent
compensations. Same-sign negative reinforcement is irrelevant to
the upper-moment target. The scale still needs control of the net
interaction; no sign condition is imposed by this identity.

For a tuple, aggregate the 2^k partial tensor sectors by parity.
(C,D)*(C',D')=(CC'+DD',CD'+DC'); C-D is the signed tensor entry.
All sectors are nonnegative. Odd k preserves the one-sided signed
reading. The parity recursion is exact before any contraction.

## 2. Remove repeated prime labels at the square-root cost

At x>=4 put a_p=-log(p) E_res(p/x) for p<=x prime,
A=sum a_p, D=sum a_p^2. Boundedness of the actual residual and
elementary Chebyshev give D=O(x log x). The total contribution
from p^j, j>=2, is O(sqrt(x) log x): sum_{j>=2} theta(x^(1/j))
<=O(sqrt x+x^(1/3)log x)=O(sqrt x) for large x, hence even the
looser displayed bound suffices. Together with the previous
paper O(1) trapezoid transfer, A=G_z(x)+O(sqrt(x)log x).

Let e_k(a)=sum_{|S|=k} prod_{p in S} a_p, and F_k=k! e_k.
This is exactly the ordered distinct-prime tensor. Every subset
is an actual distinct squarefree product; unique factorization
makes its product address injective. By the signed parity expansion,
F_k is its even-lower minus odd-lower mass.

For S_j=sum a_p^j the permutation cycle-index expansion is
  F_k = sum_{sigma in Sym(k)} (-1)^(k-#cycles(sigma))
          prod_{cycle C} S_|C|.
Proof: expand prod_p(1+a_p z)=exp(sum_{j>=1} (-1)^(j-1)S_j z^j/j)
as formal power series and count permutations with given cycle lengths.
The identity permutation contributes A^k, and all other permutations
move m>=2 indices. For j>=2, |S_j|<=D^(j/2). If |A|>=2k sqrt(D)>0,
the total nonidentity absolute contribution, divided by |A|^k,
is at most sum_{m=2}^k (k sqrt(D)/|A|)^m <= 1/2, since the count
of permutations with m moved indices is at most k^m.
Thus
  |F_k-A^k| <= |A|^k/2.
No cancellation estimate is used. The stronger odd signed signal
survives deleting ALL repeated-prime sectors under a hypothetical
RH-scale violation. This is a real quantitative reduction, not a
claim that repeated terms are O(D^(k/2)) without that hypothesis.
At k=2: F_2=A^2-D; at k=3: F_3=A^3-3AD+2S_3.

For any fixed odd k, an independently proved upper bound
  F_k <= C_k x^(k/2+c) (log x)^k
on the complete cofinal windows (with fixed c independent of k)
would suffice: either A<=2k sqrt D or A^k/2<=F_k. Taking the k-th
root and choosing k large in terms of epsilon yields the native
window bound after paying proper prime powers. This is a target,
not a new conditional production declaration.

## 3. Exact tensor partial moments on an explicit Euler twist space

For each prime choose epsilon_p in {+1,-1}; all sign choices
are included with uniform weight. This is a finite cube with exact
Walsh orthogonality, also realizable via CRT on the unit groups
modulo the odd primes using their quadratic characters, with a
separate independent two-element coordinate for p=2. It is NOT an
assertion about random primes, the physical truncated wheel's
uniformity, or the admissibility of these twists in Alpoge's family.

For distinct products the characters epsilon_S=prod_{p in S} epsilon_p
are orthogonal. Consequently
  E F_k(epsilon)^2 = (k!)^2 sum_{|S|=k} prod_{p in S} a_p^2
                  <= k! D^k.
The inequality follows by retaining only the distinct part of the
nonnegative ordered expansion of D^k. For odd k the entire twist
space is invariant under global sign reversal, so the UPM2 and LPM2
are exactly equal and each at most k! D^k/2. This is an independently
earned square-root-scale partial tensor moment, not just a norm of
an algebraically transformed matrix. But the original reading is
F_k(+1,...,+1), not its twist average.

A more exact conditional decomposition: freeze signs on a prime
subset J, leave K free. Write b for the frozen signed weights.
Then the conditional polynomial expansion is
  F_k = k! sum_{T subset K, |T|<=k}
            epsilon_T (prod_{p in T} a_p) e_(k-|T|)(b_J).
Grouping by the number of free factors and orthogonality give
  E_K F_k = k! e_k(b_J)
  E_K F_k^2 = (k!)^2 sum_{j=0}^k e_(k-j)(b_J)^2 e_j(a_K^2).
The j=0 term is the squared conditional mean, and j>=1 is the
conditional variance. This is a tensor law of total variance across
the prime wheel filtration, with exact partial sign reassembly in
each coefficient. As the next prime freezes its sign, the mean
increments by k! epsilon_p a_p e_(k-1)(b_J); the conditional
increment second moment is (k! a_p e_(k-1)(b_J))^2.
The all-positive path is the original signed sum (a_p retain their
actual signs), not a random sample. Its increments do NOT have
conditional mean zero along that deterministic path.

## 4. Why the square-root saving cannot follow just from sign averaging

The previous Deligne source required a protected spectral injection,
not a rare sign-vector average. The original plus twist has mass
2^(-P) for P distinct primes. Nor can a generic k-wise or 2k-wise
independent finite sign family solve this by reducing its size.
If the degree-k subset characters are orthogonal on a finite
weighted family of size M, they form binom(P,k) independent
vectors in L2 of that family, so M>=binom(P,k). For uniform weight,
even the ideal Parseval bound and selecting a single row costs
sqrt(M) in the degree-k tensor, i.e. a factor at least on the
order of sqrt(P) after the k-th root for fixed k. More generally
the squared norm of the evaluation functional restricted to
the degree-k Walsh space is exactly binom(P,k) at every sign
point, by the orthonormal basis. This is a sharp universal
readout cost, independent of the choice of orthogonality space.
For all equal positive a_p the original F_k is order P^k,
whereas the tensor second moment is only order P^k (squared).
There is no contradiction.

The actual distinct-prime coefficient vector has more structure:
its entries factor over squarefree products, and it retains the
specific three-scale calibrated E_res. The open step is an
arithmetic-dependent bound for its overlap with the distinguished
all-ones character row (or an independent common-table height
comparison on precisely those tensors). Do not infer it from
Parseval, Möbius densities, or the variance identity.

Next attack: use the literal product addresses, prime-factor
filtration and actual Euler tests to estimate that distinguished
overlap. Pay both the conditional mean and all proper powers;
the diagonal variance is now independently bounded. Do not
increase the actual row rank by counting tensor labels.

Lean submission: binary upper merge, parity recursion, degree 2/3
collision identities, exact finite conditional-sign recursion and
all-degree squared moment identity and bound on the native prime
weights. The permutation estimate, sharper factorial constant,
conditional filtration and full real-window transfer above are
paper deductions, pending formalization. No RH-scale bound on the
distinguished untwisted tensor has been proved. Terminal gate
unchanged.
