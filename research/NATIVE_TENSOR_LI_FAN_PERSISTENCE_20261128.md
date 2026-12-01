# Tensor sign persistence and actual Li fan containment

Single frontier #1214. This note proves persistence, not the missing
uniform early-compensation theorem. No terminal theorem imported.

## 1. General weighted tensor theorem (paper proof)

For real a_i, let e_j be elementary symmetric coefficients of
prod(1+a_i z), e_0=1, A=sum a_i, D=sum a_i^2, B=max |a_i|.
If A>0, A^2>=8 K D and A>=4 K B, then e_j>0 and
e_j/e_(j-1)>=A/(2j) for 1<=j<=K.

Newton: j e_j=A e_(j-1)+sum_(l=2)^j (-1)^(l-1) S_l e_(j-l)
with S_l=sum a_i^l. |S_l|<=D B^(l-2). Assuming earlier ratios,
e_(j-l)/e_(j-1)<=(2j/A)^(l-1). Thus
 j e_j/e_(j-1)>= A-(2jD/A) sum_(h=0)^(j-2)(2jB/A)^h
 >= A-4jD/A >= A/2.
Base e_1=A. This is an unconditional theorem. A nonpositive
coefficient at degree k implies A_+<=max(sqrt(8kD),4kB).
Both signs of the actual calibrated residual occur by PNT, so
a positive real root forces some nonpositive coefficient even
before the degree cutoff. No upper bound on that first order at
subpower scale follows from the root alone.

## 2. Literal prime counts and the floor-Li fan

Use the already implemented VF_MID_FLOOR_LI_DISCRETE_BACKLOG.lean
and VF_MID_FLOOR_LI_SIGNED_POPULATION_BALANCE.lean:
 Q_r=floor(Li_2(r^2)), P_r=pi((r+1)^2)-pi(r^2),
 F_r=Q_(r+1)-Q_r, E_r=pi(r^2)-Q_r,
 E_(r+1)=E_r+P_r-F_r.
At integer n>=4, eta(n) is the actual prime-count increment minus
the floor-Li increment, in {-1,0,1}. Its sum over [4,R^2) is E_R-E_2.
Let P,N be the counts of eta=+1 and eta=-1, D=P+N,A=P-N.
Use a distinct-index tensor on precisely those original nonzero
sites, deleting only zero factors. Its generating polynomial
H=(1+z)^P(1-z)^N has e_1=A. For lower-wall analysis flip the signs.

Blockwise, H=prod_r (1+z)^P_r^+ (1-z)^P_r^- where P_r^+,P_r^-
are the unmatched-arrival counts within the true block. Its degree-one
coefficient on that block is exactly P_r-F_r. Alternative separate
arrival labels (one positive for every prime, one negative for every
Li event, even on coincident sites) multiply H by (1-z^2)^J, J the
count of coincident arrivals. They have the same first moment but
different higher coefficients; do not equate their tensors.
D<=pi(R^2)+Q_R+O(1)=O(R^2/log R) by elementary upper prime bounds.
The separate-arrival tensor has D asymptotic to 2R^2/log(R^2).

Differentiate H: (1-z^2)H'=(A-Dz)H. Hence
 (j+1)e_(j+1)=A e_j-(D-j+1)e_(j-1), j>=1.
As long as A>0 and A^2>=4KD, induction gives
 e_j/e_(j-1)>=A/(2j)>0, for 1<=j<=K. When the subtraction
coefficient is nonnegative, use the preceding ratio bound; when
negative, the recurrence only improves the ratio. Thus for any
k>=1 with e_k<=0, A_+^2<4kD if A>0. If A<=0 the upper
bound is trivial (use strict inequality only for D>0).
This is sharper than the weighted Newton theorem.

Also, for 0<A<=D/2 the first nonpositive order k_* satisfies
 floor(A^2/(4D))+1 <= k_* <= ceil(2A^2/D)+1.
Indeed if all e_1,...,e_(j+1)>0, then r_j=e_j/e_(j-1)<=A/j
for 1<=j<=D+1 by the recurrence. Positivity of the next requires
 A^2>j(D-j+1). Set j=ceil(2A^2/D), so j<=D/2+1 and the
necessary inequality fails. The lower estimate is the proved
persistence. For A<=0, k_*=1. Always e_(D+1)=0, but this
trivial cutoff is far too large. Equivalently, monic F_j=j!e_j
satisfy F_(j+1)=A F_j-j(D-j+1)F_(j-1). These are the leading
principal determinants of A I minus a symmetric tridiagonal
matrix with off-diagonal entries sqrt(j(D-j+1)). By Sylvester,
positive persistence through K is exactly A I-J_K positive
definite (K<=D+1). This does not provide an independent bound
on A, it identifies precisely what a spectral comparison must do.

## 3. Exact relation to the canonical Li fan

The canonical corner offset in VF_MID_CORNER_CHANNEL.lean is
 min(R/2,floor(C log^2 R)). For fixed positive C at large R, the
two Li wall distances at square endpoints are asymptotic to
 C R log R. VF_MID_LI_PHASE_FAN.lean already proves O(1)
uniform correspondence between VF and Li walls. Floor error is <1.

A uniform k_*^+ and k_*^- <= C' log^3 R for both orientations
of the actual site tensor therefore implies
 |E_R-E_2| <= 2 sqrt(D max(k_*^+,k_*^-)) = O(R log R).
It gives containment in a canonical fan with sufficiently large
constant C, not necessarily a prescribed narrow fan. Monotonicity
of pi and the Li change O(R/log R) between adjacent squares extend
the bound to every physical point, with an enlarged fixed constant.
A uniform subpower first-order bound instead suffices for the
RH exponent (via the classical analytic criterion), not a fixed
log^2-shift fan. The established one-sided lower channel route can
use only the sign-reversed deficit tensor. No existing production
consumer was replaced by a new conditional interface.

At a genuine first escape from a fan of width c R log R, the
appropriate orientation has A>=c' R log R and D<=C R^2/log R.
Thus it must stay strictly positive through at least
floor(c'^2 log^3 R/(4C)) orders. For prevention one needs an
INDEPENDENT arithmetic reason for compensation before that
depth. The count polynomial depends only on counts: an estimate
of k_* cannot be inferred just from its root or recurrence.

## 4. Counterexample to LOCAL compensation preventing GLOBAL escape

Take the actual deterministic F_r from floor Li, F_r~r/log r.
On every sufficiently large block prescribe a surrogate prime
count P'_r=F_r-floor(sqrt(F_r)). This is NOT a genuine prime
count. It satisfies the odd-site capacity 0<=P'_r<=r, has
P'_r/F_r->1, and its cumulative count satisfies the PNT.
One can choose this many odd surrogate prime-event sites avoiding
all F_r actual Li event sites since F_r+P'_r<r eventually.
In the deficit orientation each such block has signed total
d_r=floor(sqrt(F_r)), diagonal D_r=F_r+P'_r=2F_r-d_r.
Its second coefficient is (d_r^2-D_r)/2<=0 since d_r^2<=F_r<=D_r.
Thus EVERY individual block compensates by order two.

Nevertheless A=sum d_r is of order R^(3/2)/sqrt(log R),
D=sum D_r is of order R^2/log R. Global A^2/D is of order R.
The cumulative tensor persists positively through order cR,
and its deficit escapes EVERY fixed O(R log R) Li fan.
This disproves the implication from local order-two compensation,
capacity and even blockwise relative agreement to global early
compensation. It does NOT disprove early compensation on actual
primes; the missing ingredient is their cross-block Euler/owner
constraint. At order two the exact missing interaction is
 sum_(r<s)(P_r-F_r)(P_s-F_s), not just local phase symmetry.

The Lean submission NativeLiFanTensor.lean contains the literal
unit-sign polynomial, differential and coefficient identities,
positive persistence, its contrapositive and the first moment
on the actual existing square-site mismatch population. The
general weighted Newton proof, converse order bound, spectral
characterization, diagonal asymptotics and fan comparison above
are paper results. New proof text is pending hosted verification.
RH and the original #1214 acceptance remain OPEN.
