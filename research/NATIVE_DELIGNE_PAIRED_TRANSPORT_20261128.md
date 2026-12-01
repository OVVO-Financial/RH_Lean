# Deligne attack: one paired denominator and a literal affine trace injection

Work on #1214, preserve the original #1205 consumer and complete windows.
Sources: Zhang, On an elementary proof of Weil II, arXiv:2611.30749v1,
Proposition 1.5, Lemmas 2.1/2.2/2.6, Theorem 2.4 and Construction 2.5;
Alpoge remark.pdf p.3 footnote 3. In Zhang, weak Lefschetz concentrates
compact-support cohomology in degree k and injects the actual tensor
Frobenius spectrum into it. Bounding traces of all extension powers,
then taking tensor roots, protects the signal. This is NOT pointwise
negativity of an arbitrary weighted fiber. The native path bound is
already in NATIVE_PARSEVAL_PATH_AMPLIFICATION_20261128.md.

## 1. One denominator, arbitrary connected composition

Use the actual projective character matrix B=B_chi of the preceding
NativeProjectiveCharacterLift with B^* B = B B^* = q I, q prime.
For ANY operator W on these seats (not necessarily diagonal or
commuting), define
  T_chi(W) = B W B^* / q.
This is conjugation by U=B/sqrt(q). Hence
  T(W1)...T(Wk) = B (W1...Wk) B^* / q,
  tr(T(W)^k)=tr(W^k), det(T(W)^k)=det(W)^k.
The single denominator is exact, no repeated per-edge clearing.
At a selected q-adic embedding, choose chi reducing to t -> t.
The numerator reduces to B_1 W B_(q-2), while the conjugate reduces
to B_(q-2) W B_1. Write B_1=P Q, with Q the two source moments
and P the linear polynomial evaluation. The pair of numerators
vanishes on any source v satisfying
  Q W B_(q-2) v=0, Q v=0.
This is at most FOUR scalar conditions regardless of seat rank,
even if W is a product of k integral operators. Thus the ENDPOINT
common source sublattice has index <=q^4, squared log index
<=8 log q. On two integral profiles simultaneously, <=q^8
(or use the shared Q constraint to improve to q^6).
If W has rank one, both numerators have rank <=1, so <=q^2.
At primes other than q, the sandwich of integral operators is integral.
This applies to local embedding-dependent choices of chi; it does
not claim that the SAME fixed chi is cheap at all embeddings or
that every intermediate product is integral on the endpoint lattice.
The latter can require more constraints. No local denominator budget
at the actual depth primes is suppressed for rational W.

## 2. The actual complete residual can be amplified integrally

At real x>=4 let N=floor x, c=floor sqrt x, and
  t(n)=-Lambda(n) E_res(n/x), 1<=n<=N,
using the literal PrimitiveCertificate.residual. The exact source
transfer and the O(1) quadrature are the preceding paper proof;
sum t(n)=G_z(x)+O(1). Use integer v_n=floor(c t(n)), zero-pad to
q affine seats, q>2N (Bertrand gives q<=4N for N>=1), and set v_inf=0.
Then A=sum v_n satisfies
  0 <= c sum t - A <= N, |A/c-G_z(x)|=O(sqrt x).
The coordinate bound is O(c log x), from bounded E_res and Lambda.
The zero extension introduces no omitted term, including proper
prime powers. The Lean submission proves the floor estimate and
attaches it to the original residual on Fin(N+1), with the zero seat.

Let w=(1 on affine seats, 0 at infinity), W=v w^T. Its nonzero
eigenvalue when A!=0 is A; W^k=A^(k-1) W for k>=1. Moreover
w^T B^*=q e_inf^T because B w=q e_inf. Therefore
  T_chi(W)=(B v) e_inf^T,
  tr(T_chi(W)^k)=A^k.
This is integral at ALL finite places, for every character, with
zero new clearing and the same denominator cancellation for all k.
The normalization by c is external: we do not assert v/c integral.
For the original signed log-depth profiles the same transport can be
used separately on the two integral amplitude matrices; determinant
ratio powers are preserved. Applying it to a rational relative
operator cannot remove the actual Euler prime poles.

This is an exact native amplitude amplifier. It creates a rank-one
carrier from the actual source, not a genuine Frobenius tower, and
does not by itself inject A^k into an independently small operator.

## 3. Affine signal protection from literal zero seats

A real obstruction in Deligne is the possible loss of eigenvalues
when discarding a complementary degree. Here we can transfer the
rank-one signal into affine coordinates using an actual arithmetic
zero. Write y=B v=(y_aff,A). At any affine z with v_z=0,
B^* y=q v implies
  A=-sum_s conjugate(chi(s+z)) y_s.
Thus define ell_z(s)=-conjugate(chi(s+z)), C_z=y_aff ell_z^T.
Then C_z y_aff=A y_aff, tr(C_z^k)=A^k. If A!=0, y_aff!=0
by the displayed readout, and projection to the affine part is an
actual intertwining injection on the signal line. Every coefficient
is integral. This proves a finite, explicit signal transfer rather
than assuming a negative weighted fiber. It uses two Fourier factors
per signed source, which is exactly where the analytic cost differs
from Zhang's connected path.

Average over ANY nonempty set Z of literal zero seats, z=|Z|:
  ell_Z(s)=-sum_{a in Z} conjugate(chi(s+a))/z.
By the affine column correlations (diagonal q-1, off diagonal -1),
  ||ell_Z||_2^2=q/z-1,
  ||y_aff||_2^2=q ||v||_2^2-|A|^2.
Cauchy-Schwarz on the readout consequently gives exactly
  |A|^2 <= (q-z) ||v||_2^2.
For Z the complete zero set this is the sparse Cauchy-Schwarz
bound, sharp on constant nonzero weights. Thus the zero-seat injection
does not yield Deligne's square-root bound. This identifies the
independent analytic supplier still missing, even after the real
gain of a one-denominator paired transport.

More explicitly, take distinct original seats S=1,...,N and
padded zero seats Z=N+1,...,2N, in q>2N. The two projective
character factors restricted to these disjoint sets satisfy
  sum_s conjugate(chi(s+z)) chi(s+t) = -1  (z in Z,t in S).
Thus the two-Fourier transfer on S after identifying Z with S is
literally the all-ones matrix; multiplying by diag(v) gives
the rank-one operator with eigenvalue A. Its unweighted operator
norm is N, not sqrt(q). Sharing a single projective sandwich pays
finite recovery once but does not remove this real cost.

## 4. Obstruction to a generic single-kernel repair

Suppose a fixed complex matrix K on S has sum_i v_i as an eigenvalue
of K diag(v) for all real v in an open set. The characteristic
polynomial at sum v then vanishes identically as a polynomial in v.
Restrict to a one-coordinate vector: K_ii=1. Restrict to two:
K_ij K_ji=1. For three, det K_{ijk}=0, hence for
a=K_ij K_jk K_ki, a+a^{-1}-2=0, so a=1. All entries are nonzero
and K_ij=K_i0/K_j0, i.e. K is rank one. Its operator norm is
>=|tr K|=|S|. The argument includes |S|<=2 directly.
Even the constant-vector test alone rules out a square-root norm
for arbitrary v when |S| is proportional to q. Therefore a
single-kernel injection must use genuine arithmetic structure
of t(n), not an identity valid for every signed population.
The actual full residual may admit such an arithmetic-dependent
operator; this is not a no-go theorem for the native program.

## 5. Remaining independent gain

The correct Deligne target is a native arithmetic spectral
injection (or equivalent common-table scalar) whose REAL trace
power bound has q^(k/2+O(1)) rather than q^k growth, while
the full signed arithmetic signal survives. The conjugate-balanced
sandwich shows that repeated denominator costs need not grow
with k, and the zero-seat map supplies an actual affine trace
injection at the wrong real scale. On the complete rounded source
a bound |A|^k <= C_k q^(k/2+O(1)) (c log x)^k would suffice,
but none is asserted. The previous signed-fiber criterion is only
one possible sufficient route, not what Zhang's proof assumes.
Do not turn the unproved real estimate into a new closure interface.
All original acceptance criteria, including independent proof and
complete cofinal windows, remain unchanged.

Lean submission: exact multiplication, power traces, local four
moment factorization, rank-one traces, zero-seat readout, and
literal rounded residual cost. Character reduction, field
integrality, norm comparison and generic kernel classification
are paper deductions; hosted verification of new code is pending.
