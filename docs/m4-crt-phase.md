# M4 exact CRT phases and the cost of absolute completion

This 2026-11-26 paper calculation connects the
[two-anchor reconstruction](m4-prime-square-lift.md#two-anchor-reconstruction-from-many-prime-endpoints)
to a finite Fourier condition sufficient for V. It exposes the remaining
signed estimate and tests two ways of discarding phases. No new visitation
estimate or Lean theorem is supplied. Review status belongs to the
[review record](agy-reports/m4-continuation-review.md).

## Exact residues and the remaining denominator

Use the reconstruction's L=L_N, P=P_N, G=gcd(P,L), M=PG, and
H=4*16^N*L. Work at N>=10 and, when using a canonical representative in
the height interval, M>H. This strict inequality holds eventually. Put

    a_p=47/15 if p=1 mod4, -65/21 if p=3 mod4
       =2/105+(109/35)*chi_4(p),
    e_p=v_p(L) in {0,1}, m_p=p^(1+e_p),
    C_(N,p)=16^N*a_p/p-sum_(j=N+1)^(p-1)16^(N-j)*A(j),
    r_p=L*C_(N,p) mod m_p.

The negative powers of 16 are rational p-units. Dividing the complete-block
identity gives S_N-C_(N,p) in p*Z_(p), so L*C_(N,p) is p-integral.
For integer z=L*x the initialized conditions are exactly z=r_p mod m_p.
The full future forcing sum is essential. CRT gives R in [0,M), and
the height inequality identifies R=L*S_N, not just its residue class.

Write L=G*D. Then gcd(D,P)=1 and log D=2N+o(N). All prime powers not
removed in G remain in D. Let b in [0,G) be the class specified by r_p mod p
for p dividing G, taking b=0 when G=1. Then

    R=b+G*u_*, 0<=u_*<P,
    u_p=u_* mod p
       =((r_p-b)/p)*(G/p)^(-1) mod p, if p divides G,
       =(r_p-b)*G^(-1) mod p, otherwise.

The first division is exact, and all displayed modular inverses exist.
The closed height bound becomes

    0<=u_*<=T<P, T=floor((H-b)/G),
    T=4*16^N*D if b=0, and 4*16^N*D-1 otherwise,
    S_N=b/L+u_*/D,
    (T+1)/P=exp(-(3-log16)*N+o(N)).

This very sparse height interval is not a uniform sample of the CRT classes.
Its selected class is determined by initialization.

The canonical carry cannot be dropped. If v_p represents (P/p)^(-1) mod p
and V=sum_p u_p*(P/p)*v_p, then u_*=V-P*floor(V/P). For e(t)=exp(2*pi*i*t),

    e(h*u_*/D)=e(h*V/D)*e(-h*(P/D)*floor(V/P)).

The last factor is generally nontrivial. Additive characters modulo P can
discard that carry; the real phase modulo D cannot.

## The finite consumer, with all phases retained

For J>=1, define

    B_j=sum_(s=1)^j16^(j-s)*A(N+s),
    beta_j=16^j*b/L+B_j,
    D_T(theta)=sum_(u=0)^T e(theta*u),
    Xi_N(k)=e(k*u_*/P)
           =product_(p|P)e(k*u_p*(P/p)^(-1)/p).

The inverse in the product is modulo p. The actual prefix at N+j is
beta_j+16^j*u_*/D. Finite Fourier inversion on Z/PZ gives exactly

    Z_(N,J)(h)=sum_(j=0)^(J-1)e(h*S_(N+j))
      =(1/P)*sum_(k=0)^(P-1) Xi_N(k)
          *sum_(j=0)^(J-1)e(h*beta_j)*D_T(h*16^j/D-k/P). (1)

All selected prime-square information is retained in u_p, unselected
prime powers in D, and the real representative in the height truncation.
There is no average over alternative initialized states.

Take the [positive-mean minorant](m4-transform-phases.md#a-sufficient-estimate-for-one-finite-block)
F(t)=mu+2*Re sum_(h=1)^K c_h*e(h*t), with mu>0, B=sum|c_h|>0,
and positivity only inside a strict target interval. The exact sufficient
condition is

    |the right side of (1)| < mu*J/(2B), 1<=h<=K.        (2)

Then sum_j F(S_(N+j))>0, giving an actual recurrence visit at index N+j+1.
For every target and threshold, one N above that threshold and one J
satisfying (2) suffice. No visit in every proportional window is required.
Applying the minorant directly to S uses B2 without a tail approximation.
Using pi*16^(N+j) instead costs at most
2*pi*|h|*sum_(j<J)E_(N+j), which must be retained.

Condition (2) is unproved. Formula (1) supplies an exact interface for a
new estimate, not that estimate itself.

## Exact hole propagation is not a quantum Fourier operator

A multi-step test retains more than the singleton CRT character. For a
block N,...,N+J let Q be the least common multiple of the reduced denominators
of S_N and A(N+1),...,A(N+J). It is odd. The last prefix denominator divides
Q, and the natural clearing lcm bounds Q above, so
log Q=6*(N+J)+o(N+J). The exact canonical recursion is

    a_(j+1)=16*a_j+c_j-Q*k_j,
    c_j=Q*A(N+j+1) in Z,
    k_j=floor((16*a_j+c_j)/Q), 0<=a_j<Q.

Each map F_j(a)=(16a+c_j) mod Q is a permutation. Let U_j be its unitary
action on the finite entry basis and P_j the diagonal projection onto states
avoiding the hole. For V_j=U_(j-1)...U_0 and
T_J=P_J*U_(J-1)*P_(J-1)*...*U_0*P_0, all pulled-back projections
V_j^*P_jV_j are diagonal and commute. If W is the set of surviving entries,

    T_J=V_J*1_W,  T_J^*T_J=1_W.

Thus the operator norm is 1 whenever any entry survives, regardless of a
small survival proportion. Arbitrary unit-modulus transition phases leave
this identity unchanged: a phase on a unique path creates no interference.
For the unitary DFT, F_Q*U_j*f(k)=e(-k*c_j/Q)*(F_Q*f)(16k mod Q).
The forcing supplies a phase and permutes frequency labels, not a second
Cantor support. Raw CRT, height and carry tests can instead be retained on
the original entry labels u in [0,T]; they are still commuting diagonal tests.

[Dyatlov--Jin, v3, Theorem 2 and (1.12), p.4](https://arxiv.org/pdf/1608.02238v3)
gives a fractal uncertainty estimate for 1_Ck*F_(M^k)*1_Ck, where C_k is
a base-M digit Cantor set with 1<|Alphabet|<M. The associated quantum baker
contains full and block Fourier transforms and smooth cutoffs (pp.1--2).
Its spectral gap is not a gap for the monomial operator above. Its base-power
modulus also differs from this exact odd grid; changing moduli would not by
itself repair the missing operator correspondence.

Hypothetical permanent avoidance does supply two classical Cantor coordinates.
Use B2/B3 with a strictly inner interval to transfer avoidance to
fract(16^n*pi), paying the tail margin. Choose a closed base-M cylinder
inside that interval, M=16^r. Aligned r-block digits then avoid one symbol v.
Their future coordinate u belongs to the corresponding Cantor set C, and
prepending these allowed digits by xi_next=(xi+d)/M keeps a second
coordinate xi in C. This is classical trapping in C times C, not a function
supported in both position and Fourier space. For the same alphabet an
interior allowed digit a gives the trapped fixed point u=xi=a/(M-1), while
the source uncertainty estimate still holds. An actual BBP-derived amplitude
or approximate eigenvector with the needed frequency constraint is absent.

Frozen packet `/tmp/pi-m4-fractal-phase-20261127/`, report SHA-256
`a5d412a105701942dbf953e3d522e2bfe8647141b3f78dbce9d12efb35933489`,
retains the full forcing identities, source contract/pages, criticism and
checker. Parent reconstruction, visual source inspection and unchanged-copy
replay passed: exit 0, identical receipt, originals preserved. The 47,504
finite structural checks use synthetic or explicitly changed entries, not
actual pi phases. Direct quantum-gap transfer and support-only refinements
are suspended; no universal visit estimate or Lean result was obtained.

## Height already forces a nonzero-frequency correlation

At h=0,J=1, equation (1) says

    1=(1/P)*sum_k Xi_N(k)*D_T(-k/P),
    (1/P)*sum_(k=1)^(P-1) Xi_N(k)*D_T(-k/P)
       =1-(T+1)/P ->1.

Thus a uniform-residue main term with error o(1) is already false at the
actual class before imposing any word restriction. For any finite A contained
in [0,T], the exact count is

    1_A(u_*)=(1/P)*sum_k Xi_N(k)*sum_(u in A)e(-k*u/P).

If the actual class lies in A, its nonzero-frequency part is 1-|A|/P,
which tends to 1. This applies to the exact forced avoidance set defined
by fract(beta_j+16^j*u/D) outside the target for every j<J. Its cardinality
alone does not determine membership of the selected class. No avoidance of
the actual pi orbit is asserted here.

For a fixed h>=1 and fixed j, the kernel in (1) peaks near
k=h*16^j*P/D, whose logarithm is 3N+o(N). The peak's grid width has
scale P/(T+1)=exp((3-log16)*N+o(N)). For varying j the center must be
reduced modulo P. On the circle, the number of grid points within
1/(2(T+1)) of h*16^j/D differs from P/(T+1) by at most 2; at such points
|D_T|>=(2/pi)*(T+1). The arithmetic correlation near zero does not bound
the phases at these moving centers. Xi_N has modulus exactly 1: its
factors are characters of the same k, not independent local sums.

## Two precise failures of absolute completion

For P>T>=0 and any real theta,

    (1/P)*sum_k |D_T(theta-k/P)| >=1.

Fourier inversion at any u in [0,T] gives a unit complex value, so this
follows by the triangle inequality. Taking absolute values separately for
each j in (1) therefore gives a certificate at least J. The specified
proper-interval minorant has mu/(2B)<1, so that certificate cannot prove (2).
This is a lower bound on a proposed upper bound, not on |Z_(N,J)(h)|.

Even retaining the j sum inside the absolute value has a limitation. Define

    C_(N,J,h)=(1/P)*sum_k
        |sum_(j<J)e(h*beta_j)*D_T(h*16^j/D-k/P)|.

This is the Fourier L1 certificate for the function
f(u)=sum_(j<J)e(h*(beta_j+16^j*u/D)) on [0,T], zero elsewhere in Z/PZ.
Inversion gives C_(N,J,h)>=|f(u)| for every grid seed u in [0,T]. Such
seeds preserve the actual b class and forcing, but need not satisfy u=u_*.
That is exactly the selection information the absolute value discarded.

Choose u nearest to D*(1-E_N-b/L). Since 0<=b/L<1/D, E_N<1/4 and
D>=4 eventually, this u lies in [0,D], which lies in [0,T]. For
x=b/L+u/D, |x-(1-E_N)|<=1/(2D). The exact tail identity gives

    16^j*x+B_j=16^j-E_(N+j)+16^j*(x-(1-E_N)).

Using |e(t)-1|<=2*pi*|t| and the checked B3 bound
epsilon_N=8/(15*(8N+9)) for every E_m with m>=N proves

    C_(N,J,h)>=J-2*pi*|h|*
                      (J*epsilon_N+(16^J-1)/(30D)).      (3)

For fixed h and fixed 0<eta<2/log16, uniformly over
1<=J<=(2/log16-eta)*N, this is (1-o(1))*J. Thus this combined absolute
certificate cannot prove a fixed strict cancellation ratio below 1 in that
range. Longer blocks and estimates retaining the signed Xi_N correlation
remain open. The construction does not replace the actual state or show
that its character sum is large.

The actual null state is again a discriminator. Its analogous reconstruction
leaves a denominator of logarithmic size 2N and the same Fourier formula,
yet

    |sum_(j<J)e(h*U_(N+j))-J| <=2*pi*|h|*J/(16N+18).

A successful A argument must use the actual signed residues and forcing
across consecutive indices. Modulus sizes, uniqueness and absolute values
alone cannot supply that distinction.

## Evidence and next question

Frozen report `/tmp/pi-m4-crt-word-20261126/report-v1.md` has SHA-256
`3baa6e5e8dd9a8ffd2027aad0526654dd8f673e366057ed3a1599035471ce2a0`.
The parent read its full report/checker, reconstructed the Fourier inversion,
carry, height and grid-shadow arguments, and replayed an unchanged checker
copy in a separate directory. It exited 0 with a byte-identical receipt:
1,828 local and 1,828 compressed residue checks, 46 CRT/carry cases,
24 actual affine propagation checks and 72 synthetic shadow identities.
All frozen hashes were unchanged. Synthetic tails check algebra and rounding,
not actual numerical phases; no pi digit search was made. The asymptotic and
Fourier arguments remain paper mathematics. Independent changed-file review
completed with no D/I/Q items; the review record retains its scope and limits.

The next useful question is a signed cross-index relation or estimate specific
to A and Ahat that fails for D. Restating the forced recurrence, discarding
beta_j, or averaging over all seeds would repeat the missing step. V and M4
remain open; this bounded diagnostic does not end the authorized research.

## Full mixed differences retain the largest denominator

A second consumer test uses the unrestricted mixed-prime relations directly,
without Fourier completion. Let Q be a nonempty squarefree product of primes
at least 7 and retain every transformed state:

    C_Q^c(k)=sum_(d|Q) mu(Q/d)*d*F_(T_(Q/d)c)(dk),
    B_Q=product_(p|Q)(p-chi_4(p)).

For each selected p, v_p(C_Q^c(k))>=2. In the real absolute value, for
fixed Q, C_Q^A(k) tends to pi*B_Q, C_Q^R(k) to 2*pi*B_Q, and C_Q^D(k)
to zero. Thus the A expression itself is not small. Cancelling its constant
by adjacent subtraction gives

    Delta_Q(k)=C_Q^A(k)-C_Q^A(k+1)
      =-sum_(d|Q) mu(Q/d)*d
          *sum_(j=dk)^(d(k+1)-1)16^(-j)*(T_(Q/d)A)(j). (4)

The smallest corner survives. Set a_Q=T_Q A and delta=91/65536000. For all
k>=1, uniformly in every such Q,

    |Delta_Q(k)+mu(Q)*16^(-k)*a_Q(k)|
       <=delta*16^(-k)*|a_Q(k)|.                       (5)

For j>=1 the elementary coefficient bounds are

    0<A(j)<=1/j, 0<-Ahat(j)<=1/j,
    min(A(j),-Ahat(j))>=40/(819*j^2).

For A the lower bound follows from its explicit positive quadratic numerator;
for Ahat, -Ahat(j)>4/(8j+2). A divisor d>1 contributes at most
(16/(15k))*16^(-dk). Relative to the d=1 term this is at most
(546/25)*k*16^(-(d-1)k). All such divisors are at least 7. Summing over
every integer d>=7, and using k*16^(-(d-1)k)<=16^(-(d-1)), gives exactly
delta. In particular the actual Delta_Q(k) is nonzero and has size at least
(1-delta)*40*16^(-k)/(819*k^2).

This failure of zero forcing persists after actual denominator reduction.
For even k>=2, K=Q(k+1) is odd. Both coefficient states have odd reduced
denominators; an explicit form is

    Ahat(j)=-2/(4j+1)-2/(8j+3)
                 -3*(j+1)/[(2j+1)*(8j+7)].

The last two factors have gcd dividing 3, cancelled by the numerator. A(j)
is a 2-adic unit for even j. In 16^(K-1)*Delta_Q(k), the last term in
(4) is -Q*A(K-1), a 2-adic unit, while every earlier term has an additional
factor of 16. Hence

    v_2(Delta_Q(k))=-4*(K-1).

If Delta_Q(k)=a/b is reduced, b>0, then 16^(K-1) divides b, gcd(b,Q)=1,
and Q^2 divides a. Its supplied reduced lattice step is Q^2/b. Therefore

    |Delta_Q(k)|/(Q^2/b)
      >=(1-delta)*(40/819)*16^((Q-1)*(k+1))/(k^2*Q^2)>1. (6)

The final inequality holds for Q>=7,k>=2: k^2<=16^(k-1) and
Q^2<=16^(Q-1) leave at least 16^11. For fixed Q the ratio grows
exponentially along arbitrarily late even k, including k coprime to Q.
Thus selected prime-square divisibility and this actual real smallness
cannot force the period-annihilated rational to vanish. No stronger
valuation or new avoidance-dependent estimate is ruled out.

For the full denominator cost, put L_K=lcm of the positive odd integers
at most 8K-1 and V=L_K/product_(p|Q)p^(v_p(L_K)). The legitimate scaled
modulus is product_(p|Q)p^(2+v_p(L_K)), giving the coarse step

    g=Q^2/[16^(K-1)*V].

The ordinary PNT gives log L_K=8K+o(K). The removed selected-prime part
has logarithm O((log K)^2), since Q<=K. Hence
log g=-(8+log16)K+o(K). All unselected odd prime powers remain. This
coarse cap is consistent with, but not needed for, the reduced bound (6).

There is also a precise limitation of separately relaxing word cells. For
the original C_Q^A(k), K=Qk, retain canonical integers z_d and fractions
theta_d of each transformed S_(dk-1). The exact expression is
sum_(d|Q)mu(Q/d)*d*16^(-(dk-1))*(z_d+theta_d). Separate cells of length
w give an interval of width at least 16^(-(k-1+w)); it exceeds g whenever
16^(K-k-w)>Q^2. Such an open interval contains a scalar lattice point.
This tests only continuous box relaxation, not an actual coupled avoidance
model. Initialization, forcing and the carry in S^Ahat=U-S^A cannot be
discarded. For eventual avoidance take k-1 beyond the specified threshold.

Adjacent subtraction also removes the old initialized prefix: (4) depends
only on coefficients at indices at least k. Replacing F_A(m) by F_A(m)+t
and F_Ahat(m) by F_Ahat(m)-t for m>=1 changes C_Q^A by t*B_Q but leaves
Delta_Q unchanged. Such a replacement loses the actual initialization;
it diagnoses information discarded by this auxiliary alone. It does not
refute combining the auxiliary with a separate initialized constraint.

The actual null state satisfies the same selected-prime bounds and
|C_Q^D(k)|<2*16^(-k)/k. Its small real values coexist with those constraints
while its recurrence avoids (1/2,1). The nonzero A period remains available
to a different argument; it was cancelled in the tested construction.

Frozen report `/tmp/pi-m4-mixed-consumer-20261127/report-v1.md` has SHA-256
`bb296725710eeb9a794122220572673c9365a1ce90a19ccccfcc41ad19a06022`.
The parent read its full report/checker, reconstructed the bounds and exact
dyadic argument, and replayed an unchanged checker copy with an identical
receipt and unchanged originals. It exited 0: 38 adjacent products, 60
selected-prime valuations, 19 reduced-lattice cases, 20 complete denominator
caps and 114 word-width comparisons. These finite checks do not certify
the universal paper argument. A useful new consumer must retain the actual
branch information and obtain an additional signed or avoidance-dependent
estimate. The raw period-cancelling route above supplies neither; V remains
open, and research continues under the unchanged contract.


## Short ordinary differences retain an exponential denominator

This paper test keeps the actual zero-initialized S_n and every new forcing
term. It assesses one proposed use of arithmetic differencing; it is not a
lower or upper bound for cancellation of the resulting complex phases.
Fix0<delta<1 and positive integer shifts h_1,...,h_r with H=sum h_i<=delta n.
For every fixed r, uniformly over these shifts,

```text
log den(Delta_(h_1)...Delta_(h_r) S_n) >=2(1-delta)n-o(n),
Delta_h f(n)=f(n+h)-f(n).
```

In fact this holds uniformly for1<=r<=n^(1/2-eta), for each fixed0<eta<1/2.
The denominator is reduced and logarithms are natural. The analytic input is
the already assessed PNT in the fixed progression1 modulo4; it is not newly
formalized or source-proof-audited here.

For integer X>=2, let L_X=lcm(1,...,X). An elementary order argument gives

```text
log gcd(L_X,16^h-1)
 <=sqrt X*((1+tau(h))*log X+tau(h)*log16),       h>=1.
```

Primes at most sqrt X contribute at most sqrt X log X, including all their
powers. A larger prime occurs to the first power only. Its order d modulo p
for16 divides h and p-1. For d<=sqrt X, the product of primes with that exact
order divides16^d-1, costing at most d log16. For d>sqrt X, p=kd+1<=X
allows at most sqrt X choices per divisor d. Summing gives the bound.
For any epsilon>0, tau(h)<=C_epsilon h^epsilon: use a+1<=2^a<=p^(epsilon a)
for all sufficiently large primes, and bound the finitely many remaining
prime factors by their finite suprema. Thus no prime-order randomness is assumed.

Take the common prime set

```text
P_(n,delta)={p prime: p=1 mod4,
                       4(1+delta)n+3<p<=8n+1}.
```

Each such p occurs exactly once in the original prefix through n, with
coefficient numerator4 or-1 and denominator p, so v_p(S_n)=-1. Every pole
denominator at indices n+1,...,n+H lies strictly between p and2p and is
therefore a p-unit. Expanding the differences gives exactly

```text
Delta_(h_1)...Delta_(h_r) S_n = W*S_n+C(n),
W=product_i(16^(h_i)-1),
```

where C(n) is an integer linear combination of A(n+1),...,A(n+H).
Consequently every prime in the common set not dividing W survives to
valuation-1 in the actual difference. No new forcing term is omitted.

The common prime product has logarithm2(1-delta)n+o(n) by the fixed-progression
PNT. With X=8n+6, the lost primes cost at most
`sum_i log gcd(L_X,16^(h_i)-1)`. For fixed0<epsilon<1 this is

```text
O_epsilon(sqrt n*log n*(r+r^(1-epsilon)*H^epsilon)),
```

using concavity to bound sum h_i^epsilon by r^(1-epsilon)H^epsilon.
For r<=n^(1/2-eta), choose epsilon<eta/(1/2+eta). The powers of n are then
at most1-eta and1-eta+epsilon*(1/2+eta), both below1. The loss is o(n),
uniformly over the stated shifts and depths. The common fixed-delta interval
also makes the PNT remainder independent of these choices.

For a fixed nonzero integer frequency ell,
`den(ell*x)=den(x)/gcd(den(x),abs ell)`, losing at most log(abs ell).
The same lower bound therefore holds uniformly over a fixed finite set of
nonzero minorant frequencies. This connects the discriminator to the existing
finite-frequency consumer, without providing that consumer's signed estimate.
It rules out reducing these actual differences to polynomial-size denominators
in the specified regime. It does not rule out cancellation at large denominators,
a different operator, or other depth and total-shift regimes.

### Prime activation has a dependent complement

For N>=1, take primes p=1 mod4 in(8N+6,16N+1]. Write r_p=1 or5 according
to p modulo8, j_p=(p-r_p)/8 and c_p=4 or-1. Define, for N<=n<=2N,

```text
R_N(n)=S_n-sum_(p:j_p<=n)c_p*16^(n-j_p)/p,
e(ell*S_n)=e(ell*R_N(n))*product_(p:j_p<=n)e(ell*c_p*16^(n-j_p)/p).
```

This is an exact factorization of the actual prefix. At N<n<=2N its complement
satisfies

```text
R_N(n)-16R_N(n-1)=A(n)-sum_(p:j_p=n)c_p/p.
```

The sum is essential: at N=7,n=12, both97 and101 activate, giving
`A(12)-4/97+1/101`. The earlier proposed singleton identity was false in
general; its N=4,n=5 fixture happens to have only41. Since A(n)=O(n^-2),
the complement cancels the whole first-order activation sum. Treating it as
independent of the prime factors loses actual structure before any estimate.

Changing the prime decomposition alone is also not a new consumer. Centered
CRT coefficients can individually be small: for pairwise coprime prime powers
q_p, L=product q_p, choose |a_p|<=q_p/2 with a_p*(L/q_p)=1 mod q_p.
Then sum a_p*(L/q_p)=1+kL, so for L*S_n integral,
`e(S_n)=product_p e(a_p*(L/q_p)*S_n)`. The cost is the growing joint product
and its full conductor, not necessarily exponentially large individual
Bezout coefficients. This is ordinary CRT factorization.

A usable source must control the explicitly coupled activated product at the
actual initialized numerator and in the required short window. The preliminary
smooth-modulus screen has not supplied that estimate. It is neither a full
source audit nor an impossibility result for all arithmetic exponential-sum
methods. No actual phase, raw prefix, digit or carry census was used; finite
checks cover only pole, order, coefficient and operator bookkeeping.
Review evidence is in the [continuation record](agy-reports/m4-continuation-review.md).
V, actual odd-carry infinitude and M4 remain open.

## Two smooth-modulus source contracts do not supply the phase estimate

The targeted source check retains the actual finite-minorant consumer above.
For scale comparison let t be the prefix scale and L be a proportional window
length. A natural common modulus is lcm(1,...,8(t+L)+6), which contains every
coefficient denominator through the window. The archived actual-denominator and
lcm estimates give log q and log rad(q) of order t and largest prime P of order t.
This scale comparison does not identify the actual phase as a source character.

[Chang, *Short character sums for composite moduli*, v2](https://arxiv.org/pdf/1201.0299v2),
Theorem 5, p.2, requires a primitive nonprincipal multiplicative character,
an integer interval of length L, and

```text
q > L > P^1000,
log L > (log q)^(1-c)
          + C*log(2*log q/log rad(q))*log rad(q)/log log q.
```

Here c,C are fixed positive source constants; nonprincipal is the convention
on p.6. The bound is of size L*exp(-sqrt(log L)). The mixed Theorem 8, p.38,
keeps those premises and permits a real polynomial twist of degree at most
(log L)^c. No primitive multiplicative-character representation of the actual
BBP phase is supplied. A general dependent complementary phase is not that
polynomial twist. Independently, L~t and P~t fail the first length condition;
the radical term in the second has order t/log t, exceeding log L. These are
failed hypotheses of this transfer, not lower bounds for the true sum.

[Wu--Xi, *Arithmetic exponent pairs for algebraic trace functions and applications*, v5](https://arxiv.org/pdf/1603.07060v5),
pp.10--11 and 19--23, uses positive squarefree q, admissible local trace
functions of uniformly bounded conductor, and the specified amiability of the
function and its Fourier transform. Its deformation is a function W on
Z/deltaZ with gcd(delta,q)=1, with its cost retained. The scalar estimate has form

```text
|sum_I K(n)W(n)| <<_(epsilon,c) L^epsilon*||W||_infinity
                                  *(q/L)^kappa*L^lambda*delta^nu.
```

The natural lcm is not squarefree. A suitable squarefree/coprime factor
separation and control of the remaining phase are additional requirements;
taking the radical alone need not leave a coprime quotient. The composite
denominator's coarse smoothness fits the premise that each prime
factor is at most q^eta for each fixed eta>0; it supplies none of the remaining
hypotheses. In particular it does not make the actual phase a controlled trace
function. The [strongest existing actual representation](m4-transform-phases.md#a-finite-logarithm-identity-removes-c0)
does remove the initialized exponential term: C(0)=0 for split primes and
U_n=C(n+1) on the specified pole-free prefix. Its natural rational and polynomial
sheaf conductors nevertheless grow linearly with the auxiliary prime. The
[restricted-prefix bounds](m4-transform-phases.md#restricted-prefix-interpolation-and-modular-taylor-error)
also exclude bounded-degree exact rational interpolation on long prefixes.
Neither statement rules out every possible restricted trace representation.
The single auxiliary prime is a different encoding and fails the coarse
smoothness premise of Theorem 4.3, although the general trace-function framework
allows prime q. Reduction after an actual p-pole is not licensed.

Even granting a hypothetical class match, each fixed inspected scalar exponent
pair with kappa>0 has normalized cost q^kappa*L^(lambda-kappa-1+epsilon),
which grows when L is of order log q. The trivial pair gives no saving.
The displayed A-process shifts must fit the interval; its fixed-pair balancing
choice has an exponentially large factor in this regime. Growing width needs
new uniform control of constants and conductor; Remark 9 and Theorem 8.1 retain
weakening savings and explicit factor costs. This rejects these proposed uses,
not all exponential-sum methods or all possible exponent pairs.

The exact activated product still has its dependent complement, with all
simultaneous activations summed. Modulus one alone does not make that complement
a permissible W: a suitable coprime period and its cost remain to be supplied.
A source on multiplicative-order time groups would likewise need an exact
coupled phase identity and a useful bound at the required length. That is an
unresolved source question, not a positive route established by this check.

Primary statements and selected theorem pages were inspected; no full source
proof, hidden-constant, external Lean or axiom audit is claimed. No theorem from
either source is adopted. The [review record](agy-reports/m4-continuation-review.md)
retains the scope, immutable sources and parent assessment. V/M4 remain open.

## Joint two-prime cancellation still leaves the complementary phase

The 2026-11-28 test builds on the
[growing-prime projection](m4-fourier-windows.md#growing-prime-projections-and-the-unscaled-branch).
It proves cancellation for a genuinely joint two-prime factor, then restores
the exact remaining phase. This is a paper result. No actual unscaled estimate,
Lean theorem or visitation premise is obtained.

Let X tend to infinity, choose distinct p,q in [X,2X], both 1 modulo8, with
`ord_p(16)>=p^(1/4)` and `ord_q(16)>=q^(1/4)`, and put

```text
L=floor((log X)^(1/3)), H=floor(X*L),
I={ceil(H/2),...,H-1}, N=|I|~X*L/2, P=p*q.
Q=lcm{den A(k):0<=k<H}, M=Q/P,
S_-1=0, S_n=16*S_(n-1)+A(n), Z_n=Q*S_n.
```

Such pairs exist eventually: fixed-progression PNT supplies logarithmic prime
mass X/4+o(X), whereas primes with small order divide the product of
`16^j-1` for j<=(2X)^(1/4), of logarithmic size O(sqrt X). No prime census
is involved. Both p,q divide Q exactly once for large X. Hence gcd(P,M)=1.
Fix `u=M^(-1) mod P`, `v=P^(-1) mod M` for the entire horizon and define

```text
G_n(h)=e_P(h*u*Z_n), C_n(h)=e_M(h*v*Z_n), e_m(t)=exp(2*pi*i*t/m).
e(h*S_n)=G_n(h)*C_n(h),
G_n(h)=e_p(h*Z_n*(qM)^(-1))*e_q(h*Z_n*(pM)^(-1)).
```

The same time exponent appears in both prime factors; no independence of
their averages is asserted. The real expression for G is `e(h*u*M*S_n)`,
an integer multiple of the actual phase. For the unreduced branch put
`a_n=Z_n mod P` in [0,P) and `b_n=(Z_n-a_n)/P`. Then

```text
e(h*S_n)=e(h*a_n/(P*M))*e(h*b_n/M),
a_(n+1)=(16a_n+J_(n+1)) mod P,
b_(n+1)=16b_n+floor((16a_n+J_(n+1))/P), J_(n+1)=Q*A(n+1).
```

All transitions here and below require **0<=n+1<H**. Q need not clear A(H).
The exact integer branch and zero initialization have been retained.

For ell=p or q, let t_ell=(ell-1)/8. The original pole r activates at
`e_(ell,j,r)=(8j+r)*t_ell+j`, since `8e+r=(8j+r)*ell`.
Quadratic reciprocity gives `16^t_ell=1 mod ell`. Each A clock, with offsets
1,4,5,6, has gaps 3t,t,t,3t+1. Their union partitions I into O(L) pieces,
without aligning those pieces to the joint period. Simultaneous activations
satisfy `mp-m'q=r-s`; every contribution enters J. On activation-free edges,

```text
G_(n+1)(h)=G_n(h)^16,
C_(n+1)(h)=C_n(h)^16*e(h*A(n+1)),
b_(n+1)=16b_n+M*A(n+1)+floor(16a_n/P).
```

Thus the complementary factor retains the original forcing at every step.
For fixed nonzero h its innovation is nontrivial eventually, since
0<|h|A(n+1)<1. Unit modulus does not supply independence or regularity.

### The joint estimate and its precise source use

For a fixed rational coefficient vector supported on **1<=r<=8**, let B be
any nonzero ordered partial

```text
B_(j,r)=sum_(k<j,s) c_s/[16^k(8k+s)]
          +sum_(s<=r) c_s/[16^j(8j+s)], j<=L.
```

An integer Q0 clearing the fixed coefficients makes
`Q0*16^L*(8L+8)!*B` a nonzero integer of absolute value less than X eventually:
its logarithmic size is O(L log(L+2))=o(log X). All clearing factors are
ell-units. Hence B is nonzero modulo either selected prime, uniformly at the
growing depths. For A every partial is positive: the first term of each
coefficient is positive and its remaining terms are negative, with positive
completed coefficients. The exact recurrence gives
`16^(-n)*Z_n=(Q/ell)*B_(j,r) mod ell`. Both primes have activated on I, so
every homogeneous projected piece has a unit coefficient for fixed h!=0.

[Bourgain–Chang, *Exponential sum estimates over subgroups and almost subgroups
of Z_q*, where q is composite with few prime factors](https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf),
Corollary4.5 on printed p.42, bounds a unit-coefficient sum of powers by
`t^(1-epsilon)` when local orders and length exceed `q^delta`.
The definition on p.38 bounds total prime-factor multiplicity, not merely
the number of distinct primes. P=pq meets it, and its local orders exceed
P^(1/16). Printed p.43 retains the local-order condition for incomplete sums.

The printed corollary omits an upper length bound. We use only lengths at
most the period, consistently with its set-of-powers argument; an unrestricted
repeated-period reading is not adopted. Put `d=ord_P(16)` and
`T=ceil(P^(1/16))+1<d`. Split any piece of length J into full d-periods and
a remainder r<d. Apply the corollary at d and at r>=T; bound r<T trivially.
For a uniform fixed epsilon>0 this gives

```text
|sum over a piece G_n(h)| <= J*T^(-epsilon)+T,
|(1/N)*sum_(n in I) G_n(h)| <= T^(-epsilon)+O(L*T/N) ->0.
```

This is joint cancellation modulo pq. It neither multiplies marginal means
nor completes the actual short window to the full denominator's period.
The primary statements and these pages were inspected; their full classical
proof chain was not audited or formalized here.

### Restoring the phase retains exponential conductor and correlation

For n in I the reduced actual denominator is q_n=P*m_n, gcd(P,m_n)=1.
The [denominator result](m4-prime-compression.md#the-evaluated-denominator-exponent) gives
`log m_n=6n+o(n)` uniformly on I. The value C_n(h) has exact root-of-unity
order `m_n/gcd(m_n,|h|)`: write S_n=A_n/(P*m_n) reduced and substitute
Z_n=(M/m_n)*A_n, using that v is a unit. The full value's order is
q_n/gcd(q_n,|h|). Ambient characters on Z/M and Z/Q instead have conductors
M/gcd(M,|h|) and Q/gcd(Q,|h|), respectively.

The common denominator satisfies `log Q=6H+o(H)`. Apart from finitely many
small primes, its support is primes 1 modulo4 up to 8H+O(1), and primes
3 modulo4 up to 4H+O(1). The unique first pole gives a nonzero residue;
higher powers contribute o(H). PNT gives the upper bound 4H+2H+o(H), matching
the reduced denominator at H-1. Even the weaker bounds 6H+o(H)<=log Q<=8H+o(H)
suffice to reject the restored source application. Its prime factors are at
most 8H+O(1), so their orders are below Q^delta for every fixed delta>0;
the available length H is also too short, and total factor multiplicity
is at least log Q/log(8H+O(1)), tending to infinity. Fixed h removes at most
log|h|. The complement also remains forced rather than a pure power sequence.
The preceding Chang and Wu–Xi contracts do not license this dependent weight.
These are failures of the specified transfers, not all exponential-sum methods.

The positive [comparison forcing F](m4-rational-forcing.md) exhibits the
missing correlation explicitly. For the null forcing D, with coefficients
`(4,-4,-2,-4,-1,-1,1/2)` at offsets1,...,7 and initialized state U_n, use

```text
R(n)=1/[2(8n+1)(8n+5)]-D(n)/8, R(0)=2/21,
F(n)=(15/8)D(n)+16R(n)-R(n+1),
W_n=(15/8)U_n+16^(n+1)*R(0)-R(n+1).
```

Every D partial is nonzero: 0<U_n<1/(16n+18) makes the penultimate partial
negative, the preceding one positive, and all earlier nonempty partials
larger. The unit argument therefore applies to D. Its residue transfers to F
except at O(L) indices where R(n+1) has p or q in its denominator. F's thirteen
fixed poles likewise yield O(L) pieces. Deleting the exceptional points and
using the same period split proves joint projected cancellation for F.

Define Q_F,M_F,Z_F,u_F,v_F,G_F,C_F by the same formulas. These moduli and
actual numerators may differ from A's; the primes, horizon, frequency and
restored statistic are the same. F has denominator exponent8 rather than6.
Since `W_n=16^n*(32/21)-E_F(n)` and E_F(n)=O(n^-2), at h=21,

```text
C_n^F(21)=conj(G_n^F(21))*e(-21E_F(n)),
(1/N)*sum_I G_n^F(21) ->0,
(1/N)*sum_I G_n^F(21)*C_n^F(21) ->1.
```

This is the fixed initialized positive, completely monotone F, whose phases
stay below11/21. Its rational constant remains a difference from pi. Moreover,
on ordinary edges the squared projected increment is
`2-2 Re G_n^F(315)`. Applying the joint bound at315, discarding O(L) exceptional
edges and using the O(H^-2) pointwise error gives

```text
sum_(consecutive n in I) |C_(n+1)^F(21)-C_n^F(21)|^2 = 2N+o(N).
```

Each increment has modulus at most2, so ordinary total variation is at least
N+o(N). Thus projected cancellation and unit modulus alone supply neither the
restored cancellation nor small variation. Actual A's correlation and
variation remain unproved. Further projection-only refinements are suspended;
the next bounded diagnostic tests the variation required by summation by parts
against the exact complementary recurrence. No useful bound is assumed.

The [review record](agy-reports/m4-continuation-review.md) retains I1/I2's scope
clarifications, the immutable packet, and limits of the synthetic identity
checks. No actual prefix, denominator, digit, carry or orbit census, originality
claim, Lean result, selected-time hit or V/M4 conclusion follows.

## Complementary variation requires more than the finite arithmetic data

The next 2026-11-28 diagnostic suspends the ordinary-variation repair.
It proves an exact cost, a small-variation implication for the actual orbit,
and opposite finite replacement-entry examples. It supplies no useful actual
variation bound. Keep the preceding Q=P*M, fixed h!=0 and exact G,C. On a
homogeneous piece n=N,...,N+J-1, the recurrence is
`C_(n+1)=C_n^16*e(h*A(n+1))`. The long pieces selected from the O(L) partition
have J comparable to X and N comparable to XL, so J=o(N). This is not asserted
of every piece.

Write g_j=G_(N+j), c_j=C_(N+j), U_j=sum_(i<j)g_i. Telescoping gives

```text
sum_(j<J) g_j*c_j
 =U_J*c_(J-1)+sum_(1<=j<J)U_j*(c_(j-1)-c_j).
```

If |U_j|<=B(j), the exact available upper bound is
`B(J)+sum_(1<=j<J)B(j)*|c_j-c_(j-1)|`. The preceding finite-period source
contract supplies `B(j)=min(j,j*T^(-epsilon)+T)`, with 0<epsilon<=1.
For V=sum_(j<J-1)|c_(j+1)-c_j|, the coarse normalized bound is
`(T^(-epsilon)+T/J)*(1+V)`. A sufficient budget is V=o(X^(epsilon/8));
V=o(J) alone does not ensure it. The position-sensitive bound may be better,
and neither small variation nor this certificate is necessary for actual
cancellation. No upper bound is reversed into a lower bound for the sum.
The finite identity is proved here; [DLMF2.10(ii)](https://dlmf.nist.gov/2.10#ii),
equations2.10.9–10, is a checked formula reference, not an imported analytic theorem.

Put d_j=|c_(j+1)-c_j|. The actual recurrence gives

```text
d_j^2=2-2 Re(c_j^15*e(h*A(N+j+1))),
Evar=sum d_j^2, Rvar=sum |c_j^15-1|^2,
|Evar-Rvar| <= 4*pi*|h|*(J-1)/(N+1)^2,
Evar<=2V, V^2<=(J-1)*Evar.
```

For n>=1, the numerator of A over (t+1)(t+4)(t+5)(t+6), t=8n, is
15t^2+151t+376. This bounds 0<A(n)<=n^-2. Its integral kernel
`x^(8n)*(4-2x^3-x^4-x^5)` is positive on (0,1), giving monotonicity and
`0<E_n<=1/[15(n+1)^2]`. Thus for J,N tending to infinity,
`V=o(J) iff Evar=o(J) iff Rvar=o(J)`. Sublinear variation would require
concentration near the fifteen roots of unity; this equivalence does not
prove that concentration.

There is a rigid implication when J>=2, V<=1/100 and
|h|A(N+j+1)<=1/100 throughout. Some fifteenth root zeta admits unique lifts

```text
c_j=zeta*e(theta_j), |theta_j|<1/250,
theta_(j+1)=16theta_j+h*A(N+j+1),
theta_j=-h*E_(N+j)+16^j*delta_0,
|delta_0|<=16^(-(J-1))*(1/250+|h|E_(N+J-1)).
```

Indeed the first edge puts |c_0^15-1|<9/100, so its angular distance to a
fifteenth root is <3/2000. The total chord variation adds at most1/400 to
the angular distance, yielding <1/250 for all vertices. The possible integer
in the lift recurrence has magnitude <=17/250+1/100<1 and is zero.
The exact tail recurrence then supplies delta_0=theta_0+hE_N.
Restoring G_N=e_P(r) gives some integer k with

```text
|h*16^N*pi-k/(15P)|
 <=16^(-(J-1))*(1/250+|h|E_(N+J-1)).
```

As an approximation to pi, the unreduced denominator is **15P|h|16^N**.
At J=o(N) the supplied precision has exponent1+o(1) relative to it, too weak
even to contradict an irrationality-exponent-two bound. No reduction of this
denominator is proved. Greedy partition into variation-at-most1/100 blocks
uses at most1+100V blocks, giving one length at least J/(1+100V); this cannot
enlarge the available window or improve the approximation contradiction.

The finite entry test preserves more arithmetic data than arbitrary weights.
Write S_N=K+r/(P*m) reduced, 0<r<P*m, m|M and log m=6N+o(N). Choose the
canonical 0<r_0<P with r=r_0+P*k_0. The entries

```text
S'_N=K+(r_0+P*k)/(P*m), 0<=k<m, gcd(r_0+P*k,m)=1
```

have exactly the same reduced entry denominator and integer floor. Moreover
`Q(S'_N-S_N)=P*(M/m)*(k-k_0)`, preserving both prime projections at subsequent
indices within the fixed horizon, in particular throughout the homogeneous
piece, under the actual A forcing. Reducing v modulo m gives v_m=P^(-1) mod m and
`C'_N=e_m(h*v_m*r_0+h*k)`.

Let eta=8|h|4^omega(m)/m. Every target angle has at least two such choices
within eta for large N: an arc preimage contains a k-interval of length at
least eta*m/|h|=8*4^omega(m), including a longer half at a boundary.
Mobius inversion bounds the admissible count in an interval of length W
below by `W*phi(m)/m-2^omega(m)`. Since phi(m)/m>=2^(-omega(m)), there are
enough entries to exclude the actual one. Also m>=(omega(m)+1)! gives
omega(m)=o(N), hence eta=exp(-6N+o(N)). No actual numerator is evaluated.

Choose target entry phases from the two exact forced paths
`c_j^slow=e(-hE_(N+j))` and `c_j^fast=e(16^j/17-hE_(N+j))`.
The ratio of an approximating entry path to its target is e(16^j*delta),
|delta|<=eta, so variation changes by O(eta*16^J). Tail monotonicity and
16=-1 modulo17 therefore give

```text
V_slow=O_h(N^-2)+exp(-6N+o(N)),
V_fast=2*sin(2*pi/17)*(J-1)+O_h(J/N^2)+O(eta*16^J).
```

These entries retain exact future A, entry denominator, floor and projections,
but lose zero initialization, actual prior history and any claim of equal
later reduced denominators. Neither selects the actual variation regime or
constructs an infinite avoiding orbit. The preceding F example separately
retains initialization while changing the forcing and total constant.

The useful actual Abel cost remains unproved. Its concentration reformulation
is not proposed as a new proof step; the variation route is suspended.
Independent review and 501 exact synthetic checks are recorded in the
[review record](agy-reports/m4-continuation-review.md). Those checks do not
certify trigonometric bounds, asymptotics, source theorems or actual states.
No Lean or V/M4 conclusion, actual-state census or originality claim follows.

## Global avoidance synchronizes a compensated fresh-pole erasure

Assume the actual recurrence misses(a,b),0<=a<b<=1, at every orbit index
i>=T, retaining y_(i+1)=fract(S_i). Fix rational a<tau<b and
 delta=min(tau-a,b-tau)>0,
 K_i=floor(S_i-tau), v_i=S_i-tau-K_i.
Then delta<=v_i<=1-delta for i>=T. These are cut-relative floors; their
increments K_i-16K_(i-1) are not asserted to be ordinary digit carries.
No global hole is claimed to exist for the actual sequence.

For prime p=8m+1,m>=2, actual zero history gives no p in any denominator
before m. Its first occurrence is the single4/p summand at m; there is
none again for m<i<4m. At4m the next forcing residue is-1/2 after
multiplication by p. Thus p*S_m=4 mod p and den(S_m)=pD_m, p not dividing D_m.
There are unbounded such primes: prime divisors of2^(2^k)+1 for k>=2
have distinct exact orders2^(k+1) for the base2, hence lie in1 mod8.

In a comparison only, replace4/p by t at m and use actual A again at all
later indices, with identical history before m. For eta=t-4/p the raw
comparison at m+j is S_(m+j)+16^j*eta. The first floor split is the
least j>=0 satisfying16^j*abs(eta)>v_(m+j) when eta<0, or satisfying
16^j*eta>=1-v_(m+j) when eta>0. The strict/weak difference is the half-open floor
cell. For m>=T, while16^j*abs(eta)<delta, both floors and their increments
agree under the global hypothesis. Once that absolute difference is at least1,
floor equality is impossible. Pure deletion t=0 stays p-free through4m-1;
for m>=T its first split is log_16(p/4)+O_delta(1).

A longer comparison uses the exact complementary entry lattice. Since
S_m-4/p has denominator dividing D_m, requiring the new entry in D_m^-1*Z
is exactly t=k/D_m, k integer. This does not cover all p-free rational
entries. Write4D_m=p*u+r,1<=r<p. The two closest one-sided offsets are
 eta_-=-r/(pD_m), eta_+=(p-r)/(pD_m).
They remove p through4m-1. A farther edit on the same side cannot improve
the uninterrupted floor-shadow horizon. The optimum is therefore among
these two, although the nearer edit need not maximize that horizon.

Let d_m=min(r,p-r)/(pD_m), and let J_m be the maximum first-split index
over this lattice. For eligible m>=T the exact bounds are
 ceil(log_16(delta/d_m))<=J_m<=ceil(log_16(1/d_m)).
The nearest edit gives the lower bound; every offset has magnitude at least
d_m, giving the upper bound. Since1/(pD_m)<=d_m<=1/(2D_m), the reviewed
paper estimate log den(S_m)=6m+o(m) gives
 J_m/m -> 6/log16 <3.
Thus even the best edit in this denominator-bounded lattice stops matching
before the next p injection at lag3m for sufficiently large primes. The
upper bound is unconditional; the matching lower scale uses avoidance.
The classical denominator asymptotic remains an explicit dependency.

The rational avoiding F has coefficients3/8 at offset9 and3/2 at offset1.
It already injects p at m-1 with p-prefix residue3/8; at m the residue is
15/2. Deleting its own current pole leaves6, so does not remove p. Erasing
at m-1 faces reinjection one step later. It lacks this specific actual
fresh single-pole/long-quiet-stretch signature, although elementary floor
synchronization is not BBP-specific.

An actual split while the amplified edit is below delta would contradict
the global cut gap. Neither r nor the next injection forces such an early
split. For any fixed0<c<6/log16, both closest offsets amplified through
j<=c*m tend to zero; infinitely many early splits would give actual late
approaches to the cut. No such placement is proved. The forced split at
absolute distance1 is not a hit. Extending bounded comparisons to a single
common-hole history forever or coherent all-prime removal is unjustified.

Immutable packet `/tmp/pi-m4-global-cut-erasure.q7aAA1/` contains corrected v2 report hash
`1a2d9921d29a8b5771bc0c9c5bb034e5e36a0531818d61207e0b01138a6a2f6e`,
checker hash `9c9cdc2805f5702a84b9326d72cfa46098d4bc233728e1baecb3cd2c97dddf20`,
and receipt hash `95ac74389b2e5e29f383916383a789e51154cff3458a3b397df972619a335296`.
Parent corrected captured replay passed3245 exact checks over11 primes17..257; stdout
matches the frozen receipt hash. Finite fixture cut minima are not eventual
holes, and observed splits certify no universal visitation claim. No Lean
changes. Independent mathematical/transcription review completed: D1 model
fixture coefficient corrected in v2 and rechecked, I1 split/tail qualifiers
applied, Q1 premature split remains open. V/M4 remain open.

## Nearby prime erasures admit compatible unit edits

Continue with the actual global cut-gap hypothesis and fixed tau,delta.
Fix r>=2 and C>0, and consider primes p_i=8m_i+1 with
m=m_1<...<m_r=M and M-m<=C*log m. The estimates below are uniform within
this span bound for denominator estimates once m is sufficiently large,
depending on r,C. Floor agreement also depends on fixed c,T,delta. Arbitrarily
late clusters exist for some C=C(r), by the already
used fixed-progression PNT: class1 mod8 has at least a constant times
X/logX primes in[X,2X]. Grouping them into disjoint r-tuples, whose total
diameters are at most X, gives one tuple of diameter O_r(logX). No
short-interval or bounded-gap theorem is needed.

There are comparison histories, identical to actual history before m and
with only the r fresh4/p_i summands replaced, that remove every selected
prime at every index n<4m and preserve all actual cut floors through m+floor(c*m),
for every fixed0<c<6/log16 and sufficiently late clusters. Compatible
choices exist for any prescribed signs of the local edits. This is an
existence statement in a flexible current-cofactor class, not a prescribed
nearest-entry algorithm or an assertion of actual avoidance.

At m_i let U_i be the unedited step from the current comparison history,
and B_i=U_i-4/p_i. Previous-state and forcing denominators divide the
current ambient lcm(1,...,8n+6); a grid output has denominator dividing
the unedited denominator. Ordinary forcing can add factors within that
ambient lcm. Future selected primes are absent before their own injections,
since8(m_i-1)+6=p_i-3. Each earlier erased p_j first reinjects at
4m_j>=4m>M for sufficiently late clusters, and cannot be introduced by
a grid whose unedited denominator lacks it.
Thus B_i is p_i-free. With D_i=den(B_i), U_i has exact denominator p_i*D_i,
by coprimality of the two denominators. Entries in D_i^-1*Z correspond
exactly to replacing4/p_i by k_i/D_i. An entry x_i/D_i has exact denominator
D_i if and only if gcd(x_i,D_i)=1. The lattice is based on the current
comparison, not necessarily the true S_(m_i).

Let b_n=den(A(n)) and E=lcm(q_(m-1),b_m,...,b_M). This clears actual,
comparison and pre-edit states through M even for nonunit entries. Since
b_n<=(8n+6)^4 and M-m=O_r(logm),
 log E=log q_(m-1)+O_r(log^2 m)=6m+o(m).
For an ordinary step V=16U+A(n), denominators d,d' satisfy
 d' divides d*b_n,   d divides16*d'*b_n.
So the logarithmic denominator loss per step is O(logm). Unit entries lose
only log p_i at each edit. Inductively, before choosing the i-th unit entry,
 log D_i=6m+o(m).
Only earlier unit choices are used in this induction; there is no circular
assumption that the current choice already preserves its denominator.

For w=omega(D), inclusion-exclusion over squarefree divisors gives at least
 W*phi(D)/D-2^w >= W*2^-w-2^w
units in any W consecutive integers. W=2*4^w suffices. Since D>=(w+1)!
and log D_i=O(m), w=O(m/logm), and hence W=exp(o(m)). Choose a unit numerator
in a block starting at ceil(D_i*U_i) or ending at floor(D_i*U_i), according
to the prescribed sign. The target is not integral; the resulting nonzero
edit eta_i has the chosen sign and abs(eta_i)<=W/D_i=exp(-6m+o(m)).

The exact difference from the actual raw state is
 sum_(m_i<=n)16^(n-m_i)*eta_i.
Through n<=m+floor(c*m), its absolute value is at most
 r*exp((c*log16-6)*m+o(m)),
which tends to zero. For m>=T, this lies below the actual cut margin and
preserves all floors and their increments. No comparison is claimed to
avoid the entire original interval. Simultaneous prime absence holds to4m-1;
for large clusters the matched window ends earlier because6/log16<3.

A matching unconditional upper bound applies to every successive regridding
in this class, including nonunit choices. At M, the actual denominator has
p_r but the comparison denominator does not, so their difference is nonzero.
E clears it, giving magnitude at least1/E. After M it amplifies by16 each
step, and equal floors are impossible by M+ceil(log_16 E). Thus under the
cut gap the optimized first-split lag from m has the same leading scale
6m/log16. The later forced split is not a target hit.

Thus these congruences do not force a premature split for every choice in
the flexible grids: for each prescribed sign pattern, compatible choices
exist. This does not decide a stricter
nearest-only selection, coherent removal across reinjection or an infinite
common-hole seed family. A new consumer must constrain actual selected
numerators or another genuine input, rather than count removable primes.

Immutable packet `/tmp/pi-m4-joint-cut-erasure.ohPFSI/`: report hash
`441e0d99c9410a2abe96679688a30202f3b8ac97c2c2357502c960584876cbf8`,
checker hash `a4b178384b376437b21ddbce81c46602f2e1ad4c7cdb55fd6b07fe72031ed27b`,
replay hash `e0e71de4dcb6a8a0383a5d62c83ff5125a8362f96f72857ab9b955838f2c0967`.
Parent replay passed22977 exact checks on three clusters and twenty sign
patterns, with stdout identical to the frozen replay. Finite fixture cut
minima are not eventual holes. The asymptotics and PNT use are paper inputs,
not certified by those checks. Independent mathematical/transcription review
completed: D1 reinjection-index wording corrected and rechecked; I1 span/
threshold and I2 existential-choice clarifications applied. Q1 nearest-only
case remains open. No Lean changes; V/M4 remain open.


## Alternative nearest erasures have small common losses

The prescribed nearest point need not have a unit numerator. At a fresh slot
p=8n+1, let U=K/Q in lowest terms, Q=pD and D=den(U-4/p). The unique
nearest D-grid entry is x/D, x=floor(K/p+1/2). Write

    e=p*x-K, eta=e/Q, G=gcd(x,D).
    0<2*abs(e)<p, den(x/D)=D/G.

The reduced denominator of eta still contains p. Choosing the slot fixes
this nearest point; choosing a different unit numerator is excluded here.
For the three previously fixed initialized clusters, nearest-only sequential
losses G are(9,1591),(117,1,3),(6123,5,23). Thus neither G=1 nor G<p holds
pointwise. These finite examples do not refute log G=o(n) eventually.

There is nevertheless a paper packing bound for alternative next slots.
Start from one actual or already-edited common state W at b, immediately
before the first candidate of the next group; end is its last candidate.
Thus m-1<=b<end<=M in the original cluster. An already-edited history here starts from actual
initialization and uses only earlier grid edits inside the original short
cluster. Require end-b=O(log m), including the distance from this common
state, not only the gaps between candidate slots. At every candidate n_i take only actual ordinary
forcing from W to form hypothetical U_i; do not commit earlier alternatives.
Let L=end-b and

    F=product_(b<n<=end)den(A(n)),
    E=lcm(den(W),den(A(n)) for b<n<=end).

All denominators are odd and Q_i divides E. Solving the ordinary recurrence
backward, and removing powers of16 by oddness, gives E dividing Q_i*F.
Both G_i and G_j divide E. With d=n_j-n_i and
H=U_j-16^d*U_i, F*H is integral, so gcd(G_i,G_j) divides the integer

    F*(E*eta_j-16^d*E*eta_i)
      =F*E*(x_j/D_j)-16^d*F*E*(x_i/D_i)-E*(F*H).

It is nonzero: eta_j retains its fresh p_j, while eta_i has no p_j.
Its absolute value is less than(8*end+1)*16^L*F^2. On a fixed
O(log m) candidate window this proves log gcd(G_i,G_j)=O(log^2 m),
uniformly in prior comparison choices. Re-base E on each current common
history: the larger global envelope would not alone bound E/Q_i by F.

For k alternatives, prime-by-prime valuation comparison gives

    product_i G_i divides E*product_(i<j)gcd(G_i,G_j).

Since E divides the original global envelope
lcm(den(S_(m-1)),den(A(m)),...,den(A(M))), log E<=6m+o(m), using
[the evaluated reduced-denominator exponent](m4-prime-compression.md#the-evaluated-denominator-exponent)
and polynomial forcing height over O(log m) ordinary steps. The least-loss
alternative therefore has log G<=(6/k)*m+o(m). More generally at most
floor(6/epsilon) alternatives in any such common-history window can have
log G>=epsilon*m, for fixed epsilon>0 and sufficiently late windows.
This counts alternative next choices, not sequential losses on one path.

Fix r>=2 and0<c<6/log16. Choose fixed k>=2 so
6*(1-(r-1)/k)>c*log16. In any sufficiently late close cluster of rk primes,
partition slots into r successive k-slot groups. In each group select the
least-loss slot (earliest on ties), commit its prescribed nearest edit, and
use ordinary actual forcing until the next group. If m is the first
candidate and m' the first selected slot, denominator reversal gives

    log D_i>=6m-sum_(j<i)log G_j+o(m)
           >=6*(1-(i-1)/k)*m+o(m).

The cost of the r selected primes and all ordinary denominator changes in
the short window is O(log^2 m). Thus every local error is at most
exp(-6*(1-(r-1)/k)*m+o(m)). The exact accumulated displacement is
sum_(n_i<=n)16^(n-n_i)*eta_i. It tends uniformly to zero through
m'+floor(c*m'). Under the hypothetical actual cut gap after T, for fixed
a<tau<b and delta=min(tau-a,b-tau)>0, both cut floors and their16-weighted
increments consequently agree through that horizon at sufficiently late
clusters. Actual history before m' is identical. All selected primes are
absent from comparison denominators before4m': they were absent before entry,
are erased there, and cannot reinject or be created by later grid edits.
This asserts neither actual avoidance nor comparison avoidance of(a,b).

Arbitrarily late close clusters of this fixed size exist by the already-used
fixed-progression PNT. In[X,2X], partition the class1mod8 primes into disjoint
rk-tuples; the sum of diameters is at most X and their number is bounded
below by a constant times X/log X. Some tuple has diameter O_(r,k)(log X).
No fixed bounded-gap theorem, growing-cluster uniformity or prime hunt is used.

The result selects slots. It does not settle first-eligible, every-prime or
an externally prescribed list of nearest edits, an infinite path or reinjection.
For a fixed prescribed r-slot close cluster, a cut-floor split by lag c*m
under the hypothetical global gap requires the earlier losses to satisfy

    sum_(j<r)log G_j >= (6-c*log16)*m+o(m).

Indeed every local error before then is bounded by
exp(-6m+sum_(j<r)log G_j+o(m)), while a split requires displacement at least
delta. The last edit's own gcd loss cannot enlarge its own local error.
This is a necessary condition, not a sufficient split or a target visit.

At a first actual edit, for an odd prime q dividing D exactly once,

    q divides G iff e+(Q/q)*(q*U mod q)=0 mod q.

Here Q/q is a q-unit and q*U is q-integral. Local principal-part compression
controls the latter residue but leaves the centered e and complementary
factor Q/q coupled and uncontrolled. Primes q<=lambda*m can account for at
most lambda*m+o(m) logarithmic loss by the ambient lcm/PNT bound, with higher
powers costing O(sqrt(m)*log m). A useful next test must control the same-e
relations on fixed-scale primes carrying positive linear logarithmic mass,
or produce a different actual canonical-branch inequality. Neither packing
nor individual residues supplies that estimate or actual late visits.

Immutable packet `/tmp/pi-m4-nearest-loss-packing.H3DBdSHi/`: report
`b6ebd729e6db63edf4003acf50d0c04a7740fbaf9ff76c21a9fd5b5246c6a8e7`,
checker `5cd5de6a1c1eafb07e4a504aaec43c63161f5b58923efcdb8d90a7921c7aad53`,
receipt `e33728e5d39b152b434d434bda3fc8a25d54470d5d2450e2eb09771eca1149e1`.
Parent replay matched1663 exact assertions byte-for-byte on the three old
clusters and two grouped selection fixtures, including nonunit overlaps.
Finite cut margins are not eventual holes, and these computations do not
prove the asymptotics. Independent review completed without defects. I1
common-history/span/envelope hypotheses clarified; the focused recheck
requested explicit m-1<=b<end<=M, now stated and checked by the parent.
Q1 actual same-error mass remains open. No Lean change; V/M4 open.


## Actual large nearest losses are rare, but do not select a real phase

At every actual fresh slot p=8n+1, consider the first hypothetical nearest
erasure, with Q_n=pD_n, x_n=round(Q_n*S_n/p), centered e_n=p*x_n-Q_n*S_n,
eta_n=e_n/Q_n and G_n=gcd(x_n,D_n). No edit is executed on this actual
history. For every fixed epsilon>0, at most O_epsilon(1) slots n in[X,2X]
have log G_n>=epsilon*n. Consequently at most O_epsilon(log X) such slots
occur up to X. These bounds permit infinitely many exceptions; they do not
assert pointwise log G_n=o(n) or control consecutive losses of an edited path.

Here is the strengthened paper proof. On(b,end] in[X-1,2X], L=end-b,
replace the earlier product by F=lcm_(b<t<=end)den(A(t)), and set
E=lcm(Q_b,F). The same odd-denominator reversal gives Q_i dividing E and
E dividing Q_i*F. For two fresh slots, the nonzero integer
F*E*(eta_j-16^(j-i)*eta_i) is divisible by gcd(G_i,G_j) and has absolute
value less than(8end+1)*16^L*F^2. F need not be odd.

Let v=8end+6 and h=8L+6. Every raw forcing denominator belongs to the
integer interval[v-h+1,v], so F divides its lcm. That interval lcm divides
binom(v,h)*lcm(1,...,h): at a prime ell, counts of multiples at each level
ell^j<=h are at least floor(h/ell^j); for levels above h through the
maximal interval valuation there is a multiple at every level. Hence

    log F<=h*log(e*v/h)+O(h).

This uses the elementary binomial estimate and the Chebyshev lcm bound.
The elementary ambient-lcm bound Q_b dividing lcm(1,...,8b+6) gives
log E<=C_0*X+log F for an absolute constant C_0. This uses only the
Chebyshev bound, not the sharper PNT-dependent evaluated-denominator
asymptotic. If k slots were heavy, packing would imply

    k*epsilon*X <=C_0*X+log F
      +binom(k,2)*(log(8end+1)+L*log16+2*log F).

Choose fixed k with k*epsilon>C_0, then choose fixed delta>0 small enough
and L<=delta*X. The additional coefficient is O_k(delta*log(e/delta))
and contradicts that strict inequality for large X. Cover the shell by
O(1/delta) intervals. No prime-count estimate is needed for rarity itself;
the fixed-progression PNT supplies many actual good slots if desired.

### Nearly complete numerator data still admit different finite windows

This tests the proposed use of rare loss in the Gaussian placement consumer.
Take N=2^s large, J=(s+1)^2 and end=2N+J, covering all admissible later
shifts in the checked dyadic transfer. Fix r and epsilon with r*epsilon<1,
and protect any r actual fresh slots N<n_i<=end having log G_(n_i)<epsilon*n_i.
There are enough such slots by rarity and the fixed-progression PNT.

The quiet band of primes q=1mod4 with4N+2J+3<q<8N has logarithmic mass
2N+o(N). Each has exactly one original pole by N and none through end:
the next possible allowed multiple is4q>8end+6. Every Q_n for N<=n<=end
contains q exactly once. Its actual principal part is
q*S_N=4*16^N mod q, for both q=1mod8 and q=5mod8, by the supplemental
law for2 and the single pole's coefficient. All subsequent principal parts
propagate homogeneously over this quiet window.

Remove band primes dividing any protected G_(n_i), costing at most
r*epsilon*(2N+J) logarithmic mass. Select any k=ceil((log N)^2) of the
remaining primes and let P be their product. Then log P=O(log^3 N).
One forcing edit at N, by a/P, gives

    S'_n=S_n+16^(n-N)*a/P, N<=n<=end.

History through N-1 and all later forcing remain actual. Choose the unique
integer lift of each a mod P with the actual entry floor. This gives only
abs(a/P)<1, not the actual O(N^-2) forcing scale. At each q dividing P,
exclude its one class killing the q-principal part. This preserves every
Q'_n=Q_n in the window and, outside P, every full prime-power principal
component. In particular full numerators agree modulo Q_n/P.

At every fresh slot N<n<=end, p>8N and P divides D_n, so

    D'_n=D_n, e'_n=e_n, eta'_n=eta_n,
    x'_n=x_n+(D_n/P)*16^(n-N)*a.

At each moving q, also exclude every class that would make any x'_n zero
mod q. There are u_q<=1+#fresh slots=O(N/log N) distinct forbidden classes
including the denominator constraint. Since v_q(D_n)=1, the coefficients
are units. Every remaining lift therefore satisfies simultaneously

    G'_n=G_n/gcd(G_n,P) at EVERY fresh slot in the window,
    G'_(n_i)=G_(n_i) at EVERY protected slot,
    0<=log G_n-log G'_n<=O(log^3 N) uniformly.

These slots are alternative first edits from the common perturbed history,
not a path of sequential nearest edits. Nearly all numerator information
and the entire centered-error profile agree, not only the denominator size.

Use the [reviewed Gaussian predictor](m4-fourier-windows.md#growing-gaussian-order-gives-a-one-sided-forward-predictor)
F_N=16^N*(S_N+R_N(N))-R_N(2N). The predictor for this comparison is
F'_N=F_N+16^N*a/P. Its signed error relative to S'_(2N), after any
shift0<=j<=J, is identical to the original error, with bound B_j=o(1)
uniformly. Future forcing is unchanged, so the same admissible dyadic
shadow error also applies at the true later recurrence indices. Explicitly,
for admissible j,

    S'_(2N+j)=16^j*S'_(2N)+z_j-zeta_j, z_j integral,
    0<zeta_j<dyadicShadowError(s+1).

The homogeneous edit cancels from this identity.

Any prescribed arc of width w=c0*16^-J for fixed c0>0 can contain
fract(F'_N). To see this, y=16^N*a mod P permutes residue classes and
preserves each forbidden-list size. Shrink to a non-wrapping subarc if
needed. Inclusion-exclusion/CRT count y in the resulting interval as

    w*P*product_(q|P)(1-u_q/q) + error,
    abs(error)<=2*product_(q|P)(1+u_q).

The main/error ratio without the2 is at least w*(c*log N)^k and tends
to infinity, since k=ceil((log N)^2) and J=O(log^2 N). Excluding a=0
still leaves many lifts. Place the base predictor in
(1/5,1/5+16^-J/100). All its shifted fractional parts through J then
lie in(1/5,21/100), since16/5=3+1/5. The signed Gaussian error and the
admissible shadow error tend to zero, giving comparison avoidance of
(1/3,2/3) at EVERY admissible recurrence index2N+j+1. No claim is made
for actual recurrence phases at arbitrary nonadmissible j. Alternatively
for each fixed target0<=a<b<=1, place one specified admissible shifted
predictor inside the middle third of(a,b). The two errors vanish uniformly
for j<=J, so the comparison hits(a,b) at2N+j+1 for all sufficiently large
N, uniformly over the chosen admissible j=j(N). The fixed middle margin
also covers a=0 and b=1.

These are different edited histories, not competing actual trajectories.
They do not preserve exactA at N, polynomial forcing height in the full-window
construction, or an infinite common avoiding history across anchors. For
just one j with fixed target width, the same sieve works with a single
moving prime: its main/error ratio is at least of order log N. That edit has
polynomial height but may still have order-one amplitude. Rational finite
edits preserve unrestricted radix-orbit density and are no counterexample
to V. The all-window statement only diagnoses the proposed finite consumer.

Under a hypothetical actual permanent hole with interior cut tau and gap
delta, the actual shifted predictor must stay at circle distance at least
delta-B_j-dyadicShadowError(s+1) from tau at admissible j. Rarity of G does
not contradict that exclusion or supply a sign towards tau. The actual branch
still corresponds to a=0. Next bounded test: impose an actual-scale
abs(a/P)<=C/N^2 and polynomial forcing height while treating the whole
sparse admissible set. The present one-dimensional sieve does not control
both that small interval in a and its multiplied real-phase condition.
Any resulting rigidity would still need a positive actual-placement argument.

Immutable Astra/Medium packet `/tmp/pi-m4-actual-loss-rigidity.10lavGFF/`:
report `d45a9ee5350f43a8dcd92302cb677602c78b96a44b91a061ee12ec7c1e7bf703`,
checker `e9bcb8abc1ac2cfdbc7b228ec69968d736c95b11a6495217e96749a7ea3878eb`,
receipt `91469e4a07a97b2dc744ce4b27b7317974a3c90c41ca740254fdca4d05d6ce60`.
Parent replay553 exact assertions byte-identical: three interval-lcm spans
and two single-edit fixtures at N32,J2, ten fresh slots each. The checker
uses true S_(2N) plus the signed Gaussian bound, not independent evaluation
of the quadrature. Its small parameters do not instantiate the asymptotic
admissible transfer, prime supply or rarity theorem. Independent review
completed without defects. I1 elementary rarity proof and I2 exact transfer/
fixed-target uniformity clarifications applied and rechecked; Q1 actual-scale
polynomial-height steering remains open. No Lean change; V/M4 remain open.


## Actual tail coefficients define a signed near-return hierarchy

This switches from a grid at one output to pairs of different outputs.
For fixed integer r>=2 let P_j(k)=sum_(i=2)^j a_i/k^i be the actual tail
polynomial, P_1=0, with a_2=1/64,a_3=-23/512,a_4=415/4096. The
positive Stieltjes representation gives R_r=T-P_r with derivative
O_r(k^(-r-2)). Explicitly a_r=(-1)^(r-2)*(r-1)*integral u^(r-2)dmu,
which is nonzero since the actual positive measure has mass at u>0.
Taylor's remainder for the derivative kernel, integrated
against the actual finite moments, justifies this fixed-order estimate.

For large integer N put D=floor(log_16 N^r), k=n-D,
l=ceil((log N)^2), H=floor(N/(log N)^2). Use N<=n<n+h<2N and l<=h<=H.
All logarithms in l,H are natural. Define the actual initialized rationals

    Y_r(n)=16^D*(S_(n-D)+P_(r-1)(n-D)),
    c_r(n,h)=16^D*a_r*(k^-r-(k+h)^-r),
    Z_r(n,h)=Y_r(n+h)-Y_r(n)-c_r(n,h).

Count a pair in C_r(N) when dist(Z_r(n,h),Z integers)<=2/N.
The center c_r has sign a_r and magnitude comparable to h/N, uniformly,
so it is larger than the tolerance and tends to zero. The exact relation is

    Z_r(n,h)=16^(n+h)*pi-16^n*pi
      -16^D*(R_r(k+h)-R_r(k)).

Its last term is O_r(h/N^2)=o_r(1/N). On the same windows, the true-phase
return count at width1/N is eventually at most C_r(N), which is at most
the true-phase return count at width3/N. This is not an independent
source of output samples. Subtracting two pointwise error
bounds would lose this derivative gain. Orders are fixed before N, and
thresholds may depend on r; the tests do not give independent output samples.

A permanent actual hole forces many successes. Choose a closed radix
cylinder strictly inside the hole, of word length w. The vanishing tail
transfers avoidance to all sufficiently late pure phases. Their length-L
cylinders, L=ceil(log_16 N), number at most C_w*N^d where

    d=log(16^w-1)/(w*log16)<1.

In each full H-block of outputs, pigeonhole/Cauchy--Schwarz gives at least
(H^2/(C_w*N^d)-H)/2 equal-cylinder pairs. Such phases differ by at most
1/N. In particular the lower count
floor(N/H)*(H^2/(C_w*N^d)-H)/2-N*l has the asserted order because d<1.
Summing full blocks and removing h<l leaves

    C_r(N)>=c_w*N^(2-d)/(log N)^2

for every fixed r eventually. The same close-output pairs work for any
specified finite list of r. To rule out a particular hole it would suffice
to beat this bound by little-o on arbitrarily late blocks at one fixed
order. A subsequential N^(1+o(1)) bound is stronger and sufficient for all
holes, but neither upper bound is proved or necessary for V.

Actual arithmetic gives exact nonintegrality, not this count. Expansion yields

    Z_r/16^D=(16^h-1)*S_k+sum_(i=1)^h16^(h-i)*A(k+i)
      +P_r(k+h)-P_r(k).

The local and polynomial terms have combined denominator at most
exp(O_r((h+1)*log N)). Multiplication by16^h-1 can lose at most its
absolute value from a reduced denominator. Applying these bounds in both
directions to [the actual reduced-denominator exponent](m4-prime-compression.md#the-evaluated-denominator-exponent)
gives log den(Z_r)=6k+o_r(N) uniformly over the stated lags. Thus exact
integer coincidences eventually do not occur, with no hole assumed.
For nonintegral Z_r the denominator guarantees distance at least
1/den(Z_r)=exp(-6k+o_r(N)), far smaller than1/N. It does not show that
any pair attains that distance, or bound the number of small canonical
numerators.

The A-tuned hierarchy distinguishes every different fixed rational forcing
B=O(n^-2) with rational weighted period, at some fixed order: choose the
first Laurent mismatch B-A=b*n^-r+O(n^-r-1). The tail mismatch starts
(b/15)*k^-r and has the corresponding derivative. Its test defect has
constant sign b and magnitude comparable to h/N, which exceeds2/N and
vanishes. Rational orbit differences are either integral or a fixed positive
distance from integers, so eventually C_r^B(N)=0 for every allowed pair.
This excludes neither other irrational periods nor varying B_N. Applying
B's own tail polynomial instead would restore its own phases.

A finite-order repair is explicit. The old positive CM avoiding F has tail
jets(1/64,-7/128,157/1024), thirteen poles, rational period32/21 and
denominator exponent8. Put

    U(n)=5/((8n+1)*(8n+2)*(8n+4)),
    G(n)=F(n)+16U(n)-U(n+1).

The same thirteen simple poles remain. G is positive completely monotone,
and S_n^G=S_n^F+16^(n+1)*U(0)-U(n+1), with16U(0)=10.
Thus the true rational orbit phases agree exactly; both forced recurrences
have a permanent hole and denominator exponent8. G's tail jets are
(1/64,-23/512,473/4096): it repairs cubic order but its quartic differs
from A by29/2048. Consequently C_3^G(N) is asymptotic to NH/3 while
C_4^G(N)=0 eventually. Neither model preserves A's four poles, exponent6
or irrational period. This tests the fixed-order criterion, not an actual
initialized pair upper bound. The full hierarchy's specificity supplies no
such estimate: it is still a question about canonical numerators near zero.

Immutable Astra/Medium packet `/tmp/pi-m4-cubic-collisions.0uNjGdRb/`:
report `46c7d6d261d34d3ae74f4f645b40fbb6e289b989042e3bbe0c64321d00509c44`,
checker `fe29bc8d639108c1d5e9fb9c6debcbc9f7d17de989759c7530c2f2d446a858eb`,
receipt `d113738f90b11377c494297dc02259515d75d09e6560c54d77dd7b7ef5822f36`.
Parent replay matched byte-for-byte: three jets, five rational-gauge inputs
and120 rigorous lagged-tail enclosures, with no actual initialized phase
or pi word census. These tests do not prove the asymptotic claims.
Independent review completed without defects. I1 event/nonzero moments and
I2 denominator guarantee clarified/rechecked, with the true-count sandwich.
Q1 actual upper count remains open. No Lean statement is claimed for this screen;
separate shifted-moment formalization is in progress. V/M4 remain open.


## Pure-prime means do not select the initialized diagonal

This tests the actual cubic near-return upper bound, with the same N,D,K=N-D,
l,H and Z as above. For p=1mod8 in(5N,6N), exactly one pole has entered
by K and none reinjects by2N. Thus p*16^-K*S_K=4mod p. Write U=16^-K*S_K.
Each test is Z=gU+B, g=16^n*(16^h-1), with B p-integral.

A triple of these primes can have lcm of radix orders exceeding N. PNT
supplies order N/log N primes. Those of order<=t=sqrt(N)/log N divide
product_(j<=t)(16^j-1), so number O(t^2/log N). For a chosen p, integers
q in this band with gcd(p-1,q-1)>N^0.1 number at most
sum_(d|p-1,d>N^0.1)(O(N/d)+1)=N^(0.9+o(1)), by the divisor bound.
Choose three remaining large-order primes with small pairwise gcds. Their
order lcm is at least the product of orders divided by those three gcds,
hence exceeds N. Each allowed lag h has a live prime not dividing g.

For that triple set V_P=U-4*sum_(p in P)1/p. Varying its three nonzero
prime coordinates uniformly, with V_P and B fixed, makes a live coordinate
run over a translated p-grid. At most floor(4p/N)+1 entries can lie in the
2/N integer band. Consequently the mean cubic count is O(H), and tuples
above the hole-forced threshold occupy only O_w(N^(d-1)) of this fiber.
This does not bound the distinguished actual tuple(4,4,4). Its restored
Fourier factor at frequency f is EXACTLY

    e(f*(g*V_P+B))*product_(p in P)e(4*f*g/p)=e(f*Z),

independent of the triple. Averaging the actual tuple over triples does
not give cancellation. No actual cofactor upper estimate was obtained.

There is a stronger full-window obstruction. For every sufficiently large
N put Q=product_(N<p<3.9N)p, so log Q=(2.9+o(1))*N>log(16)*N.
The actual evaluated compression gives v_p(den(S_k))=1 for every p in
this product and K<=k<=2N: p^2>16N+6,3.9N<4K eventually, and the
[fixed-scale survival](m4-prime-compression.md#fixed-scale-survival-with-the-endpoint-cancellation-retained) applies uniformly. The anchor components outside Q
have logarithmic mass3.1N+o(N). For

    S'_k=S_k+16^(k-K)*J/Q,

choose a new initial value S'_-1=16^(-K-1)*J/Q. EVERY forcing coefficient
remains exactly A. For k>=K all principal parts outside Q agree, including
all the pure-prime4 coordinates above. For p in Q, normalized p-primary
residues change only at raw p-poles. Each of the four raw offsets has at
most two such indices in(K,2N], so at most nine J-classes per p cause a
cancellation ANYWHERE in the window. Explicitly b_(p,k)=p*16^(K-k)*S_k
mod p, and its forbidden class is J=-(Q/p)*b_(p,k) mod p. Avoid all
these classes to preserve every
actual reduced denominator q_k throughout[K,2N]. For each fixed resulting
seed the denominator exponent remains6 at infinity, since the future
perturbation denominator divides the fixed Q. The weighted period is
pi'=pi+16^-K*J/Q, still irrational. Zero initialization is changed.

A positive shift0<J/Q<1/(100N^2) can make the entire block bad. Let E=2N,
x=S_E/16^N and m=ceil(x+16^D/(400N^2)). Choose integer J in

    abs(J-Q*(16^N*m-S_E)/16^(E-K)) < Q/(40N*16^(E-K)).

The interval has exponential length exp((2.9-log16+o(1))*N). Its excluded
integers are at most9*sum_(p|Q)(W/p+1)=O(W/log N+N/log N), so legal
nonzero J exist. The center of J/Q lies in[1/(400N^2),1/(400N^2)+16^-D), with radius
16^(-(N+D))/(40N), proving the stated positive small shift. Terminal
S'_E is within1/(40N) of16^N*m; adding the actual tail and dividing by
powers of16 shows every pure phase in[N,2N] is within1/(10N) of an
integer, using T(E)<1/(15E^2). The cubic derivative bound
abs(R_3'(k))<=(415/1024)/k^5 bounds the total pair error by
1/(5N)+(415/1024)*16^D*H/K^5<2/N eventually. Hence
EVERY admissible cubic pair succeeds, with total count asymptotic to NH.

The seed varies with N; this supplies no fixed seed with infinitely many
such blocks or permanent hole. It refutes only an entry-uniform finite-scale
inference from the retained data. It does not refute a fixed-entry asymptotic
bound whose threshold depends on that entry, and does not decide the actual
zero entry. Exact four poles, irrationality and all window denominators do
not select the required complementary numerator at a single finite scale.

The contemplated global pair bound also has a quantitative strength cost.
For the one-forbidden-hex-digit deficit d=log_16(15), if the actual C_3 is
o(N^(2-d)/log^2 N) along a subsequence, equal-cylinder collision energy
on the full H-block starts obeys (equal ordinary-word cylinders give
true-phase returns at width1/N, hence successes by the prior sandwich)

    sum_word u(word)^2 <= (2*C_3+2*N*l+M_0)/(M_0*H),
    M_0=H*floor(N/H).

Shannon entropy of the length L=ceil(log_16 N) words is therefore at
least(d-o(1))*log N. Subadditivity and concavity over the4L binary
positions, coding each hexadecimal digit by its four binary bits, imply
binary entropy h(t)>=d*log2-o(1) for the same-window
mean one-density t. Boundary errors are O((L+H)/N)=o(1). Thus every
accumulation density on those windows lies in[b,1-b], where
h(b)=log(15)/4, b approximately0.410424. This is a NECESSARY consequence
of the proposed upper bound, not a proven balance statement for pi and
not a digit census. Already a big-O bound at the same exponent gives this
limiting entropy restriction; little-o is needed for the contemplated
comparison against the hole lower bound. The route asks for more than a hit.

Next possible question: a signed crossing of one fixed boundary across
separated scales, with the same initialized entry. Restricted perturbation
bands Q_N and Q_(4N) are coprime and odd; radix-compatible fractions
J/Q_N and J'/Q_(4N) must be integral. The tiny nonzero models therefore
cannot be pasted in that restricted family. This observation alone excludes
no actual zero-entry survivor and supplies no crossing or visit. A new
consumer would need a genuinely actual signed boundary estimate.

Immutable Astra/Medium packet `/tmp/pi-m4-diagonal-cofactor.2UUTuQzs/`:
report `55ab5cb31e73d524e4eba63570bf7aa388793b078b863a2f2a66ed2aa7b3a19b`,
checker `b8ebcf42fd255c6839a80d3fd88a56bb0b512c1d6163d1a6356b8564aa7c90af`,
receipt `acb6697a88fc199b805e1e5760d8bf1acc66659e93af3c349648c5f4fd4777a8`.
Parent replay byte-identical at the fixed N8192:2399 moving-prime sections,
190 pure primes, raw denominator/localization and terminal/cubic checks,
without actual word or pair-success census. The asymptotic and entropy
arguments remain paper-level. Independent review complete: no defects;
I1/I2 derivation and entropy clarifications applied/rechecked. Q1 actual
initialized-numerator control remains open and blocks V/M4.


## Signed quarter-anchor prediction on the actual old numerator lattice

Paper research, public baseline aa51f6fa55aa28bd7be19cc871f430d8f3be6599.
No new Lean declaration. No target hit or sign orientation is asserted
at arbitrarily large scales. The bounded question was whether the actual old
numerator could settle the canonical ordering, first at labels 7 and 15.

### Actual parameters

Use the four BBP weights (1,4),(4,-2),(5,-1),(6,-1), their exact rational A,
S_(-1)=0, S_k=16 S_(k-1)+A(k), and T_k=16^k pi-S_k. Write s even tending to
infinity, M=2^s=4m, d=s+3, 1<=h<=floor(s/(16 log_2(s+2))),
0<=v<=floor(s/16), j=hd+v, t>=1, Q=16^t<=s/(8 log_2(s+2)), q=Q/8.
For h+t+1<=ell<=h+t+q put D=(ell-h)d-v-t, E=ell*d-t=j+D,
n=M-D, Y=16^E S_n, W=16^(M+j) pi. The checked grid gives D>=1, 2D<=M
and Y=W-F/Q-epsilon mod 1, with F=7+8k, 0<=k<q, and
|epsilon|<=2^(-s/4)/Q. For each fixed (s,h,v,t), the q slots biject
these q labels: the checked residue surjection is between equal-size sets.
Every j,D,E is O(s^2), uniformly. Write q_m=den(S_m), positive odd, and
p_j=16^(3m+j)num(S_m), using the actual zero-initialized fraction in lowest
terms. The reviewed four-pole denominator exponent is log q_m=(6+o(1))m, by
[equation (4) of the actual denominator analysis](m4-prime-compression.md#the-evaluated-denominator-exponent).
This is a reviewed paper/PNT asymptotic, not a kernel-checked estimate.

### Exact dyadic filter and signed error

Put x=(r+1+c/8)/m for r>=0 and pole c. In the exact tail the summand is
gamma_c*16^(-r-1)/(8m(1+x)). Define

    F_m(x)=x^(6m)*((15-x)/16)^(110m),   G_m(x)=(1-F_m(x))/(1+x).

F_m(-1)=1, so G_m is a polynomial. Replace 1/(1+x) by G_m(x) in the
actual tail to get C_m. For U_k=sum_(r,c) gamma_c 16^(-r-1)(8(r+1)+c)^k,
the checked integral raw moments, this is the explicit finite dyadic

    C_m=(1/(8m))*sum_(0<=k<116m) [x^k]G_m * U_k/(8m)^k.

This polynomial filter is different from a single natural truncation. For a
direct simpler attempt, recentering alone with F=((15-x)/16)^(144m)
has a positive low-r residual of order (15/16)^(144m)/m, insufficient
after amplification to reach 1/q_m. Its r=0 positive contribution has
this order, the other terms below x=15 are positive, and the x>=15
negative region has rate at most -15 ln16 +144(log(144/(16 ln16))-1)
< -15 per m by the elementary gamma integral bound below. Thus the
extra factor x^(6m) addresses the actual low-r failure.

Let lambda=ln16 and g(x)=-lambda*x+6 ln x+110 ln(|15-x|/16);
values at x=0,15 are understood by limits. The exponential envelope for an
individual term is exp(m g(x)) up to a bounded pole-dependent factor. Uniformly
on x>=0 the envelope with lambda'=8/3 in place of lambda is <=exp(-127m/8):
on (0,15), use ln(15/16)<=-1/16 and ln(1-x/15)<=-x/15, then maximize
6 ln x-10x at x=3/5, where ln(3/5)<-1/2. On x>15 use ln x<=ln60+x/60-1.
The remaining maximum is

    6(ln60-1)-15a+110(ln(110/(16a))-1),  a=77/30,

less than -19.5. The discarded lambda-lambda'>0 leaves a summable geometric
factor in r. Hence |T_m-C_m|=O(exp(-127m/8)/m).

The actual sign follows from the full four coefficients. For x<=3/4 the
log derivative of F_m(x)/(1+x) is m(6/x-110/(15-x))-1/(1+x)>0 eventually.
The three negative weights occur farther right than the positive weight and
their absolute weights sum to 4. Each r having all four x<=3/4 thus contributes
negatively to T_m-C_m. At r=floor(3m/5), the derivative of log(F_m/(1+x)) is
>=m throughout these four arguments eventually, so the c=4 and c=1 comparison
alone gives a negative contribution with magnitude >=constant*exp(m*g(3/5))/m.
A row straddling x=3/4 has x>=3/4-O(1/m). In [3/4-o(1),15] the exponent g
is decreasing (strict concavity and negative derivative at 3/4), giving a
total O(poly(m)*exp((g(3/4)+o(1))*m)); x>15 has the -19.5 envelope above.
Since -16.32<g(3/5)<-16.31 and g(3/4)<-16.54, the negatives dominate.
In particular, uniformly in original j and eventually,

    exp(-8.02m) < 16^(3m+j)*(C_m-T_m) < exp(-7.5m).

The lower comparison uses g(3/5)+3 ln16>-8.02, the upper uses
-127/8+3 ln16<-7.5. Rational log enclosures check all constants.

For the high cutoff n=M-D use the ordinary checked finite raw expansion
centered at 8M, through K=M terms, calling its dyadic sum B_D. The absolute
remainder after amplification is bounded by

    const*16^(E+D+2)*M! / ((M-D)*M^M*lambda^(M+1)).

Indeed |8D-8(r+1)-c|/(8M)<=(D+r+2)/M, and the actual denominator is
>=8(M-D). Bound each weighted (D+r+2)^M by integrating t^M exp(-lambda*t)
over [D+r+2,D+r+3] after multiplying by 16^(D+2). Stirling (or elementary
factorial upper bound) gives exp((-4(1+ln lambda)+o(1))m)<exp(-8.06m).
All shifts in this error stay uniform. Put H_ell=16^(3m+j)C_m-16^E B_D. The
actual common output and actual initialized prefix now satisfy

    W=p_j/q_m+16^(3m+j)*C_m-eta,     exp(-8.02m)<eta<exp(-7.5m),
    Y=p_j/q_m+H_ell-Delta_ell,        exp(-8.05m)<Delta_ell<exp(-7.4m).

The second line subtracts the actual high-cutoff tail, not just its residue.
In particular q_m*Delta_ell tends uniformly to zero exponentially.

### Actual denominator, canonical signs and exceptional columns

The leading integer coefficient of 16^(110m)G_m is -1, while all its
coefficients are integral. Every positive-order U_k is odd (use the checked
finite Taylor weights for modulus 2 and cutoff 2, weights 1,-1, at D=0).
Thus C_m has *exact* denominator 16^(110m)*(8m)^(116m). After amplification
its dyadic denominator exponent is b=440m+116m*(s+1)-4(3m+j). The denominator
of 16^E B_D divides (8M)^M and is strictly smaller in dyadic exponent.
Thus H_ell has exact denominator 2^b, and p_j/q_m+H_ell has exact denominator
2^b q_m. There is no cancellation between the actual old numerator and the
dyadic correction at the reduced-denominator level. The high bits may cancel.
This exact exponent does not forbid shorter rounded approximations.

Set kappa_ell=floor(q_m H_ell), theta_ell=fract(q_m H_ell) and
R_ell=(p_j+kappa_ell) mod q_m in {0,...,q_m-1}. With e_ell=q_m Delta_ell=o(1),

    q_m Y = p_j+kappa_ell + theta_ell-e_ell,  -e_ell<=theta_ell-e_ell<1.

If R_ell is nonzero there is no wrap and |q_m fract(Y)-R_ell|<=1.
If R_ell=0, dist(Y,Z)<=1/q_m; wrap occurs precisely when theta_ell<e_ell.
The possible actual wrap thus requires *both* the old numerator congruence
and the small dyadic fractional residue, not an arbitrary entry. The fractions
at different labels have circular separation >=1/q-2*2^(-s/4)/Q, much larger
than 2/q_m. Therefore whenever both R values are nonzero the sign of their
ordinary integer comparison is EXACTLY the sign of the actual canonical
fraction comparison (equivalently the reduced cross-numerator comparison).
Indeed |R_i-R_j|>=q_m*(1/q-2*2^(-s/4)/Q)-2>2 eventually, while the
residual difference in q_m-scaled canonical values has absolute value at
most2. It cannot reverse this integer order. In particular this holds for
the label 7 to label 15 comparison at t=1.

There are few exceptional *columns of original shifts*. Fix (s,t), then
fix a=ell-h.
The physical cutoff n=M-a*d+v+t depends on v and a, but not h. Suppose
two different v values yielded R=0 for this same a at any respective h.
At J=max(j1,j2) multiply their two lifts by 16^(J-j_i). The difference has
distance to an integer <=2*16^O(s^2)/q_m=exp((-6+o(1))m).
With n_hi>n_lo the physical cutoff gap k is v_hi-v_lo<=s/16 and the
difference, up to sign, is exactly 16^(M+J-n_hi)*B with

    B=sum_(i=1)^k 16^(k-i) A(n_lo+i).

Here 0<B<1 eventually. Indeed A(l)>0 and A(l)<=15/(8l+1)^2 by the three
positive reciprocal differences; 16^k<=M^(1/4) and n_lo>=M/2. Each actual
A has odd reduced denominator since its two even poles combine to
-(3l+2)/((2l+1)(4l+3)). Thus den(B) is odd, >1 and <=(8M+6)^(4k).
The radix multiplier preserves this denominator. Its distance to an integer
is at least exp(-O(s^2)), a contradiction. Hence for each a AT MOST ONE v
has R=0 anywhere across h. At t=1 at most two v columns are exceptional. At
growing Q at most q=Q/8<=s/(64 log_2(s+2)) such columns occur; all labels
and all h are simultaneously unexceptional on the rest. This uses the exact
four-pole source. It bounds failures of the comparison certificate, not the
number or location of positive comparisons. It does not use randomness or
infer frequency of either orientation. The short-gap argument cancels a
common starting state, so its exclusion alone does not distinguish zero
initialization. The p_j/q_m used in all classifications is specifically the
actual initialized fraction. An exact intervening rational BBP sum could
also classify each instance at finite cost; the extra result here is the
explicit pure-dyadic signed approximation below the actual old lattice
spacing, with this uniform count of exceptional shift columns.

An exceptional R also gives a conditional actual visit for every permitted t. The signed
shifted-tail lower estimate justified below,
with (8M)^(4ell)=16^(E+t), gives epsilon>=1/(8MQ); the upper is
2^(-s/4)/Q. Hence W mod 1 is strictly above F/Q by at least
1/(8MQ)-1/q_m and at most 2^(-s/4)/Q+1/q_m. The actual fractional part of S_(M+j)
subtracts at most 1/(64(M+j)^2) and remains above F/Q (Q=O(s)).
After t more radix steps, the pure output lies between 1/(8M)-Q/q_m
and 2^(-s/4)+Q/q_m above an integer. The actual recurrence index
M+j+t+1 is strictly inside (0,2^(-s/4)+Q/q_m) for large s after the
positive tail subtraction. To retain the selected-shift restriction at this
later index require v+t<=floor(s/16). In particular t=1 gives M+j+2.
Existence of even one exceptional column at unbounded scales is unproved.
For a fixed target 0<=a<b<=1, define R_W=(p_j+floor(q_m*16^(3m+j)C_m))
mod q_m. If R_W/q_m lies in
(a+1/q_m+1/(64(M+j)^2), b-1/q_m), then the actual recurrence at M+j+1
lies in (a,b). This keeps the interior margin and every original shift
constraint; that premise is also unproved.

### First missing implication and next test

Outside the exceptional columns the old numerator p_j plus the dyadic high
bits kappa_ell really decides the sign. We have no inequality forcing those
particular integers to any side across unbounded s for a specified target.
The denominator factorization excludes exact low-bit cancellation only.
The kappa values change with j. Treating the comparison as an orbit of one
fixed q_m-rational would discard the high-bit carries in those changes.
The uncorrected joint-grid permutation and the new exceptional-column count
do not address the distribution of the nonexceptional comparisons.

One next pi-specific test is to work with those high-bit carries under a
single physical step, not merely count exceptional columns. At fixed a,h
put kappa_v=floor(q_m H_(h+a)(v)), theta_v=fract(q_m H_(h+a)(v)), E fixed.
Subtract Y(v+1)=16Y(v)+16^E A(n+1) in the two signed estimates to obtain

    kappa_(v+1)-16*kappa_v
      =q_m*16^E A(n+1) +16 theta_v-theta_(v+1)
         +q_m(Delta_(v+1)-16 Delta_v).

The left is integral, the endpoint term lies between -1 and 16 and the last
term tends to zero exponentially. If two consecutive theta values are within
exp(-c*m) of zero with fixed c>0, the polynomial coefficient denominator
forces den(A(n+1)) | q_m. Test the actual gcd/prime-pole recurrences of the
quarter-prefix q_m against these specific nearby denominators, together with
the fixed p_j congruence, to bound actual sequences of value/sign transitions.
The implication only detects very small theta. An estimate for the ordinary
(non-small) theta transitions under one specified missing word remains a
genuinely different requirement. No implication to V follows at present.

The actual short-gap argument has kernel prerequisites in RationalPrefix.lean
(positive rational coefficient, denominator dividing its odd four-factor
common denominator, and the exact initialized rational partial sum). No
whole filtered estimate or comparison-sparsity theorem is claimed formalized.

The exact checker uses m=1,2,4,8 as miniature filters, not admissible
joint-grid size evidence. It checks rational polynomial/denominator identities,
finite enclosures against exact BBP initial and tail sums, and rational log
bounds. The signed old residual reverses at m=1, explicitly excluding a
uniform all-m interpretation. No actual pi digits, canonical sign census or
frequency evidence were collected. Eighteen additional actual short-gap
checks at admissible s=2048,4096,65536 cover t=1,2. They instantiate the
exact intervening rational suffix, verifying nonintegrality and denominator
survival under alignment without computing giant initialized prefixes.
No compiler invocation and no new axiom.

Reproduction command from the packet directory: python3 -u check.py.
Final process exit code 0, stdout in receipt.txt. The initial attempt to
assert the eventual side already at m=1 exited 1. The final checker records
the actual finite signs and the proof above retains its eventual quantifier.


### Signed grid lower bound used by the conditional consumer

For a=ell-h>=t+1>=2, the checked geometry removes natural subtraction.
Write K=4ell. The original log bound gives16h<=s, and16v<=s, hence

    D-K=a(s-2)+(a-t)-v-4h
       >=2s-3-v-4h >=27s/16-3 >=5,  s>=32.

Apply the kernel-checked shiftedTailRemainder_lower with2D<=M. Since
(8M)^K=16^(E+t), its amplified lower bound is

    16^E*R_K(M,D)>=16^E/(8M)^(K+1)=1/(8MQ).

This is the paper derivation used above; the temporary positive-grid Lean
prototype checked its premises and strict positivity, not the whole filtered
classifier. No new visitation premise is hidden in this sign estimate.

Immutable Astra/Medium packet `/tmp/pi-m4-actual-carry.tQowADqd/`:
report d704e980156194761001c4a041f0c3a8230f923871a5a61aab8817af46775b97,
checker58e3155fe96e3b4ffcc138bddf2de177430ff0c9ad81ea7ad83b95f88683e81c,
receipt46d2cb0c38df51cbcd3492f5b6e1f90b1ac196b0a7bba2b693b690716c259f6e.
Parent replay exited0 with empty stderr and byte-identical receipt:928 actual
raw moments, four miniature filtered examples and18 short exact BBP gaps at
admissible anchors, without a phase or digit census. The miniature m=1 side
is opposite to the eventual side, as retained in the proof and receipt.
Same-session argument-critic pass identified actual high-bit sign placement
as the first missing implication; it is not independent review. Independent
review found no defects; I1 explicit label representatives/quantifiers and
I2 actual denominator source/status were clarified. Q1 actual target-band
placement and cofinal exceptional triggers remain open. V/M4 remain incomplete.


## Ordinary physical kicks and four actual dyadic-anchor pole lifts

Paper mathematics at aa51f6fa55aa28bd7be19cc871f430d8f3be6599, using the reviewed signed quarter-anchor estimates. No Lean declaration, empirical word census, new source theorem or proof of V. The geometric high-cutoff polynomial is the M-term expansion about 8M used in those estimates. Nothing here changes the initialized S_{−1}=0 or A(i)=Σ_c γ_c/(8i+c), (c,γ)=(1,4),(4,−2),(5,−1),(6,−1).

Take sufficiently large even s, M=2^s=4m, d=s+3, 1≤h≤H=floor(s/(16log₂(s+2))), 0≤v≤V₀=floor(s/16), j=hd+v, t≥1, Q=16^t≤s/(8log₂(s+2)), h+t+1≤ell≤h+t+Q/8, D=(ell−h)d−v−t, E=ell d−t, n=M−D. Hold h,ell,t fixed during k physical shifts, with 1≤k≤V₀−v. Thus all intermediate shifts stay admissible, D decreases by one per step, E is fixed, D≫1, D,E=O(s²). Write q=den(S_m), p_j=16^(3m+j)num(S_m), log q=(6+o(1))m. Set W=16^(M+j)π, Y=16^E S_n. The reviewed estimates give W=p_j/q+16^(3m+j)C_m−η and Y=p_j/q+H_v−Δ_v, H_v=16^(3m+j)C_m−16^E B_D, κ_v=floor(qH_v), θ_v=fract(qH_v), with 0<qη,qΔ_v<1 eventually. Both are literal lifts. The modular grid readout remains Y=W−F/Q−ε mod1, F=7+8l, 0≤l<Q/8, 0<ε≤2^(−s/4)/Q. Y itself is not the common output.

### The ordinary kick has an exact integer part

Set T_i=16^iπ−S_i. The convergent tail giving B_D has summands 16^(−r−1)γ_c/(8M) times Σ_{l=0}^{M−1}((8D−8(r+1)−c)/(8M))^l. Reindexing r after multiplication by 16 cancels every row except r=0 against B_{D−1}. Thus for z_c=(8D−8−c)/(8M),

    16B_D−B_{D−1}=Σ_c γ_c/(8M) Σ_{l<M}z_c^l,
    A(n+1)−(16B_D−B_{D−1})=Σ_c γ_c z_c^M/((8M)(1−z_c))>0.

All z_c are in (0,1). The increasing function z^M/(1−z) is largest at c=1 and the absolute other weights total 4. The signed defect is ≤const·(Cs²/M)^M/M uniformly. The first identity involves the M-term high-cutoff expansion, not the degree-116m old filter.

For G=Σ_{i=1}^k16^(k−i)A(n+i), b=16^E(16^k B_D−B_{D−k}), a weighted positive sum of these defects gives

    0<δ=q(16^E G−b)<1/den(G),
    q(Δ_{v+k}−16^kΔ_v)=−δ,
    floor(q b)=ceil(q16^E G)−1.                       (1)

Indeed log δ≤−4ms ln2+O(m log s), including q=exp((6+o(1))m), 16^(E+k)=exp(O(s²)) and k≤s/16. The positive integer den(G)≤(8M+6)^(4k)=exp(O(s²)), by a common-product denominator. The least distance of nonintegral q16^EG to its preceding integer is at least 1/den(G). If it is integral the strict signed defect places qb just below it. The common old-filter η cancels exactly since η_{v+k}=16^kη_v.

Consequently

    κ_{v+k}−16^kκ_v = ceil(q16^E G)−1+c_*,
    c_* = floor(16^k θ_v + fract(qb)) ∈ {0,…,16^k}.   (2)

This computes the coarse integer kick also for ordinary θ_v, not just rare small θ_v. Neither side of (2) is generally a radix-16 word of π.

### One absent word does not constrain the endpoint carry through the guarded cut test

For a fixed forbidden word with value w and length L≥1 put τ_−=(w+1/4)/16^L and τ_+=(w+3/4)/16^L and g=1/(4·16^L). If this word is absent at every sufficiently late pure orbit index, then W' =16^k W lies outside its interval. Thus W'−τ_± both have distance ≥g to Z and have equal floors. If reasoning from an actual missing recurrence interval, first take the closed word cylinder strictly inside the hole, beyond the threshold where the positive T_i→0 is less than its interior margin. This supplies eventual pure-word absence. In the reverse visit direction retain a fixed positive margin from the original target endpoints before subtracting T_{M+j+k}; the recurrence index is M+j+k+1. None of these absences is asserted.

At the fixed actual start put P=p_j+κ_v. Define the finite interval of readouts using (1),

    U(c)=(16^k P+ceil(q16^E G)−1+c)/q+16^E B_{D−k},   0≤c≤16^k integral.

The exact common-output identity is W'=U(c_*)+(θ_{v+k}−qη_{v+k})/q. Therefore |U(c)−W'|≤(16^k+1)/q<g eventually for EVERY c in that interval. Under the absent word BOTH guarded floors floor(U(c)−τ_±) thus equal the same actual cut floor for EVERY c simultaneously. The test detects no exclusion among the ordinary endpoint integers even when P, the actual rational suffix G and all physical restrictions are fixed. This is a statement about what this readout can distinguish. It does not realize varying BBP histories, vary P, assert that all c are attainable, or rule out additional arithmetic consequences of avoidance. The first unsupported implication is that this guarded hole observation rules out the actual c_* from (2) or forces a canonical placement of the particular initialized R=(p_j+κ_v) mod q. θ alone cannot account for unknown macroscopic placement. This is an exact-identity obstruction with an explicit uniform error bound, not a proof that all possible local methods fail.

### Four actual pole lifts freeze with one signed displacement on a cofinal subsequence

Take s=2^r with r=2^u, u≥1 tending to infinity. Write x=4(3m+j)=3·2^s+4j, N=2^s. Here 2r|s, hence 2^s equals 1 modulo s+1 and s−1: use 2^r=s≡−1 modulo s+1 and ≡1 modulo s−1. Even parity implies 2^s≡s+2 mod 2(s+1) and ≡s mod 2(s−1). Also 2^s≡0 mod s. In the exact initialized split S_m=16² S_{m−2}+16A(m−1)+A(m), four pole contributions after multiplying by 2^x have the following explicit signed representatives modulo one:

    (index, c)     original after amplification         signed representative
    (m,1)          4·2^x/(2N+1)                        −2^(5+8h+4v)/(2N+1)
    (m,4)         −2^(x−1)/(N/2+1)                     +2^(2+16h+4v)/(N/2+1)
    (m−1,4)       −2^(x+3)/(N/2−1)                     −2^(6+16h+4v)/(N/2−1)
    (m−1,6)       −2^(x+3)/(N−1)                       −2^(3+12h+4v)/(N−1).

For the first two reduce x modulo 2(s+1) and x−1 modulo 2(s−1), obtaining respectively (s+1)+(3+8h+4v) and (s−1)+(2+16h+4v). For the last two reduce x+3 modulo s−1 and s, obtaining respectively 6+16h+4v and 3+12h+4v. Every displayed small exponent is <s−1 eventually because 16h+4v≤s/log₂(s+2)+s/4. For all earlier rows m−i, i≥0, the offsets |8i−c| are a power of two only at these four positions: check i=0 then note 8i−c>0 for i≥1 and reduce mod8. This exhausts only this specific class of denominators 8m±2^b; it makes no classification of all possible simplifications.

Let J₄ be the sum of the four signed representatives, A₀=2^(16h+4v−s). Then

    −300 A₀ < J₄ < −120 A₀ < 0,

so the signed displacement tends uniformly to zero. Indeed the positive second summand is <8A₀ while the negative third has size >128A₀, and the other two are negative. For the lower bound the first, third, fourth negative summands have sizes <16A₀, ≤256A₀, ≤16A₀ respectively for large s. The first two alone have a positive sum since their positive/negative size ratio exceeds 2^(8h−3) (h≥1). There is no assumption on primes or on the period of a full predictor. The displacement is a statement on the raw rational summands; there is no assertion of a factorization or denominator loss in S_m.

Explicitly, with

    U = 16² S_{m−2} + 16(4/(8m−7)−1/(8m−3))
                      −1/(8m+5)−1/(8m+6),

one has W = 2^x(U+C_m)+J₄−η mod1. Subtract F/Q+ε for Y. Thus even the common W output retains the actual S_{m−2}, all four nonbinary-offset pole terms and the amplified old filter. Conditioning on a missing word merely makes this tiny omitted displacement harmless at guarded interior cuts. The earlier CRT principal-part description cannot delete those remaining terms or identify their real representative. The project denominator estimate concerns the full actual S_m; no estimate for den(U) has been imported. No canonical sign or target hit follows at arbitrarily large scales.

### A next arithmetic test smaller than visitation

For the unremoved c=6 pole at m let d₆=2^s+3, ρ_s=3^(3·2^(s−r)) mod d₆, K=2^12·3^4. Its exact residue is

    −2^(12h+4v−1)·3^(4h)ρ_s/d₆ mod1.

Indeed x−1=s(3·2^(s−r)+4h)+(12h+4v−1), the first multiplier of s is even, and 2^s≡−3 mod d₆. Let u_s be the centered integer representative of −2^11·3^4ρ_s mod d₆. Over the entire admissible h,v rectangle the scalar phase is K^(h−1)16^v u_s/d₆ mod1. On any cofinal subsequence, uniform collapse of this single pole to zero in circular distance is equivalent to

    K^(H−1)16^V₀ |u_s|/d₆ → 0.                        (3)

Sufficiency is immediate. For necessity choose centered fractional representatives; once their sup norm is <1/(K+1) and <1/17, discrepancies between K (respectively 16) times one representative and the neighboring one are integers of absolute value <1, hence zero. The largest absolute displacement then occurs at the upper-right corner. Test this specific centered modular power, or find a joint coupling with the other three poles and S_{m−2}. Neither direction of its numerical behavior is known here. Even success of (3) freezes only one more summand. No cofinal placement inference.

### Reproduction and limits

Run python3 -u check.py with working directory
`/tmp/pi-m4-ordinary-kick.SfQFuRXZ/`. The finite check uses the actual initialized denominator for M=16 and 64, independent infinite-moment recurrence evaluated exactly to finite order, literal four-pole coefficients and multiple short gaps. Of the miniature checks 27 satisfy the stated separation hypothesis and obey (1). At s=16,256 it checks the binary lifts and c6 fold against literal modular exponentiation (8 miniature shifts, not admissible grid evidence). At admissible s=65536 it checks all four endpoints of the rectangular h,v bounds at t=1,2, reducing exponents using 2^b=±1 modulo the original denominators. These are exponent/lift checks, not computations of the giant old prefix or a full modular orbit. No empirical claim about (3). The original child report records no compiler invocation, production changes
or independent review; the subsequent independent review is recorded below.

Immutable Astra/Medium packet `/tmp/pi-m4-ordinary-kick.SfQFuRXZ/`:
report d2ee0e0fe8fe7a85f92f686c0afb3fbbe9b0a49c8e73eb0c803c56d262fcc2d7,
checker4f2e6e125fa4b5a02aa6ad7cdc5e78a2377f414372c9c22dd787f6592691d1e8,
receipt5366756885b633dea99a571dedca0f29aef8ddc70436876364513381c36d6f7b.
Parent read the full report/checker, reconstructed the identities and replayed
unchanged: exit0, empty stderr and byte-identical receipt. The27 small floor
fixtures meet their explicit separation hypothesis. The admissible65536
fixtures exercise algebraic exponent reductions, not giant initialized sums.
No finite evidence for the least-residue limit, the asymptotics or V is claimed.
Independent review found no defects; I1 explicit packet working directory
and original child evidence status clarified. Q1 the single-pole collapse
limit and Q2 full initialized target placement remain open. No new Lean
theorem. V/M4 remain incomplete.

### Bounded neighboring-source scan

Parent bounded prior-work scan, 2026-11-29. Search terms combined BBP,
Fermat/Mersenne denominators, powers of two, rational approximation and
normality. Inspected the primary author post Robert Smith, “A faster
algorithm for extracting hexadecimal digits of π” (November24, updated26):
https://www.stylewarning.com/posts/faster-digit-extraction/ . Its Euler-series
regrouping shares modular powers across odd denominators and prime powers;
the final readout still takes the fractional part of a sum of local residues
and a tail. It supplies computational sharing, not an estimate placing the
actual canonical phase in a target. No implementation, benchmark replay,
originality claim or V inference follows from this scan. Existing project
principal-part compression remains the mathematical baseline. This limited
search found no applicable visitation theorem for the new cofinal pole test.


## Independent Pschill head and the unselected common phase

Baseline f7357912e15c1bb67bb46e06038bda107948840e, branch feature/m4-universal-visitation. Paper work and exact Python fixtures only. No production edit, Git mutation, Lean declaration, compiler check, independent review or visitation claim from this worker.

### Endpoint and sources

The bounded test asks whether exact opposite-period initialized tails plus a truly distinct binary period determine the macroscopic common-output phase using actual reduced-denominator constraints. The target stays the initialized A recurrence, every 0<=a<b<=1 and every natural threshold, with output index n+1. This investigation is not a revised dyadic placement condition.

Source: David H. Bailey, *A Compendium of BBP-Type Formulas for Mathematical Constants*, Apr 8 2023, published PDF p.2 equations (1)--(3) and p.9 §4 equations (17)--(19), https://www.davidhbailey.com/dhbpapers/bbp-formulas.pdf. Local PDF hash cb3909fbbcb47e13e77ec253471673c8b657ec4f56836800dc87f76b5cff6e9e. PDFKit rendered p.2 and p.9 and they were visually inspected. In particular both printed forms of the Pschill/Euler formula have MINUS 2^5 in the numerator at offset45 before dividing by 2^26. One web-parsed rendering gave a plus, an extraction artifact, not a source erratum. The corrected test below checks the real effect of that wrong transcription. The already assessed classical asymptotic input is the prime number theorem in fixed progressions (Sutherland, slide3, https://math.mit.edu/~drew/PrimeGapsOberwolfach1.pdf, fixed modulus4, coprime classes1 and3; ordinary PNT for the aggregate). No moving progression estimate. Existing compression and null-state results in docs/m4-prime-compression.md are retained as paper inputs. This is not the conditioned gcd-one Padé triple in docs/m4-shared-residuals.md; no approximation order or algebraic height comparison is asserted.

Write A(n)=4/(8n+1)-2/(8n+4)-1/(8n+5)-1/(8n+6), Ahat(n)=-4/(8n+2)-2/(8n+3)-2/(8n+4)+1/[2(8n+7)], and their exact initialized partials S_n and Shat_n with radix16. Their periods are pi and -pi. The Bailey (2) alternating radix -4 Euler/Adamchik–Wagon series has coefficient E(k)=2/(4k+1)+2/(4k+2)+1/(4k+3). Two rows at 2n,2n+1 give E(2n)-E(2n+1)/4 with offsets r=1,...,8 and coefficients (2,2,1,0,-1/2,-1/2,-1/4,0). This is precisely (A-Ahat)/2 coefficientwise. Its matching prefix adds no independent old-head expression: it is (S_n-Shat_n)/2. At coincident cutoff it does not remove any common fixed-scale prime mass: compressed R=A-Ahat has nonempty ordered initial sums positive, because its positive coefficients at 1,2,3 dominate the later negatives; it transforms by chi_4(p). Thus the known rational counterpart to E is not a new phase discriminator.

### The genuinely distinct signed-base period

Let B(k)=sum_r c_r/(60k+r), P_K=sum_(j=0)^K (-2^30)^(K-j)*B(j), P_-1=0. Here is the complete normalized integer coefficient table b_r=2^floor(r/2)c_r, zeros omitted. This is equivalent to source (3)/(19) with its outer 2^-26 included in c_r.

    r    3  5  6  9 10 15  18  21  25 27 30 33  35  39  42 45 50 51 54 55 57
    b_r 12 10 24 12 20 -2 -24 -12 -10 12  4 12 -10 -12 -24 -2 20 12 24 10 12

The real value has an independent paper derivation. For a=4,8, J_a=Im sum_(j>=1) ((1+i)/a)^j/j = atan(1/(a-1)) using the absolutely convergent logarithm on |z|<1 and the right-half-plane value of 1-z. The angle argument in (3-i)^2(7-i)=50(1-i) gives 2J_4+J_8=pi/4. In detail 0<J_8<J_4<pi/4 and hence the sum is in (0,pi), where the prescribed argument is unique. Splitting powers mod4 gives

    8 J_4 = sum_(k>=0) (-1/64)^k (2/(4k+1)+1/(4k+2)+(1/4)/(4k+3)),
    4 J_8 = sum_(k>=0) (-1/1024)^k ((1/2)/(4k+1)+(1/8)/(4k+2)+(1/64)/(4k+3)).

Put k=5n+a in the first and k=3n+b in the second, 0<=a<5 and 0<=b<3. Scaling denominators by3 or5 gives common ratio -2^-30, offsets 12a+3r and 20b+5r for r=1,2,3, respectively. The three overlaps 15,30,45 are added before taking b_r. At45 the resulting c_45=-2^-21, consistent with the visually verified source. Thus sum B(k)/(-2^30)^k = pi. A plus transcription differs by 2^-20 times the strictly positive alternating geometric-weighted sum of 1/(60k+45). All weights and periods in the three-head comparison below are literal, not replaced by a conditional visitation theorem. The distinct identity is not presently kernel checked.

### Actual reduced denominators

At aligned physical m=15L take K=2L, so (-2^30)^K=16^m, and put L_m=60K+57=8m+57. For p>5 any nonzero term denominator d=60j+r is divisible by3 or5. If p^e|d, then d/p^e>=3, so p^e<=L_m/3. At p=3,5 the largest possible exponent is O(log m), and the dyadic denominator divides 2^27 since c_r has dyadic exponent <=26 and every even supported offset is 2 modulo4. Therefore log den(P_K)<=(8/3)m+o(m) by fixed-cutoff odd lcm/PNT and the usual negligible higher powers. This upper bound does not require primality of any individual denominator.

For p>5 prime with p^2>L_m, let the cofactor be a=(60j+r)/p when a term has a pole. Then a is divisible by3 or5 and a< p. Take 1<=r<=60 congruent to pa mod60, and set b_r=0 for unsupported r. Using 30j=(pa-r)/2=a(p-1)/2+(a-r)/2 and the supplementary law for 2 yields the literal p-integral congruence

    p*16^(-m)*P_K = sum_(1<=a<=floor(L_m/p))
                    sigma_(p,a) b_r/(a*2^floor(a/2))  (mod p),
    sigma_(p,a)=(-1)^((pa-r)/60) chi_2(p)^a.

For nonzero b_r, r determines j=(pa-r)/60 >=0 and cutoff j<=K exactly because r<=57. The formula sets unsupported terms to zero. The signs and r depend only on p mod120 and a, and unsampled residues are not inserted across the endpoint. The a=3 term exists precisely when 3p<=L_m: since p is a unit mod20 its r is in {3,9,21,27,33,39,51,57}, all with |b_r|=12. Thus it has absolute size2. The only other possible terms below9 have a=5,6 and are each at most1/2 because their offsets respectively have |b_r|=10,24. For a>=9 the total absolute size is at most (24/9) sum_(a>=9) 2^-floor(a/2) = 1/2. Consequently every rational compressed initial sum containing a=3 has its sign and abs>=1/2. This is a real sign of the rational compressed sum, NOT its canonical residue modulo p or the real sign of the global phase.

Fix integer H. On p>m/(H+1), p<=L_m/3, eventually p^2>L_m. The compressed values range over a finite set of nonzero rationals indexed by p mod120 and upper cofactor <=8(H+1)+O(1), so their finitely many numerators and denominators are units for all such p eventually. Then v_p(P_K)=-1. Taking m large first and H large second, and using the upper bound gives

    log den(P_(2L)) = (8/3)m+o(m), m=15L -> infinity.

No claim of every prime surviving below this fixed-scale range, or uniformly for growing H. The result also applies to the odd denominator, since the dyadic factor is bounded. In the exclusive a=3 band (L_m/5,L_m/3], absence of all other pole cofactors gives direct survival for p>5 when p^2>L_m.

For exact A and Ahat, their eligible large primes p=1 mod4 have respective thresholds 8u+5 and 4v+O(1) at cutoffs u,v, and p=3 mod4 thresholds 4u+3 and 8v+O(1). For Ahat this follows from its two odd offsets3,7 and even offsets2,4: the first p=1 mod4 pole is 2p at offset2 and the first p=3 mod4 pole is p at offset3 or7. The exact fixed-scale survival for Ahat follows by the same symmetric compression as A: its transform interchanges the two states if p=3 mod4, and the nonempty ordered initial sums of each state retain their fixed strict signs. Ahat has odd reduced denominator by combining its apparent halves. For comparable growing cutoffs u,v,m (all between cL and CL for fixed c,C>0 and common L->infinity, with m aligned), we obtain

    log gcd(q_A(u),q_hat(v)) =
         min(4u,2v)+min(2u,4v)+o(L),
    log gcd(q_A(u),q_hat(v),den(P_(2m/15))) =
        1/2 min(8u,4v,(8/3)m)+1/2 min(4u,8v,(8/3)m)+o(L).

For proof, intersect the eligible intervals for each mod4 class, disregard the bounded endpoint offsets, remove p<=CL/(H+1) in the lower bound, apply the reviewed fixed-H principle and PNT mod4, then H->infinity. Higher powers add o(L), since all relevant individual supported powers are O(L). At the same physical scale u,v=m+o(m), the denominator exponent drops from 4m+o(m) for the opposite-period pair to (8/3)m+o(m) for the triple. That reduction still does not fix a sign or target placement.

### Whole-tail readout and its exact ambiguity

At common output N>=max(u,v,m), put W=16^N*pi. Orient the three old rational heads as

    X_1=16^(N-u)*S_u,
    X_2=-16^(N-v)*Shat_v,
    X_3=16^(N-m)*P_(2m/15).

There are exact individual signed tails t_i with W=X_i+t_i. They are the actual remaining parts of the three formulas with those signs and scales; their pairwise differences are exact rational head differences. Let q_i be the three actual reduced denominators of X_i. Multiplying by powers of16 does not change their odd parts, and q_1 and q_2 are odd; thus g=gcd(q_i) is exactly the gcd above. If one retains t_i, q_i and all pairwise rational head differences but does not pin any initialized numerator, the exact compatibility lattice is

    intersection_i (t_i + (1/q_i) Z) = W+(1/g) Z.

This is an equality of literal real sets: any difference from W has q_i times that difference integral for all i, equivalent by Bézout to g times integral. For a fixed pair, let g_12=gcd(q_1,q_2) and write q_i=g_12 q_i' for i=1,2. Put K=lcm(q_1,q_2)(X_1-X_2) in Z. Then X_1=n_1/q_1 with n_1 ≡ K*(q_2')^-1 (mod q_1') if q_1'>1, and with the congruence vacuous otherwise. Thus the complete exact relative tail supplies X_1 up to the pair's shared shift, not the selected residue on that shift lattice. This does not state the actual numerator is unknowable; it identifies precisely what the relative interface leaves to the actual numerator.

Require every translated rational still to be reduced with the original denominator. Writing X_i=a_i/q_i and translating by k/g adds (q_i/g)k to its numerator. Primes p not dividing g, or not having v_p(q_i)=v_p(g), are unaffected for that coordinate. Otherwise the unit requirement excludes at most one residue class k mod p, and it never excludes zero. For K_0=3 heads (or any fixed finite number with analogous survival), impose k=0 mod B where B is the product of primes <=K_0. Remaining primes p>K_0 exclude at most K_0 classes per prime. By CRT inclusion-exclusion for an open interval of integer-parameter length H_k, valid choices are at least

    (H_k/B) prod_(p|g,p>K_0)(1-r_p/p) - prod_(p|g,p>K_0)(1+r_p),

where r_p counts the distinct forbidden classes. Each term counts one residue class with error <=1, and imposing B leaves other p unrestricted. Both products cost exp(o(L)) since omega(g)=O(L/log L) by PNT and its prime support O(L). In particular every prescribed fixed open cut, or an open arc of width exp(-o(L)), contains many translated phases eventually. Choose an appropriate interval of k of length g times the width. One can discard k divisible by g without affecting existence. This preserves full q_i, not just membership in 1/q_i Z. Untouched prime powers also retain exact actual lifted residues because the rational edit is p-integral there.

A coherent raw comparison is possible. Let n_0=min(u,v,m), and q_i^raw denote the original reduced denominators before output scaling (including the possible dyadic factor for P). For a raw seed difference d/g at n_0 use oriented differences 16^(n_i-n_0)d/g at each old cutoff, with n_i=u,v,m. The unoriented Ahat difference carries the opposite sign. At N all oriented differences are 16^(N-n_0)d/g; multiplying by 16^(N-n_0) is a permutation mod odd g, so each permitted k modulo g can be realized this way. Raw denominator units are also preserved: at odd p the congruence criterion is transported by the appropriate unit scaling, and the raw edit is 2-integral, so a pre-existing dyadic prime power is undisturbed. Each family evolves under its same exact forcing after its old entry, including the P family after grouping rows in pairs or at original signed-base rows with the correct parity. Its common output varies by the same pure homogeneous shift; its literal original tail remains unchanged. This comparison is NOT zero initialized and changes the actual selected numerators at common primes. Forcing before a changed entry is not asserted. Translated histories therefore do not satisfy all the original zero-entry identities for the same pi. They only satisfy the relaxed denominator-and-relative-tail interface. Nothing forces any such translated candidate to be the actual one.

For example, at comparable cofinal anchors take any integer J=J(L)=o(L). Pick the phase of the changed W inside (1/5-c*16^-J,1/5+c*16^-J) for fixed 0<c<1/100. As 16^j/5 has fractional part1/5, every changed pure phase through j<=J is within c of1/5. For the changed A recurrence the actual tails tend to zero uniformly for n=N+j, so it avoids (1/3,2/3) throughout that finite window for sufficiently large N. Alternatively any specified admissible j<=J can be placed into a fixed middle subinterval of any prescribed (a,b) by choosing one preimage under times16^j at N with width >=constant*16^-J. The same tail margin then makes it a changed recurrence hit at N+j+1. For the original dyadic application u=m0, M=4m0, v=m0+O(log^2 m0), and m=15 floor(m0/15) (P cutoff). The original shift family is within J=O(log^2 m0); all geometry and margins can be retained in the comparison, while the actual old initialized numerator is not retained. No small-size raw edit at this large amplification is proved, and no statement is made at arbitrary shifts beyond the window. The direction and magnitude of a zero-initialized hit remain wholly open. This marks the failure of the denominator-and-three-exact-tails consumer, not a counterexample to V or to an estimate that uses the entire actual numerator.

### Different next inquiry

Do not add a fourth linear pi tail solely to shrink g. A nonlinear independent constraint can remove the exact rational-translation symmetry. Consider the existing true pi^2 period and the exact oriented rational head V for W^2=16^(2N)pi^2, at a separately selected cutoff with denominator Q_2 and exact remaining signed tail. An exact rational translate W+k/g cannot share its same quadratic tail/lattice unless k=0: Q_2(2W k/g+(k/g)^2) would be integral, contradicting irrationality for nonzero k. This fact alone does not give a hit. The next discriminating test is quantitative and different from the archived scalar upper/lower sqrt enclosure: for a rigorously bounded width eps of that *same* quadratic tail, examine whether the simultaneous necessary modular tests

    dist(Q_2(2W*k/g+(k/g)^2),Z) <= Q_2*eps

can exclude every compatible candidate in a prescribed missing-word block, retaining the exact initialized affine congruences and positive margins, without evaluating W to the very digits being sought. A tail interval of width eps permits the displayed bound on a difference of two members; if Q_2*eps>=1/2 this test is vacuous. The effect of the huge absolute integer part of W, and the running square-conductor and width, must not be dropped. Neither feasibility of that precision at the intended cost nor exclusion of the ACTUAL avoiding candidate is claimed. If the test merely isolates W without locating it, that is another mathematical failure, not a compiler task.

Independent review identified a concrete first precision obstruction. At square
cutoff t, the [reviewed quadratic period](m4-shared-residuals.md#quadratic-periods-and-equal-cutoff-enclosures)
has F_t<0, |F_t|~1/(32t^2), and odd prefix denominator at least
exp(8t+o(t)). Scaling to W^2 preserves that odd conductor. Any interval
containing both the actual scaled tail and zero therefore has width
ε>=16^(2N-t)|F_t|. Consequently, for t tending to infinity and N>=0,

    log(Q_2 ε)>=(8-ln16+o(1))*t+2N*ln16-2ln t-O(1) -> +infinity.

The necessary distance-to-integer inequality then excludes no candidate.
This rules out that sign-to-zero enclosure, not every sharper quadratic
predictor. A new interval would need Q_2 ε<1/2, initialized-data evaluation,
and the full corrected rational conductor, including any new dyadic or other
coefficient denominator. Only after that gate is met is word-conditioned
exclusion worth testing. No such sharper interval or exclusion is supplied.

### Reproduction

Run python3 -u check.py in /tmp/pi-m4-pschill-coupling.5X3mduKT. The exact checker enumerates 60 independently regrouped coefficient slots, 128 Euler-row identities, 4032 finite normalized states, 2 rational period enclosure tests (including wrong plus45 exclusion), 1186 local prime-fold identities, 474 single-pole triple-survival checks, 1372 finite prime-power supports, and 10 changed-entry phase fixtures with actual denominators at five old anchors m=45,60,90,120,180. Both actual raw and scaled denominators and the exact paired differences are tested in the latter. The fixtures use rational enclosure arithmetic and print no digits of the actual phase. They do not check any asymptotic or an actual interval visit. The initial plus45 exploration is retained separately as a parser/transcription diagnostic and is not accepted as pi. No Lean or production files changed.

### Alignment and local Lean bridge limits

Aligned physical m=15L is a cofinal paper diagnostic class, not a dyadic power. No checked dyadic grid, h/v range, or tail-clearing proposition is applied at m itself. The comparison in the frozen report retains original dyadic indices only by using their existing quarter cutoff m0=2^(s-2) for A and the distinct aligned cutoff m=15 floor(m0/15) for the Pschill head. Their physical common output N=4m0 (and N+j when shifted) uses an explicit multiplier 16^(N-m) for the Pschill head and its entire signed tail. The negative consumer test uses that tail as an exact value, not a small approximation. No Pschill analytic tail approximation at amplified dyadic scale, new uniform kernel statement or Lean bridge is proved. The unit-sieve alternatives may meet the original geometry and phase margins but do not retain the original actual initialized numerators, and hence they are not counterexamples to the actual dyadic transfer or V.

A positive broader route at the aligned anchor alone would still need an actual guarded hit in each interval cofinally, not just a sign of a compressed rational residue, a gcd asymptotic, or a compatible alternate translated phase. The absolute convergence and value of the distinct signed-base series are reconstructed at the paper level only.

A separate parent paper-to-Lean-contract extraction checked the current
Series/Orbit declarations against the source. The original checked
hasSum_bbpCoeff has full type HasSum(fun j:Nat =>bbpCoeff j/(16:Real)^j)
Real.pi. It is not a theorem about B. The prospective B contract is HasSum
of the real zero-based terms B(k)/(-2^30)^k to Real.pi, with all21 signed
dyadic coefficients and positive denominators retained. No such local Lean
result is claimed. Its convergence has an elementary geometric majorant,
since abs(B(k))<=sum abs(c_r)/3. A termwise integral route would use ratio
-x^60/2^30 on[0,1], continuous polynomial numerator, constant summable
majorant, measurability and integrability, and a separate evaluation of its
distinct rational integral. The existing B1 source-review record is a dated
baseline; original B1 and its convergence are already discharged. The
classical logarithm/arctangent reconstruction above proves the new identity
at paper level, not the corresponding Lean obligations. Both downstream
interval margins and the original recurrence index+1 remain required.

Parent independently downloaded the same source hash and visually inspected
both rendered pages2 and9. Poppler was unavailable; the existing native
PDFKit renderer provided PNGs without installing tooling. Both show negative
c45, so no source typo is reported. Parent read the complete frozen report,
checker and bridge addendum, reconstructed the compression and unit sieve,
and replayed unchanged: exit0, empty stderr and byte-identical receipt.
Finite fixtures do not prove any denominator asymptotic, tail identity or V.

Immutable packet `/tmp/pi-m4-pschill-coupling.5X3mduKT/`:
report3a4b53f8cb1ffc59c164e919fed9306d0927bf30fc57920ae2026eafc5dfc6ab,
checker5a6daf1861fab940066726a33ec98cb6b69dcd52e99ac6710d1737bee2992482,
receiptd545125be81290198c122b5af58a8ffedc0108870ceb77720b5711b86215c3b4,
bridge3e3f5592409f9c3a5f720b5e50356b31d9dcb4eca5606e08f0d6409d681f6a49.
Independent review found no defects. I1 summary scale/finite-phase wording
clarified; Q1 initialized placement remains open, and the old quadratic
sign-to-zero enclosure fails the first precision gate as shown above. No
imported Lean library, source code or axiom; V/M4 remain incomplete.


The subsequent [Apéry precision and mixed-pole investigation](m4-shared-residuals.md#an-apéry-precision-test-for-rational-edits-of-the-initialized-orbit)
crosses the quadratic precision gate with full reduced denominators and
certified initialized evaluation, at independently reviewed paper level.
A finite bank rejects every nonzero rational edit of bounded height, but the
zero edit passes even under hypothetical actual avoidance. The distinct
mixed-square conductor saving and its nondecaying real remainder are in the
same record. Neither result places the actual initialized phase.


The [actual quadratic word-scale comparison](m4-shared-residuals.md#actual-quadratic-cofactor-and-the-word-scale-collision-test)
now isolates a joint collision count for initialized rational square-root
prefixes. Eventual omission forces a power excess of matching NONZERO source
differences at H=floor(log_16 p). A cofinal-prime upper estimate would contradict
omission, but remains unproved. Source-only Weil bounds and local marginal
entropy do not supply it. The collision principle is already present in the
prior cubic screen; this comparison identifies a different actual source,
not a proved arithmetic saving. Paper argument independently reviewed; no joint upper bound.

For this comparison the total joint count differs by O(p log p) from the
root-block collision energy, which is within a factor four of true π
length-H block collision energy. No arithmetic saving has been obtained
by this change of presentation. Cofinal primes 2·16^H<p<4·16^H remove wrap.


The [initialized square-gap screen](m4-shared-residuals.md#the-initialized-near-shift-square-gaps)
keeps full root integer parts in elimination. Exact nonzero rational gaps
have conductor too large for the required word scale. A new quadratic
reflected zero gives a tagged-subset upper bound, not a total collision
upper. Gap-byte nonperiodicity is a weak actual-selection consequence;
full exponential complexity remains equivalent to V. Paper review complete; actual joint selection remains open.


The [costed gap comparison](m4-shared-residuals.md#canonical-gap-bytes-exact-adjacent-obstruction-and-finite-precision-comparison)
shows that on collisions a dyadic gap tag is precisely an index congruence.
Word compression pays the same modulus factor as the tagged upper; nested
tags add no independent saving. A global altered-root comparison retains
actual q and all leading raw quadratic prime digits, but loses exact forcing
and higher residues. New paper arguments passed independent review; V stays open.


The [second-prime-digit coherence test](m4-shared-residuals.md#second-pole-digits-guarded-positive-square-roots-and-window-coherence)
provides a real consumer stronger than a single-scale mesh estimate: small
consecutive LCMs lock the normalized rational shift, and coprime endcaps
make it zero. The generic arithmetic is kernel checked. The actual pole
bounds and guarded-root application remain independently reviewed paper arguments.
Changed incoming seeds still realize arbitrary prescribed short-window root
words; no target word for the initialized seed follows.
