# M4 continuation: arithmetic windows and rational corrections

Research record, 2026-11-26. This tests one unconditional neighboring method
against the actual BBP sequence. It does not supply V. Results are paper-level
unless a section explicitly identifies a kernel-checked implementation; the
[full comparison](#lean-formalization-of-the-full-comparison) is formalized.
The exact [M4 contract](proof-plan.md#m4-research-sequence--2026-11-26)
and the checked B1–B3/conditional B4/P3 frontier are unchanged.

## A finite-frequency consumer

Write `e(x)=exp(2*pi*i*x)` and `u_n=bbpRecurrence(n+1)`. For an interval I
strictly inside `(0,1)`, choose a real trigonometric polynomial

```text
P(x)=c_0+sum_(0<abs(h)<=H) c_h*e(h*x),
P(x)<=1_I(x),  c_0>0.
```

Such a minorant follows by uniformly approximating a nonzero continuous
nonnegative bump bounded by `1_I`, then subtracting a sufficiently small
positive constant. If arbitrarily late windows `(M,...,M+J-1)` satisfy

```text
sum_(0<abs(h)<=H) abs(c_h)*abs((1/J)*sum_(j<J) e(h*u_(M+j))) < c_0,
```

then each such window contains a visit to I. Otherwise all its P values are
nonpositive, contradicting the positive average. An interior subinterval
handles targets touching 0 or 1. This sufficient test uses finitely many
frequencies for one interval, without requiring normality or making cancellation
at every frequency a new acceptance condition. No BBP estimate for it is proved.

## The solved-neighbor theorem and failed direct application

Bailey–Crandall, [*Random Generators and Normal Numbers*](https://www.davidhbailey.com/dhbpapers/bcnormal-em.pdf),
Experimental Mathematics 11(4), 2002, Theorem 4.6 (printed p.534), states:
for fixed coprime integers `b,c>1`, constants `A,B,D>0` exist such that, for
`J>=1`, sufficiently large r, and integer h with `gcd(h,c^r)<D*c^r`,

```text
abs(sum_(j<J) e(h*b^j/c^r))
  < B*(A*c^(r/2)+J*c^(-r/2))*log(c^r).
```

Their sparse-forcing construction has long intervals with one unchanged
modulus; Corollary 4.9(i), p.536, applies it to Stoneham constants
`sum_(i>=1) 1/(c^i*b^(c^i))`. This is unconditional, unlike Hypothesis A.
The source PDF text and its theorem hypotheses were inspected; usable visual
screenshots were not returned by the tool. No source theorem was formalized.

Let `S_m=bbpPartialSum m`, `E(m)=bbpTail m`. The checked split gives

```text
16^(m+j)*pi=16^j*S_m+16^j*E(m),
S_(m+j)=16^j*S_m+16^j*E(m)-E(m+j).
```

Thus the phase error in replacing the recurrence by the rational orbit of a
frozen prefix is bounded by
`2*pi*abs(h)*(16^j*abs(E(m))+abs(E(m+j)))`. B3 gives
`abs(E(m))<=8/(15*(8m+9))`; its available bound guarantees a uniformly close
window only at length `J=O(log m)` for fixed accuracy and frequencies.
This describes the guarantee, not an assertion that every longer actual
window has large error.

In contrast, the source estimate at `q=c^r` has normalized right side
`B*(A*sqrt(q)/J+1/sqrt(q))*log q`. Making this small needs windows large
relative to `sqrt(q)*log q`. For a unit numerator a and fixed nonzero h,
`gcd(h*a,q)<=abs(h)`, so its gcd condition eventually holds; that does not
remove the length requirement. BBP prefixes also lack its fixed modulus tower.
The denominator argument below makes that mismatch explicit, even after any
fixed rational correction.

The short-window issue is substantive. At `q=3^r`, seed 1 and
`J=floor(log_16(q)/2)`, every `16^j/q<=q^(-1/2)` for `0<=j<J`. Therefore

```text
abs((1/J)*sum_(j<J) e(16^j/q)-1) <= 2*pi/sqrt(q) -> 0.
```

These unit seeds satisfy the favorable coprimality conditions but do not
cancel on logarithmic windows. This is not a model of the actual BBP seed;
it refutes a seed-independent strengthening of the proposed short-window step.

## Any fixed rational correction: prime denominators survive

Fix `R=P/Q in Q(X)` with integer polynomials P,Q and Q nonzero, defined at
all sufficiently large natural inputs. Its degree and coefficients are fixed,
not chosen anew with m. Let `q'_m` denote the odd part of the reduced denominator
of the rational number `S_m+R(m)`.

First, a purely algebraic argument plus Dirichlet shows unbounded prime support.
Choose `k>=0` with `Q(k-5/8)!=0`, possible among `0,...,deg Q`. For sufficiently
large primes `p=5 mod8`, put `m=(p-5)/8+k`. Exclude primes dividing the fixed
nonzero integer `8^(deg Q)*Q(k-5/8)`. Then `p` does not divide Q(m).
If additionally `p>8k+1`, all coefficient denominators through m are less
than `2p`; exactly one equals p, namely `8*(m-k)+5`. Hence

```text
S_m=-16^k/p+(a p-integral rational),
v_p(S_m+R(m))=-1,       q'_m>=p=8m-8k+5.
```

The choice of k matters: `R_K(X)=sum_(ell=0)^K 16^ell/(8X+5-8ell)` cancels
precisely those offending terms at fixed offsets `0,...,K`. Choosing an offset
outside the finitely many denominator roots repairs the argument. The claim
with k=0 for every R would be false.

The pinned source theorem `Nat.forall_exists_prime_gt_and_modEq` in
`Mathlib/NumberTheory/LSeries/PrimesInAP.lean` specializes at modulus 8 and
residue 5 to

```text
forall N : Nat, exists p>N, p.Prime and p == 5 [MOD 8].
```

That small interface was compiled; the general valuation argument was not.
This alone proves a subsequence result, which would not exclude selecting
different favorable anchors. The next source-dependent step closes that gap.

### All-anchor strengthening using PNT in a fixed progression

Let M_m be the squarefree product of primes `p=1 mod4` in `(4m+3,8m+1]`.
Each is congruent to 1 or 5 modulo 8 and appears exactly once among A's
coefficient denominators through m, as `8j+1` or `8j+5`. The endpoints ensure
`j<=m` and `2p>8m+6`; the corresponding numerator 4 or -1 is not divisible
by p. Therefore `v_p(S_m)=-1`. Every such prime not dividing Q(m) survives:

```text
M_m/gcd(M_m,abs Q(m)) divides q'_m,
q'_m >= M_m/abs Q(m).
```

The prime number theorem in progressions gives `Theta(x;4,1)~x/2`, with
`Theta(x;q,a)=sum_(p<=x, p prime, p=a modq) log p`. See Sutherland,
[*Sieve theory and small gaps between primes: Introduction*](https://math.mit.edu/~drew/PrimeGapsOberwolfach1.pdf#page=3),
Oberwolfach, 6 July 2015, PDF index 2. Only the fixed coprime pair `(4,1)` is
used; no estimate uniform in a growing modulus is assumed. Consequently

```text
log M_m=Theta(8m+1;4,1)-Theta(4m+3;4,1)=2m+o(m),
log(abs Q(m))=O(log m),
liminf_(m->infinity) log(q'_m)/m >= 2.
```

In particular, for every `eps>0`, `q'_m>=exp((2-eps)*m)` at every sufficiently
large m. This strengthening is a paper consequence of the inspected PNT source,
not a kernel result from the Dirichlet probe.

## A fixed rational correction cannot leave an all-orders flat error

For every such R there are `d in Z` and `c in Q`, `c!=0`, with

```text
E(m)-R(m) ~ (c/15)*m^d.
```

To see this, put `D(m)=E(m)-R(m)` and
`G(X)=A(X+1)-16*R(X)+R(X+1)`. The exact tail shift gives
`16*D(m)-D(m+1)=G(m)`. The rational function G is nonzero: otherwise
`A(X+1)=16R(X)-R(X+1)` would contradict the
[weighted-pole obstruction](m4-rational-forcing.md#pole-structure-a-sharper-separating-example).
The four shifted poles lie in distinct integer-shift orbits and have nonzero
weighted residues. Thus G has a nonzero rational leading ratio c and integer
degree difference d, with `G(m)~c*m^d`.

Both R and D have at most polynomial growth on the eventual naturals.
Iterating the difference equation and letting L tend to infinity gives

```text
D(m)=sum_(r=0)^(L-1) G(m+r)/16^(r+1)+D(m+L)/16^L,
D(m)=sum_(r>=0) G(m+r)/16^(r+1).
```

Polynomial growth kills the boundary term and guarantees absolute convergence;
an exponential homogeneous solution cannot survive. To divide by `m^d` and
pass to the limit, use `abs(G(s))<=C*s^d` for large s. If `d>=0`, the normalized
terms are bounded by `C*(1+r)^d/16^(r+1)`; if `d<0`, by `C/16^(r+1)`.
Both are summable. Each fixed-r term tends to `c/16^(r+1)`, whose sum is c/15.
No analyticity or convergent asymptotic expansion of E at infinity was assumed.

For example, `R=0` gives `E(m)~1/(64*m^2)`. For `R(m)=1/(64*m^2)`, exact
Laurent coefficients give `G(m)~-345/(512*m^3)` and therefore
`E(m)-R(m)~-23/(512*m^3)`. This verifies a nonzero leading error, not merely
an upper bound compatible with unexpectedly better approximation.

## What this does and does not rule out

For a fixed rational correction tending to zero, the residual has some fixed
inverse-power order, so its absolute-error guarantee allows only
`J=O(log m)` uniformly close frozen-prefix windows. Meanwhile its corrected
odd denominator grows at least exponentially, by the PNT-dependent argument.
Even granting an analogue of the neighboring bound with uniform constants for
these moduli, its required window scale is incompatible with that guarantee.
The original theorem's fixed-tower requirement also remains unsatisfied.

This rules out that fixed-correction repair of that sufficient comparison.
It does not rule out actual cancellation, later returns to small phase error,
comparisons that exploit cancellation in the errors, approximants of growing
order, or V. Arbitrary rational R also satisfies the residual theorem, but a
large integer-valued polynomial part can disappear in circle phases; a large
raw error must not be mistaken for an actual circle-phase obstruction. The
application above concerns corrections tending to the vanishing tail.

The reassessment is to stop computing more fixed-order corrections for this
comparison. A different estimate would have to exploit the changing BBP moduli,
or establish compatible denominator and residual bounds for a genuinely
different approximation. Those inputs remain open; no such premise is added
to the target.

## Receipts

The worker reports are `/tmp/pi-m4-fourier-window-applicability-final-20261126.md`
and `/tmp/pi-m4-fixed-rational-correction-report-final.md`.
The parent inspected and reran the exact-rational checker
`/tmp/pi-m4-fixed-correction-check-final.py`, SHA-256
`3d8977fff7ce4cc423a5e0928c145bb6ebfb727c65b221078178ec694721e9f4`: exit 0.
It checks finite prime/residue examples, deliberate cancellations, first
asymptotic coefficients and product divisibility. These are sanity checks;
universal claims rely on the paper arguments above.

The scratch `/tmp/pi-m4-dirichlet-probe-v1.lean`, SHA-256
`23b5703ec2a0d2170aaa1fad942a96ac164df418fbd20d616da259edaa824f46`,
instantiates the displayed prime theorem and prints only `propext`,
`Classical.choice`, `Quot.sound`; worker and parent compilations exited 0.
No valuation, PNT, residual-asymptotic or
visitation theorem was added to the project. No dependency or audit changed.

## Growing-order corrections: a uniform obstruction

The preceding fixed-rational result leaves open a different question: can
the truncation order grow with the anchor, making the tail error exponentially
small without increasing its odd denominator? The following paper argument
handles every finite order of the natural inverse-power expansion. It does
not cover Padé approximants or modular coincidences. Independent review of
this extension is complete in the
[continuation review record](agy-reports/m4-continuation-review.md).

Write

```text
w(s)=2*1_[1,4](s)+1_[1,5](s)+1_[1,6](s),
A(m)=integral_1^6 w(s)/(8m+s)^2 ds,
E(n)=(1/64)*sum_(r>=0)16^(-r-1)
                 *integral_1^6 w(s)/(n+r+1+s/8)^2 ds.
```

The reciprocal derivative proves the first identity; the weight has integral
15. Equivalently E(n)=integral (n+u)^(-2) dmu(u), for a positive measure mu
of mass 1/64 supported on [9/8,infinity). All moments mu_j are finite because
geometric decay dominates each polynomial in r. Define

```text
a_j=(-1)^j*(j+1)*mu_j,
R_K(n)=sum_(j<K) a_j/n^(j+2),  D_K(n)=E(n)-R_K(n).
```

For every x>=0 and finite K>=0, a finite algebraic identity gives

```text
(1+x)^(-2)-sum_(j<K)(-1)^j*(j+1)*x^j
  =(-1)^K*x^K*((K+1)+K*x)/(1+x)^2.
```

It is valid outside the Taylor convergence disk. Integration yields

```text
(-1)^K*D_K(n)
  =integral (u/n)^K*((K+1)+K*u/n)/(n+u)^2 dmu(u)
  =d_K(n)>0.
```

For fixed K this positive integrand strictly decreases with n. Dominated
convergence also gives the fixed-order asymptotic
`D_K(n) ~ (-1)^K*(K+1)*mu_K*n^(-K-2)`, confirming these are the natural
coefficients. The following uniform bound does not use that fixed-K limit.
For n>=1 select just the r=n-1 summand, where u=n+s/8>=n. Its remainder
factor `(u/n)^K*((K+1)+K*u/n)` is at least one for every K. Thus

```text
abs(D_K(n)) >=16^(-n)*A(2n)
            >=15*16^(-n)/(16n+6)^2
            >=(15/484)*16^(-n)/n^2.                 (U)
```

This holds for every n>=1 and every finite K>=0, including an arbitrary
choice K=K(n). No convergence of the infinite asymptotic series is asserted.

### Coefficient denominators at arbitrary order

Let c_1=4,c_4=-2,c_5=c_6=-1 and v_(r,a)=r+1+a/8. Integrating the moment
polynomial gives

```text
integral w(s)*(r+1+s/8)^j ds
  =-8/(j+1)*sum_a c_a*v_(r,a)^(j+1),
a_j=(-1)^(j+1)/8 *sum_a c_a*sum_(r>=0)16^(-r-1)*v_(r,a)^(j+1).
```

The division by j+1 cancels; it cannot introduce a new denominator prime.
The geometric moments M_l=sum r^l/16^(r+1) satisfy M_0=1/15 and
`15*M_l=sum_(t<l)binomial(l,t)*M_t` for l>=1. Hence
15^(l+1)*M_l is integral, and the binomial expansion above proves
`120^(j+2)*a_j` integral. Consequently

```text
R_K(n) belongs to Z[1/(30n)]
```

for every finite K and positive integer n. The first three coefficients
are 1/64, -23/512 and 415/4096. Every prime p in the earlier product M_n
exceeds n and 5, so R_K(n) is p-integral while S_n has valuation -1.
Its valuation therefore remains -1 in S_n+R_K(n). Unlike the general
fixed-rational bound, no Q(n) factor is lost:

```text
M_n divides the odd reduced denominator q'_(n,K),
q'_(n,K)>=M_n=exp(2n+o(n)), uniformly in K.
```

Only the previously inspected fixed-progression PNT is used in the last
asymptotic; the prime-divisibility statement is elementary exact arithmetic.

### Three distinct real comparison errors

Fix one anchor n and order K, and freeze P=S_n+R_K(n). The exact BBP split
gives three different comparisons with the rational orbit 16^j*P:

| Compared sequence | Exact real difference |
| --- | --- |
| 16^(n+j)*pi | 16^j*D_K(n) |
| S_(n+j) | 16^j*D_K(n)-E(n+j) |
| S_(n+j)+R_K(n+j) | 16^j*D_K(n)-D_K(n+j) |

The final row keeps K fixed within that window. It is not the raw-prefix
identity, and no smallness of a growing-order R_K(n+j) is assumed.
If the first difference has absolute value at most eta>0, (U) forces

```text
j <= n+2*log_16(n)+log_16(484*eta/15).
```

A window j=0,...,J-1 has length at most one more than this bound. The
raw-prefix row has the same n+O(log n) restriction because
`0<E(n+j)<=1/(64n^2)` and the triangle inequality bounds
16^j*d_K(n) by eta+1/(64n^2). For the corrected-prefix row, constant sign
and monotonicity give absolute difference at least `(16^j-1)*d_K(n)`,
again allowing only n+O(log n). All constants can be independent of K(n).

Even granting the unavailable uniform version of the fixed-tower exponential
sum estimate, its sufficient window scale sqrt(q')*log q' is exponential
in n. Arbitrarily high natural truncation order therefore cannot repair
this absolute-real-shadowing comparison at any subsequence of anchors.
Large real error may still be close to an integer. Actual modular phase
cancellation, circular coincidences and other rational approximants remain
unexcluded, and V remains open.

The immutable report is `/tmp/pi-m4-growing-order-report-v1.md`, SHA-256
`535d0dbf2f78fe57ae91bea5528084f7280f089cdf732eae837044edefc07cd3`.
The parent inspected and reran `/tmp/pi-m4-growing-order-check-v1.py`,
SHA-256 `4e30e84a0b84a103752fe2e2c19bee915daedf5ca42e05c5b4a9fd073f9f999c`:
exit 0. It checks 30 coefficient orders, exact finite remainder identities,
sampled monotonicity and 245 anchor/order denominator pairs. Those finite
checks are sanity evidence; the infinite sums and universal inequalities
above remain paper mathematics. No production Lean declaration changed.

## Rational tail quadrature and exact radix clearing

A separately reviewed paper test uses the same actual positive tail measure,
with moments `mu_l`, to replace the inverse-power polynomial by a Gaussian
rational rule. This gives a uniform analytic bound but fails exact radix
clearing at every fixed order. It does not rule out growing order, small
nonzero modular residues or a corrected-prefix argument.

The source is Allen, Chui, Madych, Narcowich and Smith,
[*Pade approximation and gaussian quadrature*](https://doi.org/10.1017/S0004972700043641),
Theorem 1, printed pp.65–66. Its denominator-degree-first `[m,m-1]` approximant
to the ordinary Stieltjes transform is the m-node Gaussian rule. The actual
measure is positive, has infinite support in `[9/8,infinity)` and finite
rational moments, so these hypotheses hold. The source permits formal moment
series; no convergence of the inverse-power series is assumed. The present
tail approximant comes from differentiating the finite ordinary rule, rather
than applying the source theorem directly to the squared-denominator tail.

Let `q_m` be the monic degree-m orthogonal polynomial, with distinct positive
nodes `xi_i` and positive Gaussian weights `w_i`. The rational moment system
is nonsingular because the integral of a nonzero polynomial's square is
positive. Thus `q_m`, and the following `P_m,Q_m`, have rational coefficients;
the individual nodes and weights need not be rational. For `m>=1`, put

```text
Q_m(X)=(-1)^m*q_m(-X)=product_i(X+xi_i),
G_m(N)=sum_i w_i/(N+xi_i)=P_m(N)/Q_m(N),
R_m(N)=-G_m'(N)=sum_i w_i/(N+xi_i)^2.
```

Here `deg(P_m)=m-1`, `deg(Q_m)=m` and `Q_m(0)>0`. Nonzero residues imply
`P_m(-xi_i)!=0`, so the numerator `P_m*Q_m'-P_m'*Q_m` is nonzero at every
root of `Q_m`. The reduced rational-function denominator of `R_m` therefore
has degree exactly `2m` and nonzero constant term. This assertion does not
preclude integer gcd cancellation after evaluation.

Set `I_k(N)=integral q_m(u)^2/(N+u)^k dmu(u)` and
`kappa_m=integral q_m(u)^2 dmu(u)>0`. Polynomial division and orthogonality
give the ordinary transform error `I_1(N)/Q_m(N)^2`. Differentiation, justified
locally for `N>0` by the finite moments and positive support, yields

```text
E(N)-R_m(N)=I_2(N)/Q_m(N)^2
              +2*Q_m'(N)*I_1(N)/Q_m(N)^3 >0.
```

Orthogonality and monicity also give
`mu_(2m)=kappa_m+integral(u^m-q_m(u))^2 dmu`, hence
`kappa_m<=mu_(2m)<(2m)!`. Since `Q_m(N)>=N^m`,
`Q_m'(N)/Q_m(N)<=m/N` and `I_k(N)<=kappa_m/N^k`, every finite `m>=1,N>0`
satisfies the uniform bound

```text
0<E(N)-R_m(N)<(2m+1)!/N^(2m+2).
```

This incorporates review improvement I1. For fixed m, dominated convergence
also gives `E(N)-R_m(N) ~ (2m+1)*kappa_m/N^(2m+2)`. The uniform inequality
does not depend on substituting a growing m into that fixed-order asymptotic.
The actual first three moments are `1/64,23/1024,415/12288`, so
`R_1(N)=4/(16N+23)^2`, with `kappa_1=73/49152`. For every natural N its
denominator is odd, greater than one and coprime to 4; no power of 16 clears it.

The all-fixed-order obstruction is elementary. For integer polynomials p,q
coprime over the rationals, with `deg(q)=d>=1` and `q(0)!=0`, a cleared Bezout
identity gives `U*p+V*q=D!=0` with integer coefficients. Write `e=v_2(q(0))`.
For `s>e`, `v_2(q(2^s))=e`, and the evaluated gcd divides D. Consequently

```text
oddDen(p(2^s)/q(2^s)) >= abs(q(2^s))/(2^e*abs(D))
                     >= c*2^(d*s) eventually, for some c>0.
```

Apply this to a reduced integer polynomial representation of `R_m`: for every
fixed m, its odd denominator is at least `c_m*2^(2*m*s)>1` for all sufficiently
large s. Factoring a general reduced denominator as `X^k*q_0(X)` gives the
same conclusion when `deg(q_0)>0`. Thus infinitely many exact dyadic clearings
force a fixed rational correction to be a Laurent polynomial over Q. This
necessary condition does not force dyadic coefficients: `(X+1)/(3X^2)` has
dyadic values at `X=2^s` for every odd s.

For growing m, write `R_m=A_m/B_m` as coprime integer polynomials, with a
Bezout constant D_m and `e_m=v_2(B_m(0))`. If `s>e_m`, exact clearing requires
`oddPart(B_m(2^s))` to divide D_m and `abs(B_m(2^s))<=2^e_m*abs(D_m)`.
No uniform arithmetic bound for these order-dependent quantities is proved.
The result bounds neither the odd denominator of `S_N+R_m(N)` nor distance
to a nonzero modular residue. It supplies no actual target hit or V theorem.

Frozen report `/tmp/pi-m4-tail-rational-clearing-20261128-0736/report-v1.md`,
SHA256 `e44140f50e4160ca2bbcad1d9dbf0693f7cb1dfa9540584ed2dfeb3eee2a673a`,
and its formal-coefficient checker were independently reviewed. The parent
rerun passed; it verifies the first moments and one-node polynomial identity,
not the universal analytic or Bezout arguments. Both source pages were visually
inspected. The bounded public Lean search found related resultant machinery,
not an exact Gaussian-tail implementation; no absence or originality claim
follows. This is paper mathematics, without new Lean exports. The continuation
review record owns I1's disposition and production-integration review.

## Dyadic anchors give later modular shadow blocks

The preceding absolute-error obstruction leaves room for cancellation modulo
integers. The actual BBP tail has such cancellation at explicit dyadic anchors.
The paper argument was independently reviewed; its full Lean formalization
and finite consumer are described below. It is not a visitation assertion.
Use the inclusive prefix S_N and tail E_N above, and the
[exact coefficient denominators](m4-transforms-and-periods.md#an-exact-transform-explains-the-dyadic-tail-coefficients).
For integers s>=32 define

```text
N=2^s, H_s=floor(s/(16*log_2(s+2))), V_s=floor(s/16).
```

For every 1<=h<=H_s and 0<=v<=V_s, set j=h(s+3)+v. There is an integer z
and a real epsilon satisfying

```text
16^j*E_N=z-epsilon,  0<epsilon<2^(-s/4).                 (DS)
```

At v=0 the bound improves to2^(-s/2). Thus the fractional part is1-epsilon,
not epsilon; the estimate concerns circular distance to an integer. The h-range
is nonempty for s>=128, and can be empty at smaller s. Its blocks are disjoint,
each has floor(s/16)+1 shifts, and their maximum shift is asymptotic to
s^2/(16*log_2(s)). This extends the ordinary O(s) uncorrected comparison at
selected times, not throughout a continuous window or beyond the earlier
O(N) absolute horizon for corrected rational prefixes.

### Uniform remainder bound and integer cancellation

The positive measure already displayed above has an exponential moment bounded by

```text
integral exp(u) dmu(u)
 <=(15/1024)*exp(7/4)/(1-exp(1)/16)
 <(15/1024)*9/(1-3/16)=135/832<1.
```

Here u<=r+7/4 in its r-th summand, integral w=15, exp(1)<3 and exp(7/4)<9.
Positivity justifies the geometric estimate and proves integrability. Since
u^K<=K!*exp(u), every moment satisfies mu_K<K!. Also
`((K+1)+K*x)/(1+x)^2<=K+1` for x>=0: the numerator of the difference is
`(K+2)*x+(K+1)*x^2`. The finite remainder identity therefore gives, for
every finite K>=0 and N>0,

```text
0<d_K(N)<(K+1)!/N^(K+2).
```

No convergence of the infinite asymptotic series is used. Write
a_l=B_l/8^(l+2), B_l an integer. For K>=1,

```text
(8N)^(K+1)*R_K(N)=sum_(l<K)B_l*(8N)^(K-l-1) is integral.
```

Take K=4h-1, which is odd. Then16^[h(s+3)]=(8N)^(K+1), so

```text
16^[h(s+3)]*E_N=integer-delta,
0<delta<8^(4h)*(4h)!/2^s <=(32h)^(4h)/2^s.
```

The permitted h and s>=32 imply h<=s and
`4h*log_2(32h)<=8h*log_2(s+2)<=s/2`. Hence delta<2^(-s/2).
Multiplying by16^v preserves integrality and gives
`epsilon=16^v*delta<2^(4v-s/2)<=2^(-s/4)`, proving (DS).
For nonvacuity, log_2(130)<8 and s/16-log_2(s+2) is increasing for s>=128.

### Exact target-placement obligation

The actual split, including the original initialization, yields

```text
16^(N+j)*pi-16^j*S_N=z-epsilon,
S_(N+j)-16^j*S_N=z-epsilon-E_(N+j).
```

The measure's mass1/64 gives0<E_(N+j)<=1/(64*N^2). Thus with
`e_s=2^(-s/4)+1/(64*2^(2s))`, any selected j satisfying

```text
fract(16^j*S_N) in (a+e_s,b),  0<=a<b<=1,
```

gives bbpRecurrence(N+j+1) in(a,b), with no wrap. Taking s arbitrarily large
would also ensure N+j>=M for any prescribed orbit threshold M. The checked
weaker B3 estimate can replace the stronger paper mass bound and still tends
to zero. **The selected-time target hits themselves remain unproved.**
The estimate supplies no normality, disjunctivity or V conclusion, and these
restricted hits are not asserted to follow from V either.

The original exact grid anchors N=(17^k-1)/8 coincide with2^s only at k=s=1:
odd k>1 leaves an odd factor in(17^k-1)/16; even k would force two powers of
two differing by2 around17^(k/2)>=17. This does not exclude extending that
grid argument to nearby anchors. Independently, complete-period coverage has
no bound placing a hit in these blocks: the archived denominator estimate
and q_N dividing16^T-1 give T=Omega(N), whereas their maximum shift is o(N).
That is a period comparison, not a lower bound on actual first-hit times.

### Compatible fine grids at nearby dyadic anchors

The original anchor formulas differ, but the grid argument extends to a nearby
dyadic anchor. This separate paper extension is independently reviewed. Fix
d>0 and choose arbitrarily large r>1 with
`r=1 mod bbpCoverLcm(d+1)`. Set k=r+d and Q=17^k. Let8N be the least power
of two greater than Q, so

```text
N=2^s, Q<8N<2Q, s=ceil(k*log_2(17))-3.
```

The existing admissible-exponent theorem gives unbounded r; hence s is
unbounded and can exceed128 and any prescribed threshold. The new denominator
argument uses only Q<=8N<2Q. Since Q=1 mod8 and8N is a multiple of8,

```text
8N<=2Q-2, 8N+6<=2Q+4<3Q.
```

Of the positive multiples of Q in this range, Q occurs exactly once among
the four actual pole families, at8n0+1 with n0=(Q-1)/8. The other possible
multiple2Q has residue2 modulo8, so none of the families1,4,5,6 contains it.
After multiplying S_N by Q, every other pole term is divisible by17 in the
17-localization. The exceptional term contributes4*16^(N-n0), nonzero modulo17.
Therefore

```text
v_17(S_N)=-k, v_17(q_N)=k,
q_N=17^(r+d)*M, gcd(M,34)=1.
```

The last assertion also uses the checked all-N odd-denominator theorem.
For every prime p dividing q_N, the checked cutoff gives
`p<=8N+5<=2Q+3<17^(r+(d+1))+5`. The existing
`bbpCover_prime_factorization_le`, at depth d+1 and the chosen congruence,
gives v_17(p-1)<=r-1. These are precisely the hypotheses of
`PrimeGrid17.rationalGrid17` at grid depth d. Its generic interface requires
no terminal-anchor equality. Every unit numerator modulo q_N therefore has
the full17^(-d) translated grid in its hexadecimal orbit. The actual reduced
numerator is a unit, so `RationalHexOrbit.rational_period_grid_contract` also
gives positive period and strict half-open interval discrepancy<17^(-d).

Thus for every fixed d there are arbitrarily large actual dyadic anchors
with both the fine complete-period grid and (DS). **Anchor compatibility is
established; target-time intersection remains open.** The constructed
principal-unit traversal has step at least2*17^(r-1), eventually larger than
the selected block range for fixed d. This limits that traversal argument;
it does not rule out earlier actual target hits.

The failed direct-clearing question explains the change of anchor. For
N=2^s*m with m odd, put `P_K(N)=sum_(l<K)B_l*(8N)^(K-l-1)`, which is odd.
Once4j>=(s+3)(K+1),
`16^j*R_K(N)=2^[4j-(s+3)(K+1)]*P_K(N)/m^(K+1)`.
It is integral exactly when m^(K+1) divides P_K(N), implying m divides
B_(K-1). Before that threshold, its dyadic denominator cannot clear either.
Moving forward while preserving the high17 pole permits m=1 and avoids this
extra divisibility obligation. This is an exact-clearing condition, not an
obstruction to other small circular residues.

Frozen extension `/tmp/pi-m4-dyadic-grid-compatibility-20261128-0622/report-v1.md`,
hash `57134a94c5a024ba5d6608fd534980f43e0077d19e8d0da643931c466d334ef6`,
passed separate review with no D/I/Q items. Parent checker e79413 passed
130,816 abstract cutoff pairs and288 rational identities using synthetic
coefficients, with no actual prefix/denominator computation. The existing
generic Lean theorems are checked; the new arithmetic bridge is formalized
below. The full comparison formalization is described after the analytic core.

### Lean formalization of the nearby dyadic grid

[DyadicGrid.lean](../PiDisjunctivity/BBP/DyadicGrid.lean) implements the reviewed
arithmetic component in eleven public theorems. The valuation theorem retains
both bounds17^k<=8N<2*17^k and proves the actual prefix's17-adic valuation is-k.
Its denominator multiplicity and decomposition are derived, not assumed.
The grid and strict discrepancy theorems retain r>1, d>0 and the enlarged
cover congruence at d+1; they use the actual reduced numerator throughout.

`exists_dyadic_nearby_anchor` discharges the power-of-two bracket.
`bbpNearby_exists_dyadic_anchor` supplies s>B for every prescribed B,
together with an admissible r and both inequalities. The ensuing grid,
discrepancy and word theorems use that same actual prefix at2^s. In particular,
`bbpNearby_arbitrarily_large_dyadic_words` states that for each fixed length w
and bound B, some s>B has every length-w word with a start below its positive
complete rational period. Words may cross the period boundary. This asserts
neither all lengths for one fixed rational prefix nor a word in pi.

The unchanged candidate imports only the existing denominator-grid module and
Mathlib. No new definition, parameter-selected numerator, visitation premise
or axiom is introduced. Root export, eleven complete-type audits, eleven
exact axiom guards and six explicit boundary consumers are in
[Test.lean](../Test.lean). They exercise zero and full-grid translations,
the first and last grid cells, the empty word and a symbolic all15 word.
All axiom lists are exactly propext, Classical.choice and Quot.sound.

The parent root-only probe, full build, Test audit and native diagnostics
passed. The worker packet is
`/tmp/pi-m4-nearby-anchor-lean-20261128-0632/`; its candidate hash is
`8917e301b35c7d90e4a96367ce9a2f6c368365f3a059c2a7475ed51d31fc32cc`.
Independent production review is complete. This formalization verifies
the arithmetic/complete-period half of the compatible-anchor result. The
full modular-shadow estimate is implemented in the comparison component below.
The selected target-time intersection remains unproved; V/M4 is open.

Early prior-work searches found a related radix-cancellation mechanism in
Borwein--Borwein--Dilcher, [*Pi, Euler Numbers, and Asymptotic Expansions*](https://www.cecm.sfu.ca/~pborwein/PAPERS/P45.pdf).
Borwein--Choi--Pigulla's [*Continued Fractions of Tails of Hypergeometric Series*](https://carmamaths.org/resources/jon/cftail.pdf),
Theorem1 and pp1--2, restates the Gregory-tail Euler expansion and explains
digit agreement at decimal-power truncations. These are contextual analogues,
not imported proof inputs. Bounded public Lean searches found no exact candidate;
no absence, originality or external proof audit is claimed.

Frozen report `/tmp/pi-m4-modular-shadow-20261128-0609/report-v1.md`, SHA-256
`99e7056e00299d572eb4f91fdd62c30bb16e2b8c0acc7c683a47093222f54a89`,
was independently reviewed with no D/I/Q items. The parent reran check-v1.py,
hash `270009360e8b52664fc0d40a3d234f56a9636fa52aaafb81940499741793f44a`:
exit0,32 remainder identities,32 moment/coefficient checks and797 parameter
bounds. These are finite symbolic diagnostics, not actual-state or digit
observations and not a proof of the universal result. Full review evidence is
in the [continuation record](agy-reports/m4-continuation-review.md).

### Lean formalization of the actual tail expansion

[TailAsymptotics.lean](../PiDisjunctivity/BBP/TailAsymptotics.lean) proves the
analytic core in `PiDisjunctivity.BBPAsymptotics`. Its concrete `stieltjesTerm`
is the weighted sum of the three fixed interval integrals above; `moment`,
`coefficient` and `correction` are their actual moments, signed coefficients
and first K inverse-power terms. They are exposed definitions, not parameters
standing for assumed estimates.

The nineteen public theorems include strict coefficient/tail positivity,
`bbpTail N <= 1/(8*N+9)^2` including N=0, the actual tail's convergent integral
sum, and a finite integer recurrence for the numerator moments. The recurrence
comes from convolution with D(X)=4-4X+2X^3-X^4 and telescoping geometric sums;
D(1)=1 gives integer moments by strong induction. Polynomial integration
identifies the actual coefficient and proves, for every k,

```text
coefficient k = B/8^(k+2) for some integer B,
0 < moment k < k!.
```

The moment bound uses the summable majorant
`k!*(135/1024)*(3/16)^r`, with sum `k!*135/832 < k!`.
The finite kernel identity, positivity and checked interval integrability give
the exact actual-tail conclusion for every natural K and every N>0:

```text
0 < (-1)^K*(bbpTail N - correction K N) < (K+1)!/N^(K+2).
```

K=0 is included. No condition u/N<1, infinite asymptotic-series convergence,
fixed-order limit or visitation premise is used. Coefficient integrality,
moment convergence and remainder estimates are proved from the actual BBP
coefficients. Exact numerator oddness is not part of this formalization.

The root export and [Test.lean](../Test.lean) check nineteen complete theorem
types, nineteen guarded axiom lists, thirteen explicit theorem consumers and
three exposed definition bodies. All axiom sets are exactly propext,
Classical.choice and Quot.sound. The N=0 tail, k=0/1 moments and coefficients,
N=1 with K=0/1, and finite inverse-square identity at x=2 are exercised.
Twenty-six internal proof helpers remain private. The worker packet
`/tmp/pi-m4-shadow-core-20261128T0703Z/` is immutable; production changes
rename its namespace, restrict helper visibility, move audits out of the
library and satisfy enabled linters without changing the mathematics.

Root-interface and full production checks passed; independent code review
is complete with no D/I/Q items. The following component consumes this core
to check integer clearing and the logarithmic estimates proving (DS).
Selected-time target hits and V remain open.

### Lean formalization of the full comparison

[DyadicTailShadow.lean](../PiDisjunctivity/BBP/DyadicTailShadow.lean) proves
finite integer clearing, signed cancellation at every dyadic anchor, the
stronger v=0 bound2^(-s/2), and the full original (DS) bound2^(-s/4).
Its h limit is the natural floor of the real logarithmic expression; v<=s/16
uses natural division. Negative error exponents are real powers. Three
numerical helpers remain private. The general nonvacuity theorem proves
that h=1 is admissible for every s>=128, and its first-block consumer applies
the full shadow result at j=s+3+v. Six public theorems have exact root audits.

[DyadicComparison.lean](../PiDisjunctivity/BBP/DyadicComparison.lean) imports
this result and the checked grid component. Its theorem
`arbitrarily_large_dyadic_grid_shadows` chooses one nearby anchor above
max(B,127). That single s>B, s>=128 carries a positive actual rational period,
every depth-d grid translate at a time below that period, strict complete-period
discrepancy, and the original bound at every admissible h,v. It does not combine
different existential anchors or identify a grid time with a shadow time.

The exposed numerical definition `dyadicShadowError s` is exactly
`2^(-s/4)+1/(64*(2^s)^2)`. The second theorem,
`dyadic_frozen_prefix_hit_transfer`, retains s>=32, every h/v bound,
j=h(s+3)+v,0<=a<b<=1, and the explicit hypothesis

```text
fract(16^j*(bbpPartialSumRat (2^s):real)) in (a+dyadicShadowError s,b).
```

It concludes membership of the original bbpRecurrence(2^s+j+1) in(a,b).
The proof derives the signed prefix identity from the actual pi/prefix/tail
split, bounds the later positive tail, and removes the integer only after
the interior margin rules out wrap. It proves no instance of that hit premise.

Both modules pass the full build, root probes and Test audits. Separate
production review is complete and found no blocking defect. The eight public
theorems have complete types and guarded allowed-three axiom lists in
[Test.lean](../Test.lean).
Nine explicit theorem consumers cover empty correction, smallest pre-log s,
nonempty s=128/h=1 blocks including v=8, a common grid/discrepancy/shadow
witness, and conditional target transfer including endpoint target(0,1).
One additional check unfolds the numerical error. No actual state is evaluated.

The immutable v3, v3a and v4 packets are in the0733 integration evidence.
The full compatibility and finite transfer statements are now implemented;
the missing selected-time visits are still missing mathematics. Neither
complete periods nor modular error bounds imply V/M4 on their own.

### Prior work and originality of the compatibility statement

The exact common-anchor statement was developed in this session. A targeted
literature and public-Lean search found no earlier exact statement or stronger
result shown to imply it. **Originality remains unestablished.** Neither the
kernel checks nor agent review settles priority, and the ingredients have
substantial precedents.

Chen and Zhang, [*Error estimates of BBP- and Ramanujan-type series*](https://fs.unm.edu/ScientiaMagna17no1.pdf),
Scientia Magna 17(1) (2022), pp.22–35, Theorem 2.1 on p.24 already gives the
actual inclusive BBP tail expansion with the same coefficients, including
`1/64,-23/512,415/4096`, and an all-order recurrence. Theorem 2.2 on p.25
gives finite strict lower/upper bounds. The expansion is therefore prior work.
The inspected BBP section does not supply the present uniform growing-order
factorial bound, modular block theorem, 17-adic grid or their common anchor.
A fixed-order asymptotic does not by itself justify growing-order estimates.

The public repository `eldernos/MathematicsResearch`, inspected at commit
`062e66cfa698de194f8276a67e43133c560ced4f` dated 2026-11-26, contains related
[corrected-shadow bounds](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/BBPShadow.lean)
and [large-prime denominator survival](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/BBPDenominator.lean).
The former adds rational finite-difference corrections to the actual prefix;
the latter does not establish high fixed-17-power period coverage. Both files
last changed at `8bf9f042706fa1d928dc88114460b2ee35098002`, dated 2026-11-24.
Their complete signatures and proofs were inspected, without rebuilding or
replaying axiom audits. No identity is inferred from the repository handle.
No equivalent conjunction was located in the inspected public Lean sources.

Borwein–Borwein–Dilcher's [Gregory-tail expansion](https://www.cecm.sfu.ca/~pborwein/PAPERS/P45.pdf)
(1989), Theorem 1, is a precedent for integer asymptotic coefficients and
separated radix-aligned digit agreement. Stoneham's
[Wallis-product approximants](https://matwbn.icm.edu.pl/ksiazki/aa/aa42/aa4233.pdf)
(1983), Theorem 5 on p.276 and discussion on p.277, provide a rational-period
distribution precedent and explicitly retain the stable-window placement
problem. Neither inspected result states the present BBP conjunction.

The search inspected these primary pages and the closest public theorem
contracts, not all indexed code, unpublished work or every equivalent proof.
Its detailed comparison is `/tmp/pi-compatibility-originality-20261128-0805/report.md`,
hash `7f161bc00bd2c922811aadecd1cf2dbbf786dfa8e58db6ac46f4cf71b236e243`.
The defensible description is: developed here; exact combination not found
in this targeted search; originality and first-formalization priority unknown.

### Both resources alone do not supply selected target hits

The existing [13-pole comparison forcing F](m4-rational-forcing.md) retains
the original shadow blocks (DS) and arbitrarily fine complete-period grids
at the same nearby dyadic anchors, while every selected frozen-prefix phase
misses (3/4,7/8). This independently reviewed paper result refutes an inference
from those two resources alone. Its constant is C=32/21; pi's irrationality
excludes this model. It does not refute the actual-A statement, a rational-or-dense
dichotomy, or the resources together with additional actual-BBP arithmetic.

Keep the original F, seed zero and inclusive prefix
`W_N=sum_(n<=N)16^(N-n)*F(n)`. Its tail is
`E_F(N)=16^N*C-W_N`. No recurrence or prefix values are sampled below.

Write F(n)=sum c_r/(8n+r), with the coefficients in the linked owner, and
let w(t)=sum_(r<=t)c_r on [1,15], zero elsewhere. The fourteen unit-interval
values of 16w are

```text
24,32,36,44,14,16,15,15,21,13,9,1,1,-1.
```

Thus individual layers are signed. Define the finite signed measure by
`integral f dmu_F=(1/64)sum_(r>=0)16^(-r-1) integral_1^15 w(t)f(r+1+t/8)dt`.
Collect overlapping layers at u=R+1+t/8, 1<=t<9. The initial layer is positive;
for R>=1 the density is `(1/8)*16^(-R-1)*(w(t)+16w(t+8))`.
The eight values of 16 times the bracket are

```text
360,240,180,60,30,0,15,15.
```

Consequently the assembled measure is positive, nonzero, supported in
[9/8,infinity), and has mass1/64. The total variation integral of w is121/8,
so its exponential moment is at most
`(121/8192)*exp(23/8)/(1-exp(1)/16)<3267/6656<1`.
Absolute convergence justifies the representation
`E_F(N)=integral (N+u)^(-2)dmu_F` and its moments. The finite signed remainder
therefore has exactly the same strict bound
`0<d_K(N)<(K+1)!/N^(K+2)` for every finite K and N>0.

All-order integer clearing also holds. In the archived
[Borel formula](m4-transforms-and-periods.md), set H_F=8B_F,
`D(x)=(2-x^2)(x^2-2x+2)` and
`L0=(2-x^2)'/(2-x^2)-(x^2-2x+2)'/(x^2-2x+2)`. Then

```text
32H_F=4x^9(1-x^4)-x^9(1-x^8)L0 in Z[x,D(x)^(-1)], D(1)=1.
```

Every Taylor coefficient of 32H_F(1+y) is integral. The ordinary derivatives
of H_F at1 through order7 are
`0,-1,-27,-546,-9966,-176250,-3150810,-58837590`, all integers.
For every order i>=8,32 divides i!, proving integrality at all higher orders.
The integer Stirling change of basis proves every Euler derivative integral.
Hence the actual coefficients of this model satisfy
`a_l=(-1)^(l+1)*[(x*d/dx)^(l+1)H_F](1)/8^(l+2)` with integer numerator.
No oddness is asserted. Taking K=4h-1 repeats the finite remainder argument
above and gives precisely (DS), with its original h,v ranges and error bound.

Odd prefix denominators follow from the universal rational identity

```text
F(n)=(96n^2+260n+157)/[(8n+1)(8n+7)(8n+15)]
     -3(4n+5)/[(8n+5)(8n+9)] +1/[(4n+1)(4n+5)]
     +2/[(8n+3)(8n+11)]
     +(5n^2+12n+6)/[(2n+1)(2n+3)(4n+3)(4n+7)].
```

Every denominator prime is at most8N+15. At the same anchors
Q=17^(r+d)<8N<2Q, N=2^s, the Q-pole pair contributes
`(15/2)*16^(N-n0)` to QW_N, where n0=(Q-1)/8. The possible2Q pair is at
n2=(Q-1)/4 and n2-1. Both N and n2 are even and N<=n2, so either neither
term or both terms are included. In the latter case their contribution is
`(-15/4)*16^(N-n2)`. All other terms vanish modulo17. The exponents are even,
so QW_N is15/2 or15/4 modulo17, both nonzero. Thus its odd reduced denominator
has exact17-valuation r+d. The cutoff
`8N+15<2Q+15<=17Q+5` fits the existing depth-(d+1) Euler cover.
The generic grid theorem applies to this model's actual reduced numerator
and coprime complement, giving all fixed depths at arbitrarily large anchors.

Nevertheless, (DS) gives the exact sign

```text
fract(16^j*W_N)=fract(16^(N+j)*C+epsilon).
```

The rational part has one of the three phases2/21,8/21,11/21. For s>=64,
adding epsilon<2^(-s/4) leaves it below3/4 without wrap. Every selected time
therefore misses (3/4,7/8), despite fine complete-period grids. The original
recurrence consumer still has index N+j+1. F differs from A in its pole
coefficients, complex residues, exact coefficient parity and rational constant.
The next actual-phase argument must use an additional distinguishing input;
this comparison does not identify a sufficient one. V/M4 remains open.

Frozen report `/tmp/pi-m4-combined-resource-test-20261128-0645/report-v1.md`,
hash `c5be0b1372c287d7189d1df6de96487213863a7c2020fff024ec5c79dc6592f0`,
and its symbolic checker were independently reviewed with no D/I/Q items.
The parent rerun passed: density tables, universal rational identity, finite
all-order integrality certificate and noncancelling pole coefficients.
These checks are not actual-state observations or universal analytic proofs.
No Lean theorem or originality claim is made for this comparison. The existing
source map suffices for this extension of the same recorded model.

### Translated tail comparisons before the blocks

The actual odd coefficient numerators give a further paper result, separately
reviewed. It supplies a fine grid of tail corrections, while retaining the
dependence on the actual prefix's integer branch. It is not a target-hit or
Lean result. Use the actual B_l from the exact coefficient formula above.
For s>=32, N=2^s, 1<=h<=H_s, put K=4h-1, J=h(s+3), and

```text
I_(h,s)=(8N)^(4h)*R_(4h-1)(N)
       =sum_(q=0)^(4h-2) B_(4h-2-q)*2^(q(s+3)).
16^J*E_N=I_(h,s)-delta, 0<delta<2^(-s/2).
```

For fixed t>=1 with J>=t, let Q=16^t, j=J-t and r be the least residue
of I_(h,s) modulo Q. Every lower term with q(s+3)<4t must be retained:

```text
r=[sum_(q=0)^min(4h-2,floor((4t-1)/(s+3)))
     B_(4h-2-q)*2^(q(s+3))] mod Q.
```

Oddness makes r nonzero and `fract(16^j*E_N)=r/Q-delta/Q`, without wrap.
If s+3>=4t, this simplifies to r=B_(4h-2) mod Q. For every fixed t and
satisfying also H_s>=t+16^(t-1), its exact image over all admissible h is

```text
{415 mod16^t} union {r:0<=r<16^t and r=7 mod16}.         (PB)
```

The main set has mesh16^(-(t-1)); the h=1 extra point is disjoint. These
conditions hold at every sufficiently large dyadic anchor, including along
the compatible-anchor family. This is a grid of the tail corrections at
different times, not a freely chosen translation of one prefix phase.

Here is the all-order argument behind (PB). Write
`H(1+y)=sum u_i*y^i`, where H=x^9(1-x)/D and D(1)=1; all u_i are integers.
Let c(t) be the least positive integer with16^t dividing c(t)!, and set
`w_j=sum_(j<=i<c(t))(-1)^(i-j)*choose(i,j)*u_i`. The Euler/Stirling identity
gives `B_(4h-2)=-sum_(j<c(t))w_j*j^(4h-1) mod16^t`. This reduction is
universal in h: derivatives above the factorial threshold vanish modulo16^t.
For h>=t+1 the even j terms vanish. For odd j, expand
`j^(4h-1)=j^(-1)*(1+16*((j^4-1)/16))^h` modulo16^t to obtain

```text
B_(4h-2)=P_t(h) mod16^t,
P_t(h)=sum_(a=0)^(t-1)16^a*C_(a,t)*choose(h,a).
```

The finite Taylor certificates give B_2=415, every h>=2 giving7 modulo16,
and `P_2(h)=39+80h mod256` for h>=3. Comparing at two consecutive large h
proves C_(0,t)=39 modulo256 and C_(1,t)=5 modulo16 for every t>=2.
Thus P_t(h)=7+16*f_t(h), with odd linear coefficient in f_t and higher terms
`16^(a-1)*C_(a,t)*choose(h,a)`. Vandermonde and
`j*choose(2^k,j)=2^k*choose(2^k-1,j-1)` bound each higher-term difference
at h+2^k by valuation at least `4(a-1)+k-v_2(j)>=k+3`.
Consequently `f_t(h+2^k)-f_t(h)=2^k mod2^(k+1)`. Binary lifting proves
periodicity and bijectivity modulo every relevant power of2. The consecutive
values h=t+1,...,t+16^(t-1) supply the main set in (PB); all earlier h>=2
add no new mod16 class. The case t=1 is the constant7 calculation.

The exact consumer uses `Z_h=fract(16^j*S_N+r/Q)` and
`eta=2^(-s/2)/Q+1/(64*N^2)`. A hit Z_h in(a+eta,b), with0<=a<b<=1,
gives bbpRecurrence(N+j+1) in(a,b). But writing
`16^J*S_N=U_h+phi_h`, with U_h its floor and0<=phi_h<1, gives

```text
Z_h=(beta_h+phi_h)/Q,
beta_h=(U_h+r_h) mod Q.
```

The proved permutation controls r_h, not beta_h. Changing h also changes
U_h and phi_h along the same actual rational orbit. No estimate controlling
that dependence was obtained. Arbitrarily late interior hits of these corrected
phases for every target remain the explicit missing premise; the grid cannot
replace it. Review Q1 is retained unresolved and blocks V/M4, not this result.

Frozen report `/tmp/pi-m4-preblock-parity-20261128-0712/report-v1.md`, hash
`cb47ad179f9373c41c275819a59fdc6be17cfd43515d2da909f9cbcf2994d26d`,
was independently reviewed with no defects or improvement recommendations.
The symbolic Taylor/Stirling checker passed in caller06f777; inventoryd28567
matched. It checks finite certificates, not actual states or the universal
lifting proof. An initial coefficient-representative checker assertion was
corrected without changing that proof. This refines the existing asymptotic
source map; no new source theorem, originality claim or formalization is added.

A supplemental prior-work check found related p-adic dynamics in Anashin's
[*Ergodic Transformations of the Space of p-adic Integers*](https://arxiv.org/abs/math/0602083)
(2006; abstract inspected), and the pinned Mathlib
[Mahler-basis development](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Padics/MahlerBasis.html).
Local source inspection confirms `mahler`, `mahler_apply` and
`mahler_natCast_eq`, extending binomial coefficients continuously to p-adic
integers. These are contextual connections, not an imported proof of (PB)
or a result controlling the real floor branch. No exhaustive novelty or Lean
absence claim follows from this small search.

### Moving the first block to five times a dyadic anchor

A separately reviewed paper extension moves one accurate block to
`N=5*2^s`, where `s>=32` and `s=5 mod100`. It has no Lean implementation
and does not supply the full original all-h family or a target hit.

The actual first three coefficients and signed finite remainder give

```text
R_3(N)=P(N)/(4096*N^4), P(X)=64X^2-184X+415,
0<R_3(N)-E_N<24/N^5.
P(5*(32+125Y))=625*(2575+20296Y+40000Y^2).
```

Since `2^100=1 mod125`, the exponent progression implies `2^s=32 mod125`.
At `J=s+3`, it follows that `16^J*R_3(N)=P(N)/625` is an integer. Thus
`16^J*E_N=z-delta`, with `0<delta<98304/(3125*2^s)`. For every natural
`v<=floor(s/16)` and `j=s+3+v`, multiplication by `16^v` gives

```text
16^j*E_N=z_v-epsilon, 0<epsilon<32*2^(-3s/4)<=2^(-s/4).
```

The strict inequality uses `98304/3125<32`; the last bound uses `s>=32`.
This is compatible with the rational-clearing obstruction above: `R_3(5X)`
is a Laurent polynomial, whose odd coefficient denominators can cancel upon
evaluation along a subsequence.

The nearby-anchor grid declarations accept arbitrary N. To select a common
anchor here, fix `d>0`, put `L=bbpCoverLcm(d+1)>0` and `s=5+100t`, and set

```text
x_t=(log40+(5+100t)*log2-(d+1)*log17)/(L*log17).
```

The increment `100*log2/(L*log17)` is irrational, since a rational ratio would
equate a positive power of 2 with a positive power of 17. Classical irrational
rotation density supplies arbitrarily late natural t with
`fract(x_t)` in `(0,log2/(L*log17))`. The natural-time assertion follows from
positive near-returns converting dense integer multiples to dense nonnegative
multiples; every tail is a translate of that dense orbit. For large t take
`q=floor(x_t)>0` and `r=1+L*q`. Then
`L*log17*fract(x_t)=log(8N)-(r+d)*log17`, so
`17^(r+d)<8N<2*17^(r+d)`. The existing nearby-grid argument gives arbitrarily
fine complete-period grids at arbitrarily large anchors in this same family.
This density bridge is paper mathematics; the inspected local AddCircle
declaration concerns integer multiples, not an already implemented late
natural-time consumer.

The exact prefix identity remains
`S_(N+j)=16^j*S_N+z_v-epsilon-E_(N+j)`. Consequently the explicit premise
`fract(16^j*S_N)` in `(a+2^(-s/4)+1/(64*N^2),b)`, with `0<=a<b<=1`,
transfers to `bbpRecurrence(N+j+1)` in `(a,b)`. That premise is unproved.
More anchor flexibility supplies neither an improved time scale nor the
required intersection with target-hit times.

Frozen report `/tmp/pi-m4-five-dyadic-anchors-20261128T0803Z/report-v1.md`,
hash `1f2db990324b5cb245bc6824d451d73da2df416ba9b938fc1b95bf70c9c08667`,
was independently reviewed with no D/I/Q findings. Symbolic checker `bb37b9`
passed; it verifies polynomial and constant congruence certificates, not
actual states or the universal analytic/density proof. No novelty claim or
new Lean framework is made. The existing tail/grid source map supplies the
inputs; a bounded Hensel search was motivational, and the explicit certificate
does not require Hensel's lemma.

<a id="normal-prime-power-columns-do-not-supply-a-sum-estimate"></a>

## Normal prime-power columns require a joint estimate

A different use of the same Bailey–Crandall source decomposes the infinite
BBP series rather than freezing one rational prefix. Put
`(r,c_r)=(1,4),(4,-2),(5,-1),(6,-1)`. Every denominator `8n+r` uniquely has
the form `m*17^k`, with `17` not dividing m and `m=r mod 8`. Absolute
convergence permits the exact partition

```text
C_(r,m)=(c_r/m)*sum_(k>=0)17^(-k)*16^(-(m*17^k-r)/8),
pi=sum_r sum_(m>=1, 17 not dividing m, m=r mod8) C_(r,m).
```

Each column is 16-normal by a direct application of Definition 4.1 and
Theorem 4.8 (printed pp.533,535), followed by rational-affine invariance
in Theorem 2.2(7), p.530. For the k>=1 sum choose integer bases b=16,c=17,
denominator exponents n_k=k and numerator exponents m_k=(m*17^k-r)/8;
set m_0=n_0=0 separately as required by the source. Both sequences strictly
increase. For k>=2 the gap is mu_k=2m*17^(k-1), while nu_k=1. With
gamma=3/4 the source's normalized gap grows by 17^(1/4)>1. The k=0 term
is rational and c_r/m is nonzero rational. This avoids an invalid appeal to
integer-base Stoneham normality after an irrational rescaling.

The text and rendered source pages, including the displayed proof of
Theorem 4.8, were inspected. The earlier dependency chain was not fully
audited. This is a paper source application, not a Lean theorem, and it
does not assert normality of any sum of distinct columns.

### An exact cancellation test

Let t_n=1/[(8n+1)(8n+5)] and use the positive forcing

```text
F(n)=16*t_n-t_(n+1)
    =4/(8n+1)-4/(8n+5)-1/[4(8n+9)]+1/[4(8n+13)].
```

Its leading asymptotic is the same 15/(64n^2), but its zero-initialized raw
sum is U_n=(16/5)16^n-t_(n+1). Thus fract(U_n)=1/5-t_(n+1) lies in
(0,1/5) and permanently avoids (1/4,3/4). Its weighted period is 16/5.
It loses the exact A, actual pole classes, A(0), and irrational period;
it is not a counterexample to V or to a rational-or-dense conjecture.

Every individual nonzero 17-power column of these four poles is still
normal. For r=9,13 delete the inadmissible k=0 term when necessary; all
k>=1 exponents remain positive. At paired poles r,r+8 with coefficients
16d,-d, the common terms cancel exactly: the second exponent is one less
than the first. Only the unpaired terms 4 and -4/5 survive. Consequently
individual normality, rational coefficients, absolute convergence, positive
four-pole forcing, zero initialization and the matched leading decay do not
justify a sum transfer. The actual classes lack this particular pairing,
but that alone supplies no theorem controlling their correlations.

### The growing cutoff has a separate quantifier problem

For integer M>=6, let T_M retain in full the actual columns with m<=M.
Set L=floor((M-6)/8)+1. An omitted monomial has 8n+r>M and therefore n>=L.
The sum of absolute pole coefficients at n is at most 8/(8n+1), giving

```text
|pi-T_M| <= [128/(15*(8L+1))]*16^(-L).
```

For a fixed tolerance delta>0 this guarantees 16^n*|pi-T_M|<=delta when

```text
n <= L+log_16(15*delta*(8L+1)/128)
   = M/8+log_16 M+O_delta(1).
```

This is a sufficient window from an upper bound. It is not necessary or
optimal, does not lower-bound the signed omitted sum, and does not exclude
later absolute or modular coincidences. The [fixed-M argument below](#every-fixed-finite-column-sum-is-normal)
now proves normality of T_M at paper level. It does not place a visit before
this cutoff uniformly as M grows. For V, every target and threshold would
need such an early visit with an interior margin absorbing both approximation
error and the actual E_n, retaining the recurrence n+1 versus orbit n offset.
Individual columns, finite sums, and growing-cutoff visits are distinct claims.

The [review record](agy-reports/m4-continuation-review.md#prime-power-column-source-test--2026-11-27-utc)
retains the immutable report, source, exact synthetic checks, parent replay
and independent review. The insertion-valuation test below supplies a
fixed-M consumer. Further work toward V still needs a joint unscaled estimate
at n of order M; the fixed-M limit cannot silently transfer to pi.
V/M4 and the actual odd-carry question remain open.

### The unit test succeeds but the available orbit pieces stay short

Let S_M be the included 17-free cofactors m<=M above, and set

```text
D_M=lcm_(m in S_M) den(c_(m mod8)/m),
B_M(j)=sum_(r in {1,4,5,6}, sf17(8j+r)<=M) c_r/(8j+r),
S_(M,n)=sum_(j<=n)16^(n-j)*B_M(j),  X_(M,n)=D_M*S_(M,n).
```

Here sf17 removes all factors 17. D_M is prime to 17 and each
w_m=D_M*c_r/m is an integral 17-adic unit. For M>=6,n>=2, put
K=floor(log_17(8n+6)). Then the reduced denominator of X_(M,n) is
**exactly 17^K**. After multiplication by 17^K, lower levels vanish modulo
17. The possible top cofactors are 1,4,5,6,9,12,13,14; the time and cutoff
conditions select a nonempty initial segment. Since (17^K-1)/8 is even,
their cumulative residues, after removing the unit D_M*(-1)^n, are
4,12,5,2,11,14,1,12. None vanishes. This proves the proposed unit test
with the actual coefficient vector and zero raw initialization retained.

Nevertheless, through n<=floor((17M-6)/8), D_M*B_M(n) is nonintegral
exactly at n=2,8,10,12 modulo17. At such an index exactly one pole is
17-divisible and its cofactor is included; its unit numerator cannot cancel
against the other integral terms. The gaps are 6,2,2,7. Thus maximal
homogeneous orbit pieces have at most seven terms throughout the sufficient
transfer window, for large M. The unscaled forcing even agrees with actual
A through n<=floor((M-6)/8).

For full interval discrepancy, any J-point sequence has discrepancy at
least 1/J, by shrinking an interval around an atom. Consequently the
triangle estimate D_total<=sum_i(J_i/N)D_(J_i), with all J_i<=7, has its
**right-hand side at least 1/7**. This is no lower bound on actual total
discrepancy. It shows that this partition estimate cannot certify arbitrarily
small discrepancy; it discards the needed correlations between pieces.
The source's square-root-modulus estimate likewise gives no vanishing bound
on bounded-length pieces. Earlier dependencies remain unaudited; the parent
and reviewer inspected Definition 2.1(3), p.529, and the displayed bound p.534.

Clearing denominators also costs interval information. The exact odd-prime
support of D_M is p!=17 with either p=1 mod4,p<=M or p=3 mod4,2p<=M;
its 2-part is exactly two. Higher powers contribute o(M) to its logarithm.
The previously assessed fixed-progression PNT therefore gives

```text
log D_M=3M/4+o(M),
D_M/16^W_M(delta) -> infinity,
W_M(delta)=M/8+log_16 M+O_delta(1).
```

For one fixed 16-normal beta in (0,1), alpha_M=beta/D_M has the same
normal scaled orbit for every M, while all unscaled phases up to W_M tend
uniformly to zero. Each alpha_M is normal, but the numbers vary with M and
lose the actual period and forcing history. This refutes only a uniform
inverse transfer based on the scaled information. It does not give a fixed
avoiding number or a counterexample to V. No order-of-16 lower bound follows
merely from D_M's size.

The k=0 rational prefix can be removed after scaling by shifting past its
largest exponent, between floor((M-6)/8) and floor((M-1)/8). That sufficient
procedure uses order M/8 shifts and leaves only O(log M) in the guaranteed
window; it is not a necessary bound excluding earlier cancellation.
The [review record](agy-reports/m4-continuation-review.md#column-unit-survival-and-profile-rigidity--2026-11-27-utc)
retains the full paper proof and checks. Unit survival is now established at
paper level; the unscaled interval branch and a joint early-visit estimate
remain open. The following argument uses this unit survival to settle the
fixed-M paper claim, while leaving the growing-M gap and Lean frontier intact.

### Every fixed finite column sum is normal

For **every fixed integer M>=6**, T_M is 16-normal. This is a paper proof
using the cited classical results, reviewed by a separate Codex subagent;
no Lean declaration, external human peer review, originality determination
or full source-dependency audit is claimed. It treats the actual signed sum
jointly, without assuming that sums of normal numbers are normal.

Set s_M=|S_M|, z_n=fract(X_(M,n)), and a_K=(17^K-1)/8. The exact conductor
level I_K={a_K,...,a_(K+1)-1} has 2*17^K indices. A nonintegral scaled
insertion occurs precisely at e(m,k)=(m*17^k-r(m))/8 with k>=1; only one
pole can be 17-divisible at any index, so its unit contribution cannot cancel.
Every level starts with the m=1 kick. Also

```text
K(e(m,k))=k+floor(log_17 m),  k>=1.
```

Indeed 8e+6=m*17^k+(6-r(m)), with 0<=6-r(m)<=5<17^k. Each retained
cofactor therefore contributes at most one kick per level. The level, or its
final partial prefix, consists of at most s_M homogeneous pieces. Late k=0
insertions are scaled integers and do not interrupt z. The universal unit
theorem gives a unit numerator A for each piece's orbit modulo q=17^K.

The Bailey--Crandall pure-orbit estimate on p.534 gives, for every J>=1,

```text
D_J({16^j*A/q}) <= C*(sqrt(q)/J+1/sqrt(q))*log^2(q).
```

Constants depend only on bases 16,17. Explicitly, Lemmas 4.3 and 4.5 give
c_1(q)=17 and ord_q(16)=2q/17. For K>=2, the Erdős--Turán cutoff
H=floor(sqrt(q)/2) ensures gcd(hA,q)<=h<q/17. Splitting arbitrary lengths
into full periods and a remainder bounds each exponential sum by
`(sqrt(q)+(17/2)*J/sqrt(q))*(1+log q)`. The source's Theorem 2.2(9) then
allows C=52*C_ET, with C_ET an unevaluated absolute constant. There is no
minimum piece length and no M-dependence in this estimate.

Multiplying by J cancels the 1/J term. Summing at most s_M pieces of total
length at most 2q costs at most C*(s_M+2)*sqrt(q)*log^2(q) per level.
Discarding n<36 and summing the geometric levels gives, for every N>=1,

```text
D_N(z) <= 36/N+C_*(s_M+2)*log^2(8N)/sqrt(N),
C_*=sqrt(8)*52*C_ET/(1-17^(-1/2)).
```

This tends to zero for each fixed M. To recover the actual static period,
absolute convergence gives the real identity

```text
16^n*D_M*T_M=X_(M,n)+R_(M,n),
R_(M,n)=D_M*sum_(j>n)16^(n-j)*B_M(j),
|R_(M,n)|<=8*D_M/[15*(8n+9)] -> 0  (M fixed).
```

Theorem 2.2(10) transfers equidistribution to the scaled static orbit;
Theorem 2.2(5) gives normality of D_M*T_M. Apply Theorem 2.2(7) to that
one fixed number with rational multiplier 1/D_M to obtain normality of T_M.
This does not divide fractional states or choose an inverse branch.
The unscaled driven prefixes fract(S_(M,n)) are also equidistributed by
their vanishing difference R_(M,n)/D_M from the static orbit.

Parameter dependence remains visible. Put W_M^abs=sum_(m in S_M)|c_r|/m,
which is at most 4*(1+log M). Summing absolute tails in the other order gives
`sum_n|R_(M,n)|<=L_M^tail=17*D_M*W_M^abs/240`. For
w_n=fract(16^n*D_M*T_M) and 0<epsilon<1/4, circular interval enlargement,
shrinkage and the number of exceptional errors give

```text
D_N(w)<=D_N(z)+2epsilon+L_M^tail/(N*epsilon).
```

Wrapping arcs are complements of ordinary intervals; endpoint coincidences
are handled by a limiting margin. For N>8L_M^tail the additional error can
be 2*sqrt(2L_M^tail/N). This is a scaled estimate; rational-affine preservation
above supplies only qualitative unscaled normality for each fixed M.

All m=136j+1<=M are included, so ceil(M/136)<=s_M<=M. When N is comparable
to M, the displayed driven bound's right side grows like sqrt(M)*log^2 M.
This is a statement about the bound, not a lower bound on true discrepancy.
The available shadowing window remains M/8+log_16 M+O(1); its short-piece
and inverse-branch obstructions are unchanged. Fixed-M normality cannot
interchange the quantifiers to put a visit inside that growing-M window.

The [review record](agy-reports/m4-continuation-review.md#fixed-finite-column-normality--2026-11-27-utc)
retains the complete proof, source identities and unchanged 103,494-check
structural replay. Source pages 529,530,533,534 were inspected visually;
Korobov/Niederreiter, Erdős--Turán and rational-affine preservation were not
audited through their full proofs. Neither PNT nor the asymptotic for D_M
is needed for this normality proof. Uniform early unscaled visits, V/M4 and
infinitely many odd actual carries remain open.

### Prior work and existing Lean machinery for the fixed-column result

The argument above was developed in this session using established normality
methods. A subsequent targeted search found no exact earlier T_M statement or
Lean specialization; this does not establish originality. The closed gap was
in this project's argument, not a certified open problem in the literature.
Bailey--Crandall supply the classical orbit estimates and transfer results.

Christopher Anderson's [Arithmetic Certificates for Normality and Mathematical Limitations](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/papers/04-arithmetic-certificates-v2/paper.pdf),
v2.0, Theorem 1.1, pp.1--2, gives another qualitative proof once our specific
denominator theorem is supplied. Set x=D_M*T_M, P_n=X_(M,n), b=16, c=17,
L=B=2 and d=3. At scale A=4^k, blocks have length T=2^k and starts
n=u*A+l*T, u=1,2,3 and 0<=l<2^k. After all finitely many k=0 insertions,
each column has at most one insertion in [A,4A), because consecutive insertion
times satisfy e_(j+1)=17*e_j+2r. Discarding the affected blocks costs at most
s_M blocks. On the others the raw rational prefix follows the exact power
orbit, with zero model error. Its reduced denominator satisfies
`(8n+6)/17<Q<=8n+6<32*A<=T^3` for k>=5. Thus denominators grow beyond
every fixed floor while the exceptional proportion tends to zero. The real
tail and integer dilation finish the application, for fixed M only.

The inspected revision contains Lean proof bodies for
[`normal_of_arithmetic_certificate`](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/ArithmeticCertificate.lean#L94),
[`fixed_support_orbit_estimate`](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/SmoothOrbit.lean#L207)
and [`normal_mul_nat_iff`](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/FourierTest.lean#L119).
Its `NormalIn` definition counts every overlapping word through all prefix
lengths. These are generic results, not a located Lean proof about T_M.
External sources and audit guards were read; no external build, transitive
axiom audit, CI verification, import or adaptation was performed. The source's
reported replay is at e4809cf, distinct from the inspected 062e66cf revision.

Anderson's [signed same-prime criterion](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/papers/03-signed-resonance-v1.2/paper.pdf),
Theorem 3, p.3, is close prior work, but the immediate rewrite of our exponents
requires base sqrt(2) and irrational odd-residue weights, outside its integer
base/rational weight hypotheses. His [finite BBP ray argument](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/notes/phase18/summation.md)
instead requires a distinct prime on each ray; all our columns use 17.
[Kano's 1993 Theorem 1](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10356/ojm30_04_15.pdf)
assumes coprime integers a,b>1 and strictly increasing
denominator and radix exponents with growth/nondivisibility conditions; no
direct application to our interlaced insertions was established. These are
comparisons of hypotheses, not impossibility claims about further adaptations.
The [search/review record](agy-reports/m4-continuation-review.md#fixed-column-provenance-and-lean-search--2026-11-27-utc)
retains source identities and bounded-search limits. No formalization date is
assigned to the exact T_M result; the missing early-visit consumer remains the
next mathematical obligation before substantial downstream formalization.

### An actual column pair is not jointly equidistributed

The actual columns need not be jointly equidistributed, even though every
complete fixed truncation T_M above is normal. This is an elementary paper
argument, independently reviewed; no Lean theorem or originality claim follows.
Use the r=1 columns with cofactors1 and9, including their k=0 terms:

```text
a_k=(17^k-1)/8, b_k=(9*17^k-1)/8=a_k+17^k,
C_1=4*sum_(k>=0)17^(-k)*16^(-a_k),
C_9=(4/9)*sum_(k>=0)17^(-k)*16^(-b_k),
X=C_1+9*C_9.
```

For every k>=0, 17^(k+1) divides 16^(17^k)+1. Starting from16+1=17,
raise -1+17^(k+1)u to its seventeenth power: the linear term has factor
17^(k+2), and higher terms have at least17^(2k+2). Thus for
b_K<=n<a_(K+1), the complete paired prefix

```text
P_(K,n)=4*sum_(k=0)^K 16^(n-b_k)*(16^(17^k)+1)/17^k
```

is an integer. The omitted positive tail satisfies

```text
0 < 16^n*X-P_(K,n)
  <=8*16^(n-a_(K+1))*sum_(k>K)17^(-k)
  <=17^(-K)/32 < 1.
```

Consequently all17^K indices in this block have fractional parts in[0,1/16).
At prefix length a_(K+1), their proportion alone tends to8/17, exceeding1/16.
So X is not16-normal. A jointly equidistributed pair (C_1,C_9) would instead
make X equidistributed under the integer map (x,y)->x+9y modulo1: its first-cell
preimage has Haar measure1/16 and boundary of measure zero. That is impossible.

This does not assert nondensity or failure of disjunctivity for X, and it
does not concern the frequencies of pi. The weighted pair differs from T_M;
its proof needs neither individual-column nor fixed-truncation normality.
It rules out full joint equidistribution as a shortcut for these actual
columns. A weaker useful correlation estimate would still need an actual
infinite-sum consumer. The nearby signed cyclotomic criterion cited above is
related prior work; its integer-base statement is not used in this direct
eighth-grid argument. The [review record](agy-reports/m4-continuation-review.md#actual-column-resonance--2026-11-28-utc)
retains the exact sketch and review limits. No actual phase or digit census
was used; the block count is symbolic for every K. V/M4 remains open.

### Column resonance does not supply a small-entropy remainder

For base16 dynamics, let Hlow/Hup be the infimum/supremum of entropy over
all empirical limit measures, normalized by4 bits. They lie in[0,1].
[Bergelson–Downarowicz](https://arxiv.org/html/2506.12929v1), Definitions3.2/4.4,
Propositions4.7,4.9(a,d),4.25 and negation invariance give

```text
Hlow(x+y)>=Hlow(x)-Hup(y), Hup(x+y)<=Hup(x)+Hup(y),
Hlow(q*x)=Hlow(x), Hup(q*x)=Hup(x) for nonzero rational q.
```

Normality means Hlow=Hup=1. Thus normal cores x_j with
Hup(pi-x_j)->0 would prove pi normal. This source consumer retains an
unproved remainder hypothesis; small absolute error does not imply it.
The source proofs retain factor/joining entropy, finite-to-one preservation
and the maximal-entropy characterization; no full transitive audit or Lean
formalization is claimed.

The actual cutoffs cannot satisfy that hypothesis at every M. Write
beta_M=pi-T_M. For each eligible cofactor m>=7, individual-column normality
and beta_(m-1)-beta_m=C_m imply

```text
1<=Hup(beta_(m-1))+Hup(beta_m),
limsup_(M->infinity) Hup(beta_M)>=1/2.
```

This inequality alone excludes convergence to zero along all cutoffs, not a
sparse subsequence. The stronger argument below also excludes sparse cutoffs.
Neither uses an entropy value or normality assertion for pi.

Resonant pairs also require care. Fix r in{1,4,5,6}, and extend
U_l=sum_(k>=0)17^(-k)*16^(-(l*17^k-r)/8) to all positive l congruent to r
mod8, including17-divisible auxiliary indices. Put V_l=U_l+U_(l+8).
For eligible m and rational q_m=16^(-(m-r)/8), exact reindexing gives
U_(17m)=17*(U_m-q_m), whence

```text
sum_(i=0)^(2m-1) (-1)^i*V_(m+8i)=-16*U_m+17*q_m.
```

This finite aggregate is normal by individual-column normality and rational
affine preservation. It is not the actual weighted tail. No individual V_l
entropy/activity estimate is proved, and an aggregate's entropy cannot be
bounded by the largest individual entropy without further hypotheses.

For the actual weights, set m_j=r+8j and w_j=c_r/m_j when17 does not divide
m_j, zero otherwise. The alternating sum alpha_r=sum_j(-1)^j*w_j equals
(16/17)*L_r, where L_r=c_r*integral_0^1 t^(r-1)/(1+t^8)dt: the excluded
indices are17j+2r, with the same parity as j. In particular alpha_4=-2*pi/17.
With d_j=sum_(i>j)(-1)^(i-j-1)*w_i, the tails d_j tend to zero and

```text
sum_j w_j*U_(m_j)=alpha_r*U_r+sum_j d_j*V_(m_j).
```

The bound U_(r+8j)<=(17/16)*16^(-j) justifies the regrouping. For r=4 the
boundary multiplier and every d_j are irrational, outside rational-affine
preservation. Alternatively the zero-boundary coefficient-matching recurrence
p_0=w_0, p_(j-1)+p_j=w_j uniquely gives rational
p_j=(-1)^j*sum_(i<=j)(-1)^i*w_i, with nonzero parity limits +/-alpha_4.
Neither representation supplies an infinite-sum entropy bound. A controlled
grouped remainder remains open; the sparse-cutoff question is resolved below. The
[separate review](agy-reports/m4-continuation-review.md#resonant-column-entropy--2026-11-28-utc)
accepts these paper diagnostics only; V, C_odd and M4 remain incomplete.

### Separated cutoff differences rule out small-entropy remainders

Let integers 0<=A<B admit a prime p>17 with p=1 mod8 and
max(A,B/2)<p<=B. Then the actual difference T_B-T_A is 16-normal at paper
level. This uses the retained Bailey–Crandall orbit estimate and transfers;
all constants may depend on A,B. It does not cover arbitrary close cutoffs
or give an early visit. The following argument supplies the noncancellation
that normality of the two endpoints alone would not establish.

Let S be the eligible cofactors in (A,B], D clear their c_r/m denominators,
and X_n=D*S_n their scaled zero-initialized driven prefix. Hensel lifting
gives lambda in 1+17Z_17 with lambda^8=-16. Its degree over Q is eight:
eta=lambda^2/2 has order eight; s=eta+eta^(-1) satisfies s^2=2, and
lambda/s is a primitive sixteenth root of unity. Thus the four powers
lambda^r for r in{1,4,5,6} are rationally independent.

For every tuple of nonnegative integers h_m, define

```text
L_h=-(D/16)*sum_(m in S)(c_r/m)*(-1)^((m-r)/8)*lambda^r*17^h_m.
```

Its lambda coefficient before multiplication by -D/16 has a unique term
with p-adic valuation -1, at m=p; all others are p-integral since 2p>B.
Hence L_h is nonzero. Also L_h is 17-adically integral.

On I_K={(17^K-1)/8,...,(17^(K+1)-1)/8-1}, let k_m be the latest included
depth and d_m=floor(log_17 m). Once all columns have started,
h_m=K-k_m belongs to {d_m,d_m+1}. There are finitely many such tuples.
The exact identity

```text
16^(-e(m,k))=(-1)^((m-r)/8)*lambda^r*lambda^(-m*17^k)
```

and lambda^(17^t)=1 mod17^(t+1) give
`17^K*16^(-n)*X_n-L_h in 17^(K+1)Z_17` uniformly on I_K.
Indeed, reversing the depth sum gives terms
17^h*lambda^(-m*17^(K-h)); replacing each power by1 has that error,
as does completing the geometric tail. Put C_S=max_h v_17(L_h).
For sufficiently large K the reduced denominator is exactly
q_n=17^(K-v_17(L_h)), so 17^(K-C_S)<=q_n<=17^K.

Every retained column inserts at most once per level. Partitioning a level
or its final partial prefix therefore gives at most |S|+1 homogeneous pieces.
The retained pure-orbit bound gives piece count error
C*(sqrt(q)+J/sqrt(q))*log^2(q). The denominator bounds make the total
O_S(17^(K/2)*K^2); geometric summation gives whole-prefix discrepancy
O_S(log^2(8N+8)/sqrt(N))+O_S(1/N), tending to zero.
The exact static/driven tail is at most 8D/[15*(8n+9)], also tending to zero.
The existing perturbation and rational-affine transfers prove normality of
T_B-T_A, without selecting an inverse fractional-part branch.

The existing [fixed-progression PNT](https://math.mit.edu/~drew/PrimeGapsOberwolfach1.pdf#page=3)
gives theta(B;8,1)-theta(B/2;8,1)~B/8. Thus the prime hypothesis holds for
every fixed A and all sufficiently large B>2A. For ANY fixed real x, set
f(M)=Hup(x-T_M) and L=liminf_M f(M). Entropy subadditivity gives
1<=f(A)+f(B). First taking liminf in B with A fixed yields f(A)>=1-L;
only then taking liminf in A gives

```text
liminf_(M->infinity) Hup(x-T_M)>=1/2.
```

No unbounded cutoff subsequence can therefore provide upper remainder entropy
tending to zero. This closes that proposed normal-core transfer for these
complete cutoffs, for any x, without computing the entropy of pi. Other core
families, grouped-tail estimates and actual visitation remain open. The
[separate paper review](agy-reports/m4-continuation-review.md#separated-cutoff-entropy--2026-11-28-utc)
retains external discrepancy, transfer, entropy and PNT inputs; no full source
proof audit, Lean theorem or originality determination is claimed.

### Actual-weight packets with small upper entropy

Actual unequal weights can also resonate in selected finite packets. Let
M=34t+1, t>=1, L=M^2+4, and

```text
a=(M-2)L, b=(M+2)L, c=ML, d=M(M^2-4).
```

These are distinct odd integers prime to 17, with a<d<c<b<17a.
For chi4(u)=(-1)^((u-1)/2), the identities
1/a+1/b=1/c+1/d and chi4(a)=chi4(b)=-chi4(c)=-chi4(d) give zero signed
reciprocal sum. Thus
`X_M=-(1/2)*sum_(u in {a,b,c,d}) U_(4u)/u`
uses four actual residue-4 column weights, each once.

Put D=lcm(a,b,c,d), Y_M=2D*X_M, and e(u,k)=(u*17^k-1)/2.
After n>=e(b,k), the completed depth-k contribution to 16^n*Y_M is

```text
-16^(n-e(b,k))*F(16^(17^k))/17^k,
F(Z)=sum_u(D/u)*Z^((b-u)/2), F(-1)=0.
```

The integer factor Z+1 and 17^(k+1) dividing 16^(17^k)+1 make this
contribution integral. Since b<17a, the active intervals [e(a,k),e(b,k))
are separated. Outside them every started depth is complete, and the future
tail has circle distance from zero tending to zero. This is convergence in
R/Z: negative tails can have fractional representatives approaching 1.

The active lengths are (b-a)*17^k/2. Summing them and maximizing the ratio
over all initial segments gives asymptotic upper fraction
rho=17(b-a)/(16b)=17/[4(M+2)]. Every empirical limit measure of Y_M has
an atom at the circle's fixed point zero of mass at least 1-rho. Invariance
and entropy affinity, followed by rational-scaling invariance, therefore give

```text
Hup(X_M)<=17/[4(M+2)] -> 0.
```

The entropy source and its retained dependencies are the same as above.
Since the displayed bound is less than one, every packet is nonnormal.
Nevertheless, every fixed packet is disjunctive, as the following separate
paper argument shows without an orbit discrepancy estimate.

For k>=1 put A_k=e(a,k), B_k=e(d,k), P_k=2*17^(k-1) and
W=sum_(u in {a,d,c,b}) D/u. The identity d-a=2*(M-2)^2 gives
B_k-A_k=(M-2)^2*17^k>P_k. All lower depths are complete and integral
before A_k. On A_k<=n<B_k only a has started at depth k, and no higher
depth has started. Therefore, for an integer J_(k,n),

```text
16^n*Y_M=J_(k,n)-(D/a)*16^(n-A_k)/17^k+R_(k,n),
|R_(k,n)|<=16^(n-B_k)*W*sum_(ell>=k)17^(-ell)
          <=W*17^(1-k)/256=:epsilon_k -> 0.
```

Every unstarted term has insertion time at least B_k and depth at least k,
which justifies the bound uniformly on the entire first active interval.
Since 256=1+15*17, its order modulo 17^k is h_k=17^(k-1). Its powers
exhaust the principal units. Thus, for the integer unit v=-D/a, the even
powers at n=A_k+2j, 0<=j<h_k, give exactly the translated circular grid

```text
{fract(v/17^k+j/h_k): 0<=j<h_k}.
```

Given 0<=alpha<beta<=1 and a threshold N, choose k with A_k>=N and
1/h_k+epsilon_k<(beta-alpha)/4. A grid point within 1/h_k of the interval
midpoint, followed by the tail bound, gives a strict visit by Y_M. This also
handles intervals adjacent to zero or one. These scaled visits occur in
[A_k,A_k+P_k).

The existing [rational-affine late-visitation theorem](../PiDisjunctivity/AffineOrbit.lean)
transfers density from Y_M=2D*X_M to X_M. Its topological mechanism retains
all branches: a proper closed forward-invariant orbit closure K has no
interior; if qK were the whole circle, the finite union of translates of K
by the kernel of multiplication by q would cover the circle, contradicting
that each is nowhere dense. Every tail is then dense as well. Negative X_M
causes no problem. This qualitative transfer does not locate X_M's visits
inside the explicitly selected Y_M windows.

These disjunctive packets themselves satisfy
`|X_M|<=17/(8a)*16^(-(a-1)/2)->0`, since
`U_(4u)<=(17/16)*16^(-(u-1)/2)`. Their limit has a nondense orbit.
Thus ordinary real convergence does not transfer even this packet family's
disjunctivity. For pi=X_M+(pi-X_M), the complementary phase is not R_(k,n)
and remains uncontrolled at the same times. The
[separate paper review](agy-reports/m4-continuation-review.md#actual-packet-disjunctivity--2026-11-28-utc)
closes packet density, with no new Lean theorem, originality claim or pi visit.

The whole-tail consumer remains missing. Among eligible residue-4 cofactors,
a zero-charge packet containing 4p, p an odd prime other than 17, cannot
have max/min<2: its p-denominator term would be unique. More generally,
there is no complete partition of the residue-4 cofactor tail into disjoint
finite zero-charge packets with shrinking relative widths. Precisely, the
excluded condition is that for every epsilon>0, all but finitely many packets
P satisfy max(P)/min(P)<=1+epsilon. Here charge is
`sum_(m in P)(-2/m)*(-1)^((m-4)/8)`.

For large cutoff X, after all exceptional packets have completed, unfinished
packets contribute only from [X/(1+epsilon),X]. Disjointness bounds their
absolute harmonic charge by O(log(1+epsilon))+O(1/X); completed charges are
zero. Taking X to infinity and then epsilon to zero would force the entire
tail charge to vanish. Its actual value is -2*pi/17 minus a finite rational
sum, hence nonzero. This argument concerns the stated residue-4 partition.

A residual core is therefore required for that mechanism. No normal residual
or whole-orbit entropy bound for the remaining sum has been supplied. Finite
entropy subadditivity does not pass through arbitrary real limits: even an
absolutely convergent sum of entropy-zero rationals can equal any real number.
The clearing denominators also vary between packets. The
[separate review](agy-reports/m4-continuation-review.md#actual-weight-packet-entropy--2026-11-28-utc)
accepts the finite resource and restricted partition argument at paper level;
no Lean, originality or actual selected-time visitation claim follows.

### Infinite actual cores with fixed prime support

The finite-column restriction can be relaxed while keeping the prime support
fixed. Let P be a finite set of odd primes excluding 17 and containing
{3,5,7,13}. Let S be any subset of eligible cofactors m whose prime divisors
lie in {2} union P, and require

```text
H={1,4,5,6,9,12,13,14} subset S.
```

Then T_S=sum_(m in S) C_m is normal in base 16. The subset may be infinite
or noncomputable. This is a reviewed paper specialization of Anderson's
[arithmetic certificate, Theorems 1.1/1.2](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/papers/04-arithmetic-certificates-v2/paper.pdf),
not a project Lean theorem or an originality claim.

Write r in {1,4,5,6}, c_r=(4,-2,-1,-1), and sf17(a)=a/17^v_17(a).
The actual unscaled coefficients and zero-entry prefixes are

```text
B_S(j)=sum_(r, sf17(8j+r) in S) c_r/(8j+r),
P_n=sum_(j=0..n) 16^(n-j)*B_S(j).
```

Absolute convergence follows by bounding the sum of absolute monomials at j
by 8/(8j+1); it justifies the column regrouping for arbitrary S. In particular,

```text
T_S=sum_(j>=0) 16^(-j)*B_S(j),
|16^n*T_S-P_n| <= 8/[15*(8n+9)] -> 0.
```

Put Q=P union {17}, t=|Q| and c=product_(p in Q) p. Every reduced prefix
denominator has odd support in Q and 2-part dividing 2, since the even
summands reduce to -1/[2*(2j+1)] and -1/[2*(4j+3)]. Therefore

```text
den(P_n) divides 2*product_(p in Q) p^floor(log_p(8n+6)).
```

For n>=2, K=floor(log_17(8n+6)). At the top 17-adic level, m<17, so only
H can occur. The included cofactors form a nonempty initial segment of H.
Lower levels vanish modulo 17 after multiplication by 17^K. As 17^K is
1 modulo 16, the top-level sum is (-1)^n times the existing signed sum
of c_r/m, whose cumulative residues are 4,12,5,2,11,14,1,12. None is zero.
Thus v_17(P_n)=-K and den(P_n)>=17^K>(8n+6)/17, even for infinite S.

Call n an insertion when some sf17(8n+r) lies in S, overcounting possible
coefficient cancellations. The retained integers have support in {2} union Q
and 2-adic exponent at most two. There are at most
`3*product_(p in Q)(1+floor(log_p X))=O_P((log X)^t)`
insertions with 8n+6<=X. This includes the infinitely many possible level-zero
insertions. If n>=1 is not an insertion, P_n=16*P_(n-1), so den(P_n) is odd.

Instantiate the source with b=16, L=B=2 and d=2t+1. At scale k put
A=4^k, T=2^k and m=2^k. For u in {1,2,3}, the sample blocks start at
n=u*A+l*T, 0<=l<m. Exclude the blocks [n,n+T) containing an insertion.
Disjointness gives O_P(k^t)=o(m) excluded blocks. At every remaining start,
y=P_n has odd denominator q, its support divides a power of c, and

```text
P_(n+i)=16^i*P_n for 0<=i<T,
q>8A/17,
q<(32A)^t=32^t*T^(2t)<=T^(2t+1) eventually.
```

Hence every prescribed denominator floor and positive exceptional tolerance
is met eventually, with c,d fixed throughout. The exact model error is zero.
The unscaled tail above and the source's fixed-support orbit estimate complete
the certificate through all prefix lengths; no inverse-scaling branch is used.
The exact [Lean certificate declaration](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/ArithmeticCertificate.lean#L94)
and [fixed-support estimate](https://github.com/eldernos/MathematicsResearch/blob/062e66cfa698de194f8276a67e43133c560ced4f/NormalityChecker/SmoothOrbit.lean#L207)
were inspected as external source contracts. No external library was imported.

The [separate paper review](agy-reports/m4-continuation-review.md#infinite-fixed-support-cores--2026-11-28-utc)
retains the source results without a new external build or transitive axiom
audit. Its PDF was hashed; primary TeX was inspected without a new PDF render.
The inspected revision 062e66cf remains distinct from the source's reported
replay revision e4809cf. The core's tail estimate is not an estimate for
16^n*(pi-T_S). A residual estimate or actual time-selection mechanism is still
missing; growing prime support is outside the proof. C_odd, V and M4 remain open.

### The zero branch and what the scaled projection loses

Keep the definitions above and write D=D_M, u_n=fract(S_(M,n)),
z_n=fract(D*u_n), beta_n=floor(D*u_n), with beta_-1=z_-1=0. The exact
integer recurrence is

```text
h_n=floor(16*z_(n-1)+D*B_M(n)),
u_n=(beta_n+z_n)/D,
beta_n=(16*beta_(n-1)+h_n) mod D
      =(sum_(s=0)^n16^(n-s)*h_s) mod D.
```

It follows by subtracting D times the ordinary unscaled carry. A hit in
(a,b) is exactly `D*a-z_n<beta_n<D*b-z_n`. This is an interface, not an
existence argument. The actual zero condition selects one branch. Since
v_2(D)=1, seed increments j/D nevertheless leave D/2 distinct unscaled
branches at every n>=0 while preserving the entire projected trajectory.

This loss persists even when all projected correlations and cutoff forcing
are retained. Choose j nearest D*(1/5-T_M)/16, delta=j/D and
alpha_M=T_M+16*delta. The changed raw history
V_n=S_(M,n)+16^(n+1)*delta has the same B_M and every projected state z_n.
Its raw initial value is delta, not zero. With E_(M,n)=16^n*T_M-S_(M,n),
subtract the integer K_n=(16^n-1)/5 to obtain

```text
V_n-K_n=1/5+16^n*(alpha_M-1/5)-E_(M,n),
|alpha_M-1/5|<=8/D,  |E_(M,n)|<=8/[15*(8n+9)].
```

The earlier PNT-dependent growth of D implies 16^W_M/D->0 for the sufficient
window W_M=M/8+log_16 M+O(1). For all sufficiently large M and
6<=n<=W_M, the centered representative V_n-K_n lies in (.18,.22), so it
equals fract(V_n) and avoids (1/4,3/4). The raw states themselves are not
close to 1/5. Each fixed alpha_M remains normal by rational translation;
this is arbitrarily long early avoidance as M varies, not permanent avoidance
by one normal number. Actual initialization, period and pi approximation
are lost. Reducing j modulo D requires the matching integer adjustment to K_n.

Scaled-integral insertions cannot simply be discarded while retaining zero.
For a 17-step block n=17k,...,17k+16 with M>=136k+134, let

```text
I(k)=sum_(0<=s<17,r in R,17 does not divide 136k+8s+r)
       16^(16-s)*c_r/(136k+8s+r).
```

These 64 contributions are scaled integers. The four other insertions occur
at s=2r. Deleting only the 64 terms preserves every z_n but changes the
unscaled endpoint by I(k). At k=1, the unique pole with denominator divisible
by 137 is s=0,r=1; all others are below 274. Hence
`v_137(I(1))=-1` and `137*I(1)=4*16^16=103 mod137`.
Thus D*I(1) is integral but nonzero modulo D. This refutes that deletion,
not every possible block cancellation; a nonzero residue is not a visit.

Rounding instead sets I_n=floor(D*B_M(n)), P_-1=0 and
P_n=16*P_(n-1)+I_n. Geometric summation gives

```text
0<=S_(M,n)-P_n/D<(16^(n+1)-1)/(15D).
```

This error tends uniformly to zero through W_M as M grows. Raw P_n/D lies
in the infinite lattice (1/D)Z; its fractional part lies in the D-point grid.
No early visit of that grid trajectory has been proved. For fixed M, after
the finite k=0 and large-magnitude insertions, I_n is -1 at negative-column
insertions and 0 elsewhere, with infinitely many -1 terms. Its forcing I_n/D
therefore does not tend to zero. For the static period
alpha_M^floor=(1/D)*sum_(n>=0)I_n*16^(-n), the scaled orbit eventually lies
in [14/15,1), from its negative 0/1 tail digits. Integer dilation then shows
alpha_M^floor is also nondisjunctive. Separately, its static/driven tail at
e-1 before each late negative insertion e is at most -1/(16D), so the
vanishing-tail transfer fails. Although `0<=T_M-alpha_M^floor<16/(15D)`,
this changes exact forcing and period. It is no counterexample to V.

The [review record](agy-reports/m4-continuation-review.md#integer-branch-and-projection-tests--2026-11-27-utc)
retains the centering correction and grid clarification, preserved inputs and
53,682 structural checks. Those checks compute no actual pi phases or initialized
BBP prefixes. A successful next identity must retain the full integer insertion
and zero anchor and actually force the target-cell inequality early enough.
V/M4 and actual odd-carry infinitude remain open.

### Stronger fixed-prime sources retain the transfer gap

The September 2026 [two-Stoneham-sum paper](https://github.com/CaptainSude/Stoneham-sum-normal/blob/f4d3d1f01d00c57425c684409849053e58e42261/paper/stoneham-two-sum-normality.tex)
claims normality of alpha_(b,c)+alpha_(b,d) for integer b,c,d>=2 and
gcd(b,c)=gcd(b,d)=1, where alpha_(b,c)=sum_(k>=1)1/(c^k*b^(c^k)).
Both coefficients are +1. Its proof uses denominators between n^eta and
n^2, fixed prime support, bounded insertion counts on dyadic windows, and
an orbit-sum estimate for length at least q^(17/36). Its statement does
not cover our signed weights, shifted insertions or growing number of columns.
Normality of a two-sum cannot be iterated by treating the sum as another
Stoneham constant.

The related [localized-logarithm paper](https://github.com/CaptainSude/xi-normality/blob/06961817c7f61181ed9a5c73badb8d908d6ccdcc/paper/localized-logarithm-normality.tex)
claims normality of sum_(m in M_P)1/(m*b^m), with M_P the positive integers
supported on a fixed finite nonempty prime set P, if all primes in P are
coprime to b, or if b=2 and 3 belongs to P. It explicitly retains the
nonuniformity preventing passage to its logarithmic limits. Its finite-prime
extension is paper-only, beyond its claimed formalized {2,3} result.

[Vandehey, Corollary 1.2](https://arxiv.org/html/1606.07911v1), states that
for fixed finite prime support P, integer b>=2, q supported on P,
gcd(a,q)=gcd(b,q)=1, and fixed epsilon>0, there are delta(epsilon)>0 and
C(epsilon,b,P)>0 with

```text
|sum_(j=1)^L e(a*b^j/q)| <= C*q^(-delta)*L*(1+log q),  L>=q^epsilon.
```

The primary statement was inspected, not its full proof. Even with P={17},
bounded pieces fail that length condition as q grows. Varying epsilon or P
requires new uniform estimates. The complete two-sum TeX and the localized
finite-prime argument were read, but neither external Lean development was
built, audited or imported. The source screen rejects these direct transfers;
it does not reject all possible adaptations of their methods.


## Growing-prime projections and the unscaled branch

Changing the auxiliary prime removes the short-piece obstacle for a different,
projected array of the actual prefixes. It still does not locate an unscaled
hit: the same primes, horizons and global multipliers give the same distribution
conclusion for the fixed positive avoiding F. This is an independently reviewed
paper argument using an external subgroup estimate, not a new Lean theorem.

Fix a nonempty set I contained in {1,...,8} and fixed nonzero rational c_r.
Set g(n)=sum_(r in I)c_r/(8n+r), S^g_-1=0 and
S^g_n=16*S^g_(n-1)+g(n). Assume every ordered partial

    B_(j,r)=sum_(k<j,s in I)c_s/[16^k*(8k+s)]
              +sum_(s in I,s<=r)c_s/[16^j*(8j+s)]

is nonzero. This premise is proved below for A and the null D, rather than
assumed for arbitrary forcing. Let p tend through primes with p=1 mod8 and
ord_p(16)>=p^(1/4). Put

    t=(p-1)/8, L=floor((log p)^(1/3)), r0=min I,
    H=(8(L+1)+r0)*t+L+1.

For every sufficiently large such p, choose any positive integer K_p prime
to p with p*K_p*g(n) integral for every 0<=n<H. This is one multiplier
for the entire horizon. Then, for every fixed nonzero integer h, eventually

    abs((1/H)*sum_(n<H)e(h*K_p*S^g_n))
      <= r0*t/H+p^(-gamma)+(L+1)/H.                  (1)

Here gamma>0 is fixed. Therefore these changing projected arrays are
equidistributed as p grows. No conclusion about the unscaled fixed orbit
or its normality is asserted.

### Source input, activation clocks and uniform nonvanishing

[Bourgain–Konyagin, Theorem 2.1](https://www.numdam.org/item/10.1016/S1631-073X(03)00281-4.pdf),
printed p.78, states that for a subgroup G of F_p^* of size at least p^delta,
every nonzero additive character has sum of absolute value at most
`|G|*p^(-gamma)`, with `gamma=exp(-C1/delta^C2)>0` for absolute positive
constants. We use delta=1/4. The primary statement was inspected visually;
its proof chain is not audited or formalized.

The supplemental quadratic-residue law gives
`16^t=2^((p-1)/2)=1 mod p`, so ord_p(16) divides t. A denominator 8n+r
is a multiple of p at exactly

    n=e_(j,r)=(8j+r)*t+j,  8n+r=(8j+r)*p.

For large p, 8H+8<p^2, so all poles before H have j<=L and p-valuation
one. In fact H=e_(L+1,r0). With Z_n=p*K_p*S^g_n integral, the exact
initialized modular recurrence gives `16^(-n)*Z_n=K_p*B_(j,r) mod p`
between each activation and the next. Before the first activation Z_n=0
mod p. Congruences are computed in the p-local rationals.

To ensure a unit seed uniformly through j<=L, choose an integer Q clearing
the coefficients and C=(16/15)*sum_r abs(c_r). Every relevant B has
abs(B)<=C, while Q*16^L*(8L+8)!*B is a nonzero integer. Its absolute
value is at most Q*C*16^L*(8L+8)!<p eventually, since its logarithm is
O(L*log(L+2))=o(log p). The clearing factors are also p-adic units.
Thus all these B are nonzero modulo p. This is a uniform growing-depth
bound, not a substitution into a fixed-depth survival assertion.

Within a block, successive activations have gap (s-r)*t; across a boundary
the gap is (8+r0-rmax)*t+1. Every homogeneous piece is a union of complete
coset cycles of <16>, with at most one extra point per block. There are L+1
such possible extras. The initial zero piece has length r0*t. Applying the
source bound to complete cycles and bounding the remaining points trivially
proves (1). The initial mass r0*t/H tends to zero; it was not discarded.
Weyl's criterion for these finite arrays gives the stated interval counts.

The primes required above exist without an order conjecture. Fixed-progression
PNT, in the form [theta(X;8,1)~X/4](https://math.mit.edu/~drew/PrimeGapsOberwolfach1.pdf#page=3),
gives logarithmic prime mass X/4+o(X) in [X,2X]. Every bad prime there
divides the product of 16^k-1 for 1<=k<=floor((2X)^(1/4)). That product
has logarithm O(sqrt(X)), too small to contain the progression's mass.
This uses no primitive-root conjecture or varying-modulus PNT. The cited
fixed-modulus statement was inspected; no external Lean implementation is used.

### Actual A and one common positive avoiding comparison

For A, the first term of each ordered block is positive and the remaining
terms are negative. Its completed initialized state is positive, so every
ordered partial is positive. Q=1 and C=128/15 suffice above. The activation
gaps are 3t,t,t,3t+1 and H=(8L+9)*t+L+1.

Use the existing [null forcing D=A+Ahat](m4-prime-compression.md#the-actual-null-state-has-denominator-exponent-eight),
whose coefficients at offsets 1,...,7 are (4,-4,-2,-4,-1,-1,1/2), with
prefix U_n. Its proved paper bounds give 0<U_n<1/(16n+18). The partial
after offset 6 is U_n-1/[2*(8n+7)]<0. Adding 1/(8n+6) gives the positive
partial after offset 5; all earlier nonempty partials are larger, and the
completed state U_n is positive. Thus every partial is nonzero. Q=2 and
C=88/5 suffice. The same theorem applies, even though unscaled U_n tends to 0.

The [positive thirteen-pole F](m4-rational-forcing.md#residues-and-exact-avoidance)
retains positivity as well. Define

    t0(n)=1/[(8n+1)*(8n+5)], R(n)=t0(n)/2-D(n)/8,
    F(n)=(15/8)*D(n)+16R(n)-R(n+1), R(0)=2/21.

Its zero-initialized prefix W_n satisfies exactly
`W_n=(15/8)*U_n+16^(n+1)*R(0)-R(n+1)`.
Let J_p be the lcm of the reduced denominators of A(n), D(n), F(n),
R(n+1) for n<H, together with R(0), and take
`K_p=8*J_p/p^(v_p(J_p))`. This is a definition, not an evaluated denominator
census. For large p, all possible p-poles are simple and 8H+15<p^2.
The positive integer K_p is a p-adic unit admissible for A; the integer
15*K_p/8 is admissible for D. Both inputs have r0=1, hence the same H.

Except when R(n+1) has a p-denominator, the rational correction and its
initialized homogeneous term become integers after multiplication by K_p.
Thus `fract(K_p*W_n)=fract((15*K_p/8)*U_n)` outside at most
`7*(floor(H/p)+1)` indices. Indeed all possible poles of R(n+1) are among
8n+9,...,8n+15. Character replacement then gives

    abs((1/H)*sum_(n<H)e(h*K_p*W_n))
      <= t/H+p^(-gamma)+(L+1)/H+14/p+14/H.          (2)

Consequently the same p,H,K_p give projected equidistribution for actual A
and fixed positive F. Yet F's initialized unscaled phases always lie in
(31/350,11/21), avoiding (3/4,7/8). It also retains the previously reviewed
dyadic comparison blocks and complete-period grids. Its rational period
32/21 remains a difference from pi; this does not refute a theorem exploiting
actual irrationality and additional structure.

The test resolves a short-piece obstruction for the projected quantity and
rejects a projected-only visitation consumer. K_p grows with p, and dividing
a fractional part by K_p does not recover its integer branch. No unscaled
visit, mixed-character estimate, new Lean theorem or priority claim follows.
The [review record](agy-reports/m4-continuation-review.md#growing-prime-projection-comparison--2026-11-28-utc)
retains the source and check limits. V/M4 remains open.

## Signed cutoff tails and their full-prefix comparison

For the actual aligned cutoffs M=8L+6, L>=1, put
F_L=16^L*(pi-T_M). The following paper refinement retains both original
periods and zero-initialized prefixes. It introduces no new source theorem,
Lean result or originality claim. Let d be17-periodic with
`d_2=4, d_8=-2, d_10=d_12=-1`, zero elsewhere, and define

```text
Gamma_s=(sum_(j=1)^17 d_(s+j)*16^(-j))/(1-16^(-17)),
C_s=-Gamma_s/8,  c0=349/1800.
```

Then, uniformly for every L>=1,

```text
|F_L-C_(L mod17)/L| <= c0/L^2,
|C_s| >= 59/(480*16^7) > 0       (s=0,...,16).
```

Here is the infinite-tail argument. All poles through index L are retained.
For L<n<=17L+12, the retained sum is exactly
`J(n)=sum_(r in R,17 divides8n+r) c_r/(8n+r)`; afterwards it is a sub-sum
of J(n). Thus F_L is the geometrically weighted sum of A(L+j)-J(L+j), j>=1,
up to error at most `16^(-(16L+12))/(15L)`. Since 0<A(n)<1/n^2, its A-part
is at most1/(15L^2). Replacing each reciprocal in J by1/(8L) costs at most
109/(1800L^2); the remaining geometric error is at most1/(15L^2).
The nonzero d terms have cyclic gaps6,2,2,7. The first dominates the entire
subsequent geometric tail, proving the stated nonzero lower bound. The
137 pole at n=17 is retained in both periods for every L>=17; cancellation
in their difference does not delete its nonzero contribution to either period.

Consequently, for any fixed delta>0, the last n with
`16^n*|pi-T_(8L+6)|<=delta` is `L+log_16 L+O_delta(1)` as L tends to infinity.
This is the actual ordinary absolute-error horizon for this aligned family;
it is not a lower bound for distance to an integer.

A later circular window is possible. Fix s, a=|C_s|, sigma=sign(C_s), and choose
L_k congruent to s modulo17 nearest to a*16^k. Then |L_k-a*16^k|<=17/2.
For sufficiently large k, L_k>=17, set M_k=8L_k+6 and n0=L_k+k. For every j>=0,

```text
|16^(n0+j)*(pi-T_(M_k))-sigma*16^j| <= B_s*16^j/L_k,
B_s=17/2+3*c0/(2a).
```

The center sigma*16^j is an explicit integer. For any fixed0<epsilon<1,
all j from0 to J_k=floor((1-epsilon)log_16 L_k) therefore have circular
error at most B_s*L_k^(-epsilon), tending uniformly to zero. The last index
is L_k+(2-epsilon)log_16 L_k+O_s(1). A sufficiently late cutoff visit to
(a0+2eta,b0-2eta), with4eta<b0-a0, transfers to the actual recurrence target
(a0,b0) once this error and E_n are each below eta. This retains every target
0<=a0<b0<=1, threshold and recurrence offset n+1. No such visit is supplied.

### The simpler actual prefix already reaches this window

The established positive-tail representation gives, for every L>=1,

```text
0<E_L=16^L*pi-S_L <=1/(64L^2),
0<=1/(64L^2)-E_L <=23/(512L^3).
```

Therefore the full rational prefix continued homogeneously shadows pi for
h<=(2-epsilon)log_16 L at every anchor. The rational correction
S_L+1/(64L^2) already extends this to (3-epsilon)log_16 L. Higher fixed-order
corrections were assessed above; more approximation accuracy alone gives no visit.
For the selected L=L_k write r_k=16^k F_L-sigma. The exact comparison is

```text
16^(L+k+j)*T_M + sigma*16^j -16^(k+j)*S_L
  =16^(k+j)*E_L-16^j*r_k.
```

Its absolute value is at most `(3/(128a)+B_s)*16^j/L`. The selected cutoff,
frozen full-prefix, pi and actual driven phases thus have the same circle
limit set along these moving windows. Every fixed margined hit transfers
between them, and averages of any fixed finite trigonometric polynomial
differ by o(1). The entire selected window eventually lies within the simpler
prefix window after arbitrarily slightly reducing epsilon. This selected-window
visitation property is not asserted equivalent to V: V could obtain visits
elsewhere. Fixed-M normality has supplied no new estimate for these early
phases. Suspend further window tuning without a distinct real-phase consumer.

### Selected anchors do not yield a small linear recurrence

The explicit C_s have denominators dividing8q, where q=17112760831,
q divides16^17-1 and q=1 modulo17. For k>=1,
`|C_s|*16^k*(16^34-1)` is a multiple of17. Nearest-class rounding then has
an exactly34-periodic offset. Fixing k=k0+34t, k0>=1, gives
`L_k=alpha*Q^t+b`, with Q=16^34, alpha>0 and rational b.

The actual rational phase `x_t=fract(16^k*S_(L_k))` cannot eventually satisfy
any nontrivial fixed-order linear recurrence
`sum_(i=0)^r a_i(Q^t)*x_(t+i)=0`, with a_i in Q(X) and a_r nonzero.
Indeed clear denominators to integer polynomials A_i. A single cumulative
product of the nonzero leading coefficients A_r(Q^u) clears all subsequent
sequence denominators, so their logarithms are O(t^2). The earlier all-anchor
prime-product argument instead supplies an odd denominator divisor with
logarithm2L_k+o(L_k), of order Q^t. Multiplication by16^k and taking fractional
parts cannot cancel it. The contradiction retains that argument's unformalized
PNT-in-a-fixed-progression input; it also covers fixed rational-function
corrections by the existing denominator bound. Nonlinear, floor-dependent or
growing-order recurrences are not excluded.

The [Bostan–Yurkevich q-holonomic paper](https://arxiv.org/abs/2012.08656)
provides bibliographic context for this recurrence class; no algorithm or
external theorem from it is used in the elementary denominator argument.
The [review record](agy-reports/m4-continuation-review.md) owns the exact proof,
comparison, structural replay and review evidence. None supplies actual odd-carry
infinitude or V; M4 remains open.


### A small-grid occupancy proof does not transfer to the growing columns

The [Strong Hot Spot Theorem](https://www.davidhbailey.com/dhbpapers/dhb-mm-hotspot.pdf)
of Bailey–Misiurewicz gives a different mechanism from complete-period coverage.
Its Stoneham application uses unscaled approximants on a Q-point grid with
Q<=N through time N, point multiplicity at most3, and error less than1/(2n).
The source's Theorem1.1 uses a single constant for every interval and a limsup
over all prefix lengths; Theorem3.5 has its stated liminf/limsup order. Neither
permits replacement by an arbitrary good subsequence. The arithmetic pattern
cited by its application is a source input, not a freshly audited proof chain.

Here is a finite consumer. Let b>=2 be an integer, alpha real,
x_n=fract(b^n*alpha), and let w have
positive length ell, with canonical half-open cell I_w. Fix integers
0<=n0<N, r>=1, k=r*ell and Q>=1. Suppose for n0<=n<N that z_n belongs to
G_Q={a/Q:0<=a<Q}, its circular distance from x_n is at most epsilon>=0,
and no grid point is used more than mu>=1 times. Put L=(b^ell-1)^r. Then

```text
(no x_j in I_w for n0<=j<N+k)
    implies N-n0 <= mu*L*[Q*(b^(-k)+2*epsilon)+2].
```

Each x_n has r aligned blocks different from w, giving L half-open k-digit
cylinders. Their closed epsilon-enlargements contain at most
Q*(b^(-k)+2*epsilon)+2 grid points each, including wrap and endpoint cases.
Summing and applying multiplicity proves the bound. Its strict reversal
certifies a word start in [n0,N+k); it uses one fixed orbit throughout.

For the source's binary Stoneham number, choose rho=1-2^(-ell), r with
rho^r<=1/12, k=r*ell, epsilon=1/(4*2^k), n0=max(B,2*2^k), and
N>=max(12*2^k,4*n0). Its Q<=N and mu=3 give the strict certificate, since
[n0+mu*L*(Q*(2^(-k)+2*epsilon)+2)]/N<=1/4+6*rho^r<=3/4.
Thus this mechanism locates a word beyond any threshold B in the solved
neighbor. No such conclusion is inferred for pi.

For M>=6 and our actual unscaled z_n=fract(S_(M,n)), 0<=n<N, one can take
K=floor(log_17(8N-2)), Q=D_M*17^K. All retained denominators divide Q, and
17^(K+1)>8N-2>=6N gives Q/N>=(6/17)*D_M. Scaling by D_M does not remove
this factor from the unscaled grid; the integer branch must still be retained.
The discrepancy between small and large grids is not merely over-clearing:
for M=8L+6, forcing and initialized raw states agree with actual A and S
through index L. Any origin-based common grid must have denominator divisible
by q_L, whose logarithm is6L+o(L). More generally the least common denominator
of a finite zero-initialized recurrence's states equals that of its forcing,
since each family is an integer linear combination of the other. Fractional
parts preserve reduced denominators. Approximate coarse grids are not excluded.

Put a=log15/log16. Every aligned avoidance cover includes all15^k words
omitting one digit occurring in w. Even granting mu=1, epsilon=0 and n0=0,
the displayed counting bound is at least

```text
Q*(15/16)^k+2*15^k >= Q^a.
```

Split into16^k<=Q and16^k>=Q to prove this. Hence THIS certificate requires
N>Q^a, and therefore N>((6/17)*D_M)^(log15/log(16/15)). Using the existing
PNT-dependent log D_M=3M/4+o(M), the logarithm of its required sample count
is at least[3*log15/(4*log(16/15))]*M+o(M), approximately31.4702M.
This is a cost of the stated upper-bound method, not an actual first-hit bound.

The same problem remains with exact grid counting in the known sufficient
window W_M=M/8+O(log M). Define A_k as the union of length-k half-open
cylinders whose finite words avoid w at every start wholly contained in that
prefix, or the larger aligned cover. It contains15^k disjoint cylinders, so
#(G_Q intersect A_k)>=15^k*floor(Q/16^k). Uniformly for1<=N,k<=W_M,
D_M/16^W_M tends to infinity and

```text
#(G_Q intersect A_k)/N >=(3/17)*D_M*(15/16)^W_M -> infinity.
```

Thus counting the entire unscaled grid with a multiplicity bound cannot
certify a visit in this window, even with zero error. This does not count
actual occupancy or exclude other/later approximation windows. A useful
replacement must control which grid subset the actual initialized sequence
occupies. The [review record](agy-reports/m4-continuation-review.md#finite-occupancy-source-test--2026-11-28-utc)
retains source contracts, exact checks and limits. No Lean declaration,
originality claim or V/M4 conclusion follows.


### Exact rescaling equations require growing polynomial degree

The finite columns have a functional structure different from the actual
coefficient series. Fix M>=6. For r in {1,4,5,6}, with c_r=4,-2,-1,-1, set

```text
F_(r,M)(z)=sum_(0<m<=M,17∤m,m=r mod8) (c_r/m)
              *sum_(k>=0)17^(-k)*z^((m*17^k-r)/8),
R_(r,M)(z)=sum_(0<m<=M,17∤m,m=r mod8) (c_r/m)*z^((m-r)/8),
H_M=sum_r F_(r,M).
```

All exponents are nonnegative integers, and

```text
F_(r,M)(z)=R_(r,M)(z)+(z^(2r)/17)*F_(r,M)(z^17).
```

This retains the signs and k=0 insertions. T_M=H_M(1/16), while the
zero-initialized raw-state series is formally H_M(z)/(1-16z); that formal
identity does not evaluate the raw-state series at its pole. Adjoining the
constant1 gives a five-component system with determinant z^32/17^4. Its
invertible matrix shows that H_M(z^(17^j)), j=0,...,5, lie in one
Q(z)-span of dimension at most five. Hence each H_M has a nonzero polynomial-coefficient
base17 Mahler relation of scalar order at most5. A leading-zero relation can
be separated by exponent residues to obtain the usual nonzero first coefficient.
This structure alone is not a normality theorem.

For fixed M the forcing B_M has O_M(log X) possible nonzero positions through
X and infinitely many nonzeros from the m=1 tower. Its arbitrarily long zero
runs rule out any eventual nonzero polynomial-coefficient recurrence: beyond
the last root of its leading coefficient, a sufficiently long zero run would
propagate forever. Thus H_M is not D-finite. This is a recurrence argument,
not a natural-boundary or digit-language argument.

For the actual H(z)=sum_(n>=0) A(n)z^n, put theta=z*d/dz and
D(n)=(8n+1)(8n+4)(8n+5)(8n+6). Direct expansion gives

```text
D(theta)H=(376+1416z+128z^2)/(1-z)^3.
```

It follows that H is D-finite. It is nonrational: an eventual constant-
coefficient recurrence would make sum_j c_j A(x+j) identically zero, whereas
each nonzero c_j contributes its unique pole at x=-j-1/8. The
[Bell–Coons–Rowland statement of Bézivin's theorem](https://cs.uwaterloo.ca/journals/JIS/VOL16/Bell/bell2.pdf),
definition(2) and Theorem1, then excludes H being k-Mahler for any integer
k>=2. This all-base conclusion retains that external paper input; its full
proof chain was not audited. It says nothing about another representation
of pi as a Mahler value.

For base17 an elementary proof removes that source dependency and supplies a
finite bound. Let P_j(z)=sum_(e=0)^h p_(j,e)z^e, j=0,...,d, with complex
coefficients not all zero and integers d,h>=0. Put R=17^d and s=(d+1)(h+1).
Choose the smallest active j0 and an e with p_(j0,e) nonzero; take rho=e modR.
On n congruent to rho modulo R, the coefficient of the proposed relation for
H, at every integer n>h, is the rational function

```text
G_rho(n)=sum_(j,e':e'=rho mod17^j) p_(j,e')*A((n-e')/17^j).
```

The selected term has a pole at n*=e-17^j0/8, with nonzero residue
p_(j0,e)*17^j0/2. Since17=1 mod8, the four pole types have different
fractional parts. A higher-level term could share this pole only at
e_j=e+(17^j-17^j0)/8. But e_j is not congruent to e modulo17^j, so it is
absent from G_rho. Smaller levels are inactive, and at j0 only the chosen
exponent shares the pole. Thus G_rho is nonzero, excluding every nonzero
base17 relation for H, including ones with initial zero polynomials.

Now suppose the same polynomials give a relation for H_M. Its coefficients
agree with H through L=floor((M-6)/8). A common-denominator numerator of
G_rho has degree at most4s-2, since A has numerator degree2 and denominator
degree4 and at most s summands are present. If L>=h+R(4s+1), the selected residue class
supplies4s+1 distinct zeros in h<n<=L, away from all poles because the A
arguments are positive integers. This contradicts nonzero G_rho. Therefore

```text
L < h+17^d*(4(d+1)(h+1)+1),
h > [L-17^d*(4d+5)]/[1+4*17^d*(d+1)].
```

At fixed scalar order the relation degree must grow at least linearly with
M. This bound is elementary and independent of PNT and Bézivin. It is NOT
a word-location or timing bound, and it does not exclude effective estimates
whose constants depend on the growing degree. Avoidance has not supplied a
functional equation for the actual digit path. The
[review record](agy-reports/m4-continuation-review.md#finite-column-functional-structure--2026-11-28-utc)
retains the exact source, supplement and verification limits. These are paper
results, with no Lean declaration or originality claim; V/M4 remains open.


#### A prior differential zero estimate

[Fischler, section3.1, Theorem5, pp.7–8](https://arxiv.org/pdf/1609.09770)
gives a sharper asymptotic coefficient after an explicit system bridge. Put
G_(r,j)(z)=sum_(n>=0)z^(17^j*n)/(8n+r), for r in {1,4,5,6} and0<=j<=d.
Then

```text
G'_(r,j)=-(r*17^j)/(8z)*G_(r,j)+17^j/[8z*(1-z^(17^j))].
```

Adjoining1 yields a fixed rational differential system of dimension Q=4d+5.
For the remainder R=sum_j P_j(z)H(z^(17^j)), all coordinate coefficients have
degree at most h. The elementary pole proof gives R!=0. The singleton family
of remainders at zero is therefore independent, and R is holomorphic there.
The source permits zero to be a system singularity outside a chosen cut plane.
Rational derivative rows supply an annihilator of order at most Q.

The theorem yields C_d>=0, depending only on this fixed system and {0}, with

```text
ord_0 R <=(4d+5)*(h+1)+C_d,
L+1 <=(4d+5)*(h+1)+C_d  for any relation for H_M.
```

The last step uses coefficient agreement through L, even when h>L. The
constant is uniform in h, M and the coefficient tuple, but is not numerically
specified in the inspected source. The coefficient of h is strictly smaller
than in the explicit elementary bound for d>=1; both are5 at d=0. No
finite-M improvement threshold or uniform estimate in d is established.
This separately assessed prior theorem is a source input, not a new proof of
its dependency chain. Neither estimate gives a digit visit or a timing bound;
the explicit elementary estimate remains available without this input.

### Sparse flat perturbations preserve every dyadic frozen phase

The Sol experiment's first screen strengthens the preceding resource-only
comparison at paper level: adding irrationality and every fixed-order forcing
and tail asymptotic still does not force permitted-shift hits. This is not a
counterexample for the actual BBP forcing or for rational-function forcing.

Use the thirteen-pole F, C=32/21 and inclusive W_M above. Fix k0>=5 and set
n_k=3*2^(k-1), k>=k0. Let g(n_k)=16^(-n_k/8), zero elsewhere, and F*=F-g.
Its constant is C*=C-D, where D=sum_k 16^(-9*n_k/8). These integer exponents
double; the base-16 digits of D have infinitely many ones with unbounded zero
gaps, so C* is irrational. Increasing k0 preserves any prescribed finite
initialized history of F.

At every dyadic N=2^s, all included pulses satisfy n_k<=3N/4 and
N-9*n_k/8>=5N/32. Their contributions to W*_N-W_N are integers. Consequently
W*_N-W_N is integral: all fractional phases at every nonnegative shift,
reduced denominators, periods and complete-period grids are identical.
This universal identity, rather than sampled phase agreement, supplies the
counterexample's anchor information.

Positivity follows from F(n)>=15/[4(8n+1)(8n+5)]: the pulse at n=48 is
smaller than this lower bound, and doubling n squares the pulse while the
lower bound decreases by less than a factor four. Thus F*>0. Its tail is
E_*(M)=E_F(M)-T(M), with T(M)=sum_(n_k>M)16^(M-n_k)g(n_k), so
0<E_*(M)<=E_F(M)<=1/(64M^2) for M>0. Also
T(M)<=16^(-M/8)/(16^(9/8)-1); both perturbations are smaller than every
fixed inverse power. This preserves fixed-order asymptotics, without claiming
preservation of the all-order signed remainder theorem or positive moments.

For the original permitted s,h,v,j, the F shadow proof has spare room:
log_2(32h)<=2log_2(s+2)-1 gives
epsilon_F<16^v*2^(-s/2)/16<=2^(-s/4)/16.
The next pulse after N is at least 3N/2. Using j<=s^2 and
2^(s-1)>=s^2+s+2 for s>=32 gives
16^j*T(N)<2*16^(j-N/2)<2^(-s/4)/16. Therefore
16^j*E_*(N)=z-(epsilon_F+16^j*T(N)) retains the original positive error
less than 2^(-s/4). More precisely, the combined error is below
16^v*2^(-s/2)/8, retaining the stronger v=0 bound as well. The later
positive-tail bound retains exactly the margin
2^(-s/4)+1/(64N^2) and recurrence index N+j+1.

Every selected frozen phase at s>=128 still misses (3/4,7/8), since it is
identical to F's phase. In fact all perturbed recurrence phases avoid that
interval. The digit expansion gives 0<=fract(16^M*D)<=1/15, the original
tail obeys E_F(M)<1/150, and the rational phases of 16^M*C lie in
{2/21,8/21,11/21}. Subtracting fract(16^M*D)+E_*(M) cannot wrap because
2/21-1/15-1/150=23/1050>0; the resulting phase is below 11/21.

The immutable argument is `/tmp/pi-m4-sol-dyadic-flat.xXxHRC/report-v1.md`,
SHA-256 `3058eb1ad209e6df4761f3ce0ffab61db64dc2f5faaff1cc93cc89b0950f0c4c`.
Its `check-v1.py` (hash
`0230eb306e890e3869f530b7351d257adde42cf58eea433350d316f399bc8d47`)
was replayed successfully by the supervisor: 640 exact sampled phase
comparisons through N=512 and 17,126 admissible-index checks for 32<=s<=512.
The small-prefix samples lie outside the nonvacuity range; large-index checks
do not evaluate those prefixes. No actual BBP phases were sampled. The
universal argument is on paper, not kernel checked. Independent mathematical
review found no defects; its I1 stronger-bound clarification is included above
and Q1 finite-check evidence is recorded here. Production transcription review
is complete with no defects; I2 wording and status clarifications were applied.
No new Lean theorem or V/M4 acceptance is claimed.

The exact rational-function identity is lost: F-F* has infinitely many zeros
and nonzero values, impossible for a nonzero rational function. The next
question is which exact consequence of the fixed forcing can control the
selected real residue. Irrationality and fixed-order asymptotics alone cannot.

### Odd-denominator packets and the numerical height distinction

A second paper screen replaces the single dyadic pulse by a pair with odd
denominator. In a chosen dyadic gap (N,2N), take p=3N/2, 1<=d<=N/4 and
Q>1 dividing 16^d-1. Subtract 1/Q from F(p), add 1/Q to F(p+d), and put
A=(16^d-1)/Q. At the second endpoint the prefix correction is exactly -A;
all later corrections are integral. Every dyadic frozen fractional prefix,
its denominator, period and complete-period grid are unchanged. The constant
changes by -A*16^(-(p+d)). For the complete packet family, define
D=C-C_*=sum_packets A*16^(-(p+d)); W*_M and E_*(M) denote its
inclusive prefix and tail. Completed packets contribute integers to the
prefix correction. Both variants below have arbitrarily delayed starts.

The full-repunit choice N=2^k, k>=4, d=N/4, Q=16^d-1 gives A=1.
Its amplitudes decay exponentially, preserving positivity and all fixed-order
asymptotics. The constant's correction has sparse base-16 digits zero or one,
so is irrational. Odd denominators are retained, but when started at k=4
the first Q=65535
introduces prime257 at p=24 and p+d=28, beyond 8*28+15=239.
The bound E_*(M)<1/150+1/(15*65535), together with
fract(16^M D)<=1/15 and 2/21>1/15+1/150+1/(15*65535), proves global
avoidance of (3/4,7/8), with no wrap.

A second choice retains even a numerical linear prime-power envelope:
N=16^(k^2), k>=4, e_i=k^2-i (0<=i<k),
d=lcm_i e_i and Q=lcm_i(16^e_i-1). Then Q divides 16^d-1,
d<=(k^2)^k<=N/4 and Q divides lcm(1,...,N).
The product divided by pairwise gcds bounds the LCM below. Using
gcd(16^a-1,16^b-1)=16^gcd(a,b)-1 and gcd(e_i,e_j)<=j-i gives
log_16 Q>(5k^3-3k^2-2k)/6>=2k^2+2.
Thus Q>256N^2, giving positivity from the preceding F lower bound;
log Q/log N tends to infinity, so the perturbation is flat to every fixed
order. The original odd simple-pole denominator and the packet denominator
both divide lcm(1,...,8n+15). Every new reduced-denominator prime power
therefore remains <=8n+15. The correction's base-16 expansion has nonzero
blocks [p+1,p+d] separated by arbitrarily long zero gaps, proving
irrationality. No within-block digit bound of the same kind is proved; no
global recurrence avoidance is claimed for this LCM-divisor variant.

For either variant, at a dyadic L=2^s all future pairs begin at p>=3L/2,
and E_*(L)=E_F(L)-T(L), with 0<=T(L)<2*16^(-L/2).
For the original admissible shifts j<=s^2 and s>=32, this gives
16^j*T(L)<2^(-s/2)/16. Adding to the original signed error retains
0<epsilon_*<16^v*2^(-s/2)/8<2^(-s/4).
At L+j<3L/2 there is no unfinished packet, so
0<E_*(L+j)<=E_F(L+j)<=1/(64L^2). The original interior margin and
recurrence index L+j+1 remain unchanged. At every permitted frozen phase
with s>=128, both variants still miss (3/4,7/8) exactly as F does.
The LCM-divisor variant refutes these inputs as a sufficient condition for
selected hits, without claiming that its recurrence misses the interval
at all other times.

Both variants lose the polynomial bound on the numerical denominator.
At an endpoint, if H=den(F(n)) and H*=den(F*(n)), then
Q divides lcm(H,H*) and H*>=Q/H, while H<=(8n+15)^13.
Their new denominator heights are superpolynomial along the endpoints.
More generally, two rational sequences with polynomial denominator bounds
and difference smaller than every inverse power must agree eventually:
a nonzero difference is at least the reciprocal product of the denominators.
This blocks the flat-packet method under that stronger constraint; it does
not give a timing estimate or a BBP visit. Both models also lose the exact
rational-function forcing identity and need not retain actual residue or
numerator congruences.

Immutable report `/tmp/pi-m4-sol-odd-packet.GBiOHB/report-v2.md`, SHA-256
`dd0b5be2a8e5f4c14428fd9673b2b5c5d826cedbd4cf6129dd62907a3df9e842`;
checker `check-v2.py`, SHA-256
`1704045ea0d3b536cb327113a2647c7ee86bd0f3fb8120887516dc4e8dcd3b7c`.
Parent replay passed:704 exact comparison phase samples through N=1024,
prime257 at indices24/28, nine LCM-divisor checks and17,126 admissible-index
checks. Large-index checks do not evaluate the prefixes. Universal claims
come from the paper argument, not finite checks. No actual BBP phases or new
Lean theorem are involved. Independent mathematical and transcription review
completed: D1 missing definition fixed, I1 wording corrected, I2 witness
start qualified. V/M4 remain open.

### Coefficient height and exact finite-anchor numerator freedom

The actual rational coefficient is A(n)=P(n)/D(n), where
P(n)=120n^2+151n+47 and D(n)=(2n+1)(4n+3)(8n+1)(8n+5).
Its reduced denominator b_n is D(n)/(g3(n)*g5(n)): g3 is9 at n=7 mod9,
3 at other n=1 mod3,1 otherwise; g5 is25 at n=23 mod25,5 at other
n=3 mod5,1 otherwise. Pole evaluations bound cancellation by225, attained
at n=223. Consequently b_n=Theta(n^4). These sharper assertions are paper
results; the existing Lean theorem supplies the displayed rational identity
and divisibility b_n|D(n).

For a rational rival B with denominator O(n^e),
B(n)-A(n)=o(n^(-4-e)) forces eventual equality, by the reciprocal-product
lower bound on any nonzero rational difference. For e=4 this is sharp:
choose odd v in [b_n,3b_n) with a_n*v=1 mod b_n, where A=a_n/b_n.
Then B=((a_n*v-1)/b_n)/v has odd denominator Theta(n^4), is positive for
large n, and A-B=1/(b_n*v)=Theta(n^-8). Thus O(n^-8) is insufficient.
If instead den(B(n))|D(n) pointwise, little-o(n^-4) suffices. That threshold
is sharp even with the exact same reduced denominator: subtract1/D(n)
when n=0 mod435 and leave A unchanged otherwise. Both fractions are
reduced on that progression. Exact tail identity
A(n)=16E_A(n-1)-E_A(n) transmits the analogous little-o precision from
tail expansions. The rational avoiding F is excluded: its denominator is
Theta(n^13) and its n^-3 coefficient is -41/128, versus -89/512 for A.
None of these rigidity statements supplies a visitation estimate.

There is nevertheless finite-anchor freedom even with exact pointwise
coefficient denominators. For any fixed initial segment through M and all
sufficiently large N, there exists positive rational B_N equal to A for
n<=M and n>N, with den(B_N(n))=b_n at every n, such that its inclusive
prefix W_N has fractional part1/Q_N, where Q_N is the actual reduced
prefix denominator. The finite-edited witness may depend on N.

Here is the local construction. Let L=lcm_(n<=N)b_n. For each fixed i,
indices j=i+kD(i) satisfy b_i|b_j, by congruence of P and D modulo D(i).
Choose N large enough to contain two such mutable repetitions of each
immutable index. For each p^e||L, impose on the coefficient numerators x_n
sum_(n<=N)16^(N-n)*(L/b_n)*x_n=L/Q_N mod p^e.
All p are odd. Indices with v_p(b_n)=e have unit weights; lower ones
vanish modulo p. If there is just one mutable top index, it is the only
top index, so v_p(Q_N)=e and the required numerator is a unit. If there
are at least two mutable top indices, any remaining residue is a sum of
two units modulo p^e. Keep immutable numerators fixed and combine the local
choices by CRT separately at each index: changing x_n by its modulus
p^v_p(b_n) changes its weighted contribution by a multiple of p^e.
Positive unit representatives give
exactly b_n as reduced denominator and the requested prefix phase.

Take a sufficiently large checked common dyadic anchor N=2^s. The reviewed
paper denominator estimate ln Q_N=6N+o(N) in
[m4-prime-compression.md](m4-prime-compression.md) implies
16^(s^2)/Q_N<3/4 eventually. Every permitted j is <=s^2, so
fract(16^j*W_N)=16^j/Q_N<3/4. The prefix denominator and period are unchanged; the same grid depth,
translate-cover property and strict discrepancy bound survive. The orbit
point set need not be identical. Since future forcing is exactly A, all tail
shadow bounds, the interior margin e_s and recurrence index N+j+1 also
remain unchanged. The weighted constant differs from pi by a rational
number and remains irrational. This misses the chosen frozen target interior
(3/4+e_s,7/8), not necessarily the interval at every recurrence time.

The quantifiers are: for each M and each sufficiently large qualifying N,
there exists B_N with this miss. This does not construct one B with misses
at all arbitrarily large anchors. A fixed finite rational edit preserves
unrestricted radix-orbit density, by residue-class density and eventual
periodicity of rational shifts; the same follows for the recurrences using
vanishing tails. No invariance along the sparse dyadic selection is claimed.
Actual forcing A at every index remains a distinguishing requirement.

Immutable report `/tmp/pi-m4-sol-height-timing.ZhoWUQ/report-v2.md`, hash
`cf182c3e2bd25e72027f8593fc1c61d5635f85ab6c409676b008e4dd5c7fd3f0`;
checker `check-v1.py`, hash
`a3e25ad8dc95f2bd36d2e17eaf5a997d8bf139b81b0201057b4ded6930771cc0`.
Parent replay passed10001 exact coefficient samples/moments,four CRT
reconstructions and178 edited frozen-phase checks. Small anchors s=5..8
lie below the nonvacuous DS range. No actual BBP hit evidence or Lean change
is claimed. Independent mathematical and transcription review found no
defects. I1 quantifiers, I2 grid meaning and I3 CRT handoff clarifications
were applied; V/M4 remain open.

### Actual two-anchor back-projection and the forward denominator

This screen fixes A at every index. Set I_N=S_(2N)-16^N*S_N,
the inclusive block sum from N+1 through2N. For N=2^s and h,v admissible
at both s and s+1, write j=h(s+3)+v, j'=j+h and L=N+h.
For raw x=16^j*S_N, y=(16^j/16^N)*S_(2N), x'=16^j'*S_(2N),

    y-x=(16^j/16^N)*I_N=z-delta,
    delta=epsilon_(s,h,v)+(16^j/16^N)*E_(2N)>0,
    x'=16^L*x+16^j'*I_N,   y=x'/16^L.

The actual shadow and E_(2N)<=1/(256N^2) give, uniformly over common
admissible shifts, delta<2^(-s/4)+16^(s^2-N)/(256N^2), tending to zero.
Thus X=fract(x) and Y=fract(y) are signed-close modulo1. Each fixed-frequency
normalized difference character tends uniformly to1, not0. This concerns Y,
not the later selected X'=fract(x'). If K'=floor(x') and
m=K' mod16^L, then exactly

    Y=(m+X')/16^L,   0<=m<16^L.

The actual long floor block m is missing from a description of X' alone.
The circular distance of X from m/16^L is at most delta+16^(-L), but no
control of which m occurs follows. Forward multiplication amplifies the
error. At h=1,v=0, the positive moment remainder gives
 epsilon_(s,1,0) ~4*8^4*mu_3/N, with mu_3>0,
so 16^L*delta tends to infinity. Explicitly,
16^j'*I_N=16^L*z-16^L*delta. This concerns error from the particular
shadow integer, not distance to the nearest integer or independence of
X and X'. Neither direction gives the original margined hit or index
N+j+1 at unbounded anchors.

The exact forward innovation also retains a large reduced denominator:
ln den(I_N)=10N+o(N), with natural logarithms. Here is the paper argument.
For p>eta*N at fixed eta>0 and large N, p^2>16N+6. The compressed p-principal
part of the block is, up to a unit, a contiguous segment of the weighted
chains16^-t*(4/(8t+1),-2/(8t+4),-1/(8t+5),-1/(8t+6)) for p=1 mod4,
or16^-t*(-4/(8t+2),-2/(8t+3),-2/(8t+4),1/[2(8t+7)]) for p=3 mod4.
Every nonempty segment has a nonzero ordinary rational sum. For the first
chain, an initial negative term has magnitude at least1/(8t+6), exceeding
all later positive terms4/[15(8t+9)], while a positive start gives positive
full/initial blocks. For the second chain, a negative start dominates its
block's last positive term and all subsequent full/initial blocks are
negative. A positive start g(t)=1/[2(8t+7)] dominates the remaining negative
loads by telescoping H(u)<16*g(u-1), where
H(u)=4/(8u+2)+2/(8u+3)+2/(8u+4), u>=1.

Only finitely many compressed segments occur at fixed eta, so their nonzero
numerators are prime to p for large N. Each eligible p survives to exponent1.
The pole factors run over odd numbers in (2N,4N], 3 mod4 numbers in (4N,8N],
and1 mod4 numbers in (8N,16N], up to bounded endpoint changes. Their prime
cofactor bands combine to (0,4] union(8,16] for p=1 mod4 and(0,8] for
p=3 mod4, in units p/N. Fixed-progression PNT gives leading logarithmic
mass(12+8)N/2=10N. Small primes cost O(eta*N)+o(N), and higher powers
cost O(sqrt(N)*log N); let eta tend to zero. Multiplication by16^j'
preserves this odd denominator. This rules out a small-denominator forward
innovation after exact old-prefix cancellation, without excluding useful
signed estimates at that denominator. Unlike the earlier short-stencil bound,
it covers lag H=N and a zero coefficient on the old prefix.

Immutable report `/tmp/pi-m4-sol-two-anchor.MmUfZr/report-v1.md`, hash
`4b59a37c3843f964785abbdfd1954bbbb3a03b65133d63691c37783e648a89a1`;
checker `check-v1.py`, hash
`a6d871cedae676cd21297dd0791b2f8f8853df5f3fa132b482313248c3e3e4b9`.
Parent replay passed9312 compressed segments,2433 p-local block identities/
valuation tests,1910 band checks and72 branch identities. Small algebra
fixtures include unadmitted h,v and give no visit census or universal PNT/
shadow certification. Independent review completed: D1 exhaustion wording
was rejected, I1 named-integer clarification applied, Q1 actual branch
control remains open. No Lean change, target
hit or exhaustive exclusion of two-anchor methods is claimed; V/M4 remain open.

### Optimal finite tail truncation still has a large forward real error

For the actual BBP measure, lambda=ln16 and u=m+a (integer m>=1,0<=a<1)
give dmu/du=exp(-lambda*u)*p(a), p(a)=exp(lambda*a)*w(8a)/8.
Here w is4,2,1 on intervals(1,4),(4,5),(5,6), zero elsewhere.
Thus p<=P for a constant P, and p>=1/2 almost everywhere on[1/8,1/2]
in every cell. It is
not bounded below on entire cells. Let R_K(N) contain the first K natural
inverse-power terms, R_0=0. The exact positive remainder is

    d_K(N)=(-1)^K*(E_N-R_K(N))
          =integral (u/N)^K*B(N,K,u) dmu(u),
    B(N,K,u)=((K+1)+K*u/N)/(N+u)^2.

There are c,C>0,N0 such that for every integer N>=N0,

    c*16^(-N)/sqrtN <= min_(K>=0) d_K(N) <= C*16^(-N)/sqrtN.

The minimum exists: a positive subcell above2N forces d_K(N) to infinity
as K grows with N fixed. The lower bound is uniform in every K. For
K>=lambda*N/2, use u=N+t with t in[0,sqrtN] when K>=lambda*N and in
[-sqrtN,0] otherwise. Then
K*log(1+t/N)-lambda*t>=lambda*N*(log(1+t/N)-t/N)>=-lambda.
The supported subcells occupy at least3*floor(sqrtN)/8 of the band, and
B>=lambda/(18N), giving the lower bound. For K<lambda*N/2, including0,
use a supported subcell at m=ceil(N/2). Its exponential factor relative
to16^-N is at least exp(lambda*(1-log2)*N/2-2lambda), while B>=1/(4N^2),
which is a stronger lower bound for large N.

For K=floor(lambda*N), the bounded density and B<=(K+1)/N^2 give
 d_K(N)<=P*(K+1)*K!/(N^(K+2)*lambda^(K+1)).
Classical factorial Stirling makes this O(16^-N/sqrtN). The only external
analytic ingredient is [DLMF5.11.7](https://dlmf.nist.gov/5.11.E7), on the
positive real axis; the pinned Mathlib Stirling statement was also inspected.
This direct local estimate carries no novelty claim or full prior-work audit.

At fixed admissible h=1,v=0, N=2^s,j'=s+4,16^j'=16^4*N^4.
The forward innovation is16^j'*I_N=16^(N+j')*E_N-16^j'*E_(2N).
Consider three explicit approximants: replace E_N by R_K(N) and either
keep the later tail exact, set it to zero, or replace it by R_K(2N).
In every case the minimum absolute real error over K is Theta(N^(7/2)).
For the exact-later-tail comparison this follows directly by scaling.
Omitting it changes the magnitude by at most O(N^2), giving both the
uniform lower and matching upper bound. For same-order truncation,
d_K(2N)<=2^-K*d_K(N), so the error multiplier on16^j'*d_K(N) lies
between16^N-2^-K and16^N. In all three cases K=floor(lambda*N) supplies
the matching upper bound. Independent orders with separately large errors
are not covered.

These are absolute signed real errors from particular approximants, not
nearest-integer lower bounds. They do not exclude modular cancellation,
resummation, different rational approximants or carry control by another
argument. The original interior margins and recurrence indices at both
anchors are unchanged; no selected hit or V result follows.

Immutable report `/tmp/pi-m4-sol-optimal-remainder.AnJHWV/report-v1.md`, hash
`8be18e2ca041454bb47948ea94e2884c96431a117602e1c11c2df42e5d4d3ca9`;
checker `check-v1.py`, hash
`2ccb8d996c14e9301fe86e4255c340c7a8714a203131966498dcefaf9c82eedf`.
Parent replay passed12 masses,27 moments,1944 signed remainder identities,
18 finite brackets with geometric tail bounds and992 supported-band checks.
No digit census or new Lean result. Independent mathematical review found no
defects; I1 three-comparison clarification is included above. Production
transcription review completed: D1 endpoint qualifier fixed and rechecked,
I2 upper-bound name applied. V/M4 remain open.

### Generic late visitation does not imply these sparse selected hits

This is a generic radix-orbit comparison, not a statement that the actual
BBP selected hits fail. Let phi_x(n)=fract(16^n*x), with zero-based digits.
There exists x in[0,1) with visits arbitrarily late to every real interval
0<=a<b<=1, yet phi_x(2^s+j)<1/16 for all s>=32 and0<=j<=s^2.
Thus unrestricted late visitation does not imply visits in(3/4,7/8) on
these windows. Selected all-interval hits at unbounded exponents would imply
late visitation, so they are strictly stronger in this generic class.

Put digit d_i=0 on U=union_(s>=32)[2^s,2^s+s^2]. Every suffix contains a
later zero, making x=sum_i d_i*16^(-(i+1)) a canonical expansion. At n inU
its first fractional digit is d_n=0, so phi_x(n)<1/16. The original shift
constraints imply j<=s(s+4)/16<=s^2. Every permitted shift and every compatible
grid-anchor subfamily is therefore included. The miss persists with the
interior margin imposed; this is not a test of actual BBP digits or prefixes.

For K=floor(log_2 M), the protected count through M is at most
sum_(s=32)^K(s^2+1)<=(K+1)(K^2+1)=O((log M)^3), hence has density zero.
The gaps have2^s-s^2-1 positions and grow without bound. At stage k put the
concatenation of every word of lengths1 through k in a fresh sufficiently
large gap, and fill all other positions with zero. Every finite word occurs
arbitrarily late. For any target choose ell with2*16^-ell<b-a and
m=floor(16^ell*a)+1. Its padded word has cell
[m/16^ell,(m+1)/16^ell) strictly inside(a,b), proving late visits including
a=0 or b=1.

Alternatively, for any normal input, changing only U to zero preserves
normality: at most ell*#(U intersect[0,M+ell-2])=o(M) of the first M
length-ell blocks can change. This is a preservation statement, not a new
normal-number existence proof. The rich construction itself is unconditional.
The unrestricted late hits and the selected-time miss persist under
vanishing circular error, with the miss guaranteed at all sufficiently late
selected indices. Shrink a target strictly inside itself for the late-hit
transfer; for the selected miss,
the circular separation of[0,1/16] from(3/4,7/8) is at least1/8.

The invalid generic inference would be from a late hit at an arbitrary index
to one inside these windows. This neither refutes actual BBP placement nor
changes the checked one-way transfer, its margin e_s or recurrence index
2^s+j+1. It is not a logical separation of two propositions about one fixed
BBP sequence. No new larger-anchor consumer is claimed. A route proving
these selected hits needs additional BBP-specific input and may establish
more placement information than V alone requires.

Immutable report `/tmp/pi-m4-sol-sparse-contract.dxtUkY/report-v1.md`, hash
`0cf9568c6d81b1be90f3f8decb98107976b6f0cf2192df084bde85ec049f3059`;
checker `check-v1.py`, hash
`11332deb0a1bfdd469e3289df50bd17a499b03132863f07e26309c009f74b8b3`.
Parent replay passed481 shift/gap,455 count,5689 cell,630 affected-block
fixtures and one circular bound. These are finite combinatorial diagnostics,
not BBP data, a universal proof certificate or a novelty claim. No Lean edits.
Independent mathematical/transcription review found no defects. I1 eventual
perturbation wording applied; I2 unbounded-h wording excluded. Q1 actual
BBP placement remains open; V/M4 remain open.

### Growing Gaussian order gives a one-sided forward predictor

This extends the existing rational-tail Gaussian rule R_m above; it does
not introduce a new quadrature construction. The actual density satisfies
 dmu(u)<=2*exp(-lambda*u)du, lambda=ln16,
since its periodic factor16^a*w(8a)/8 is at most2 almost everywhere.
For the monic orthogonal q_m, monic norm minimization and the comparison
polynomial(-1)^m*m!*lambda^-m*L_m(lambda*u) give
 kappa_m<=2*(m!)^2/lambda^(2m+1).
The monic Laguerre norm is(m!)^2 for weight exp(-u): Rodrigues followed
by m integrations by parts proves it, with zero boundary terms. This is
also [DLMF3.5.27](https://dlmf.nist.gov/3.5.E27) at alpha=0.

For completeness the squared-tail rational rule has a direct Hermite proof.
With c_m(x)=Q_m'(x)/Q_m(x) and Q_m(x)=(-1)^m*q_m(-x),
 H_x(u)=[1-(q_m(u)/q_m(-x))^2*(1+2*c_m(x)*(x+u))]/(x+u)^2
is a polynomial of degree at most2m-1: both numerator and derivative vanish
at u=-x. It matches(x+u)^-2 and its first derivative at each Gaussian node.
Integrating H_x gives R_m(x) and proves rationality for rational x>0 from
rational moments, without rational individual nodes. The exact positive
error identity in the earlier owner yields
 0<Delta_m(x)=E(x)-R_m(x)<=(2m+1)*kappa_m/x^(2m+2).
For fixed m the error is strictly decreasing in x>0, directly from that
integral identity. No unbounded-interval mean-value theorem is required.

At m=N use the all-rational bound
 D_N=2*(2N+1)*(N!)^2*(3/8)^(2N+1)/N^(2N+2),
 0<Delta_N(N)<D_N.
Here ln16>8/3 follows from the integral for ln2. The elementary bound
N!<=e*N*(N/e)^N and5/2<e<3 give
 D_N<(27/4)*(2N+1)*(9/400)^N,
 16^N*D_N=O(N*(9/25)^N).
In particular at N=2^s,j'=s+4, the amplified bound is O(N^5*(9/25)^N),
and it tends to zero uniformly for all j'=O(s^2), including every shift
admissible at the later anchor2N. This uses a uniform norm bound, not a
fixed-order asymptotic evaluated at growing order.

Define the rational innovation predictor, using the same order N twice,
 Jhat=16^j'*(16^N*R_N(N)-R_N(2N)),   B=16^(N+j')*D_N.
Strict decrease of Delta_N implies
 0<16^j'*I_N-Jhat=16^j'*(16^N*Delta_N(N)-Delta_N(2N))<B.
Add16^(N+j')*S_N to Jhat and call the result Yhat. This retains the exact
old initialized prefix. Then16^j'*S_(2N) lies in(Yhat,Yhat+B), with B
rational and tending to zero on the selected shifts. Dropping the later
tail is not justified:16^j'*E_(2N) need not vanish.

For t=s+1 and j'=h(t+3)+v admissible in the checked transfer, the sufficient
condition
 fract(Yhat) in(a+dyadicShadowError(t),b-B)
with0<=a<b<=1 ensures no wrap and puts the actual later frozen phase in
(a+dyadicShadowError(t),b). Thus the checked transfer yields recurrence
index2N+j'+1 in(a,b). The premise remains unproved at arbitrarily large
anchors for each target. Rationality and small signed real error supply no
such placement, automatic floor equality or arithmetic height advantage.

This escapes the particular finite inverse-power truncation barrier. It
neither proves exact radix clearing, evades the earlier fixed-order Bezout
obstruction, nor supplies a uniform bound on growing-order denominators.
The other Padé residual families retain their recorded scopes. Ordinary
future BBP truncation can also approximate accurately; no comparative runtime
or residue-distribution benefit is claimed here.

Immutable report `/tmp/pi-m4-sol-gaussian-tail.ksdHCf/report-v1.md`, hash
`dce29635657ebc57287984d36b05045e36768d6cdcc67ccf403db4787bd30390`;
checker `check-v1.py`, hash
`3a93ddee05758c21428bcc1b48bb7c459d9f2c018f1ae4d81a02b642d725bb5a`.
Parent replay passed25 moments,78 orthogonality identities,12 norms,
288 rational values/brackets/signs and24 one-node checks. Sources checked
include DLMF quadrature and monic Laguerre norms; the direct proof retains
the actual support gaps. No initialized phase or target census, Lean change,
novelty or visitation claim. Independent mathematical/transcription review
completed without defects. I1 optional reverse-placement equivalence is
deferred; Q1 actual placement remains open. V/M4 remain open.

### A uniform odd-denominator bound at growing Gaussian order

For the same actual Gaussian correction and all positive integers m,N, put
e=floor(log_2(2m-1)). A finite rational moment argument proves
 v2(R_m(N))>=2-e,   oddDen(R_m(N))>256*N^2/2^e.
At m=N=2^s this gives oddDen(R_N(N))>256N; at the same order N evaluated
at2N it gives oddDen(R_N(2N))>1024N. Thus no power of16 clears either
isolated correction. This does not substitute growing m into the earlier
fixed-order Bezout estimate and does not assume R_N(N) is2-integral.

Normalize nu as the pushforward of64mu by x=8u, with mass1 and moments
h_k=64*8^k*mu_k. Its five unit subintervals per geometric layer have starts
8r+a, a=9,10,11,12,13, and weights4,4,4,2,1 times16^(-r-1).
Work over Z_(2), rationals with odd denominator. Real geometric power sums
M_i=sum_(r>=0)16^(-r-1)*r^i satisfy
 M_0=1/15,   15M_i=sum_(j<i)binom(i,j)M_j for i>=1.
Hence M_i are2-integral and the real polynomial sum is a finite rational
functional. No2-adic convergence of the original real series is used.
Integrating x^k over the unit intervals shows(k+1)h_k is that functional
applied to an integer polynomial congruent to1 modulo2. Consequently
 v2(h_k)=-v2(k+1).

Let L_i(x)=(1/i!)*D^i[x^i(x-1)^i], with leading coefficient
C_i=binom(2i,i). Rodrigues and integration by parts give
integral_0^1 L_i*L_j=delta_ij/(2i+1), and L_i(1)=1,L_i(0)=(-1)^i.
The monomial coefficient formula shows L_i congruent to1 modulo2.
In Legendre coordinates, the derivative matrix has entries
(2j+1)*(1-(-1)^(i+j)) for j<i, all even. Thus Taylor translation
I+sum_(a>=1)t^a*D^a/a! is congruent toI over Z_(2)[t], since
v2(2^a/a!)>=1. The translated unit-interval Gram matrix is congruent toI.
Apply the finite M_i functional to the five weighted intervals: the actual
Gram G_ij=integral L_i*L_j dnu lies in Z_(2) and G_ij=delta_ij modulo2.
The constant layer weight is15, and M_0=1/15.

Let p_m=C_m times the monic nu-orthogonal polynomial. Its expansion
p_m=L_m+sum_(i<m)c_i*L_i has c_i in2Z_(2), because its Gram system is
invertible modulo2 and its cross column is zero there. Hence p_m is
congruent to1 in monomial coordinates. These are two different coordinate
reductions; no coefficientwise monomial independence is asserted.

At a=-8N, p_m(a) is a2-adic unit and the divided difference
 T(x)=(p_m(x)-p_m(a))/(x-a)
has coefficients in2Z_(2). Exact Gaussian integration of T^2, of degree
at most2m-2, gives
 R_m(N)=integral T(x)^2 dnu(x)/p_m(a)^2.
The scaling is exact: nodes multiply by8 and weights by64. Coefficients
of T^2 are in4Z_(2), and all moments used have k+1<=2m-1, proving
v2(R_m(N))>=2-e. Positive weights of total original mass1/64 give
0<R_m(N)<1/(64N^2). Write R=2^v*b/d with b,d positive odd integers,
d=oddDen(R). Then d=2^v*b/R>=2^v/R>256*N^2/2^e, as claimed.

This does not control oddDen(S_N+R_N(N)), the innovation difference or
predictor sums: odd factors may cancel. It supplies no nearest-integer
bound or selected placement. Arbitrarily larger m relative to N may also
fall outside a useful odd-denominator lower bound. The accurate nonzero
rational-residue consumer retains its unproved placement premise.

Immutable report `/tmp/pi-m4-gaussian-dyadic.krhPyQ/report-v1.md`, hash
`b4bbae9f0793e940cd7bfc104ef4113366955f62c2c8c500329b3c2cac7838f0`;
checker `check-v1.py`, hash
`89a5ec448bacedc9af2f2bef191e01ce648a53efc35701e65251a4cf38d2ab2c`.
Parent replay passed33 moments,289 Gram entries,68 shifts,16 independent
monomial/Legendre solve pairs and80 correction values. At diagonal orders
1,2,4,8,16 the observed valuations are2,2,5,6,7; no universal2-integrality
is inferred. No initialized phase or digit computation, new Lean theorem,
novelty claim or V result. Independent mathematical/transcription review
completed without defects. The two correction formulas are algebraic
consistency checks sharing moments; Q1 combined cancellation remains open.
M4 remains open.

### Combined predictor cancellation and an order-dependent odd resultant

Keep actual S_N and the same Gaussian order N, and write
 F_N=16^N*(S_N+R_N(N))-R_N(2N),
 q=den(S_N), d1=oddDen(R_N(N)), d2=oddDen(R_N(2N)),
 g1=gcd(d1,lcm(q,d2)), c1=d1/g1.
For an odd prime, a unique deepest denominator term survives with its whole
prime power. Thus c1 divides oddDen(F_N). This is only a weaker excess
factor: if its prime has depth e1>max(eq,e2), the full p^e1 survives.
Full unique-depth divisors can be extracted without factorization by
 gcd(d1,c1^bit_length(d1)),
and analogously for the other terms, using modular exponentiation.

Ties need the actual numerator. Use the full denominator
D=lcm(q,den(R_N(N)),den(R_N(2N))), retaining any powers of2, and the
integer common numerator K. Then den(F_N)=D/gcd(D,K). At an odd prime
of maximum depth E>0, cancellation occurs exactly when the sum of the signed
deepest units is0 modulo p, with surviving depth E-min(E,v_p(K)).

The exact diagonal fixtures give genuine cancellation by3 at N=4:
the3-valuations of(q,d1,d2,D,K,den(F_N)) are(2,2,0,2,1,1).
At N=1,2,4,8,16 the bit lengths of(d1,d2,c1,den(F_N)) are respectively
(11,12,4,25),(38,38,35,90),(152,158,143,335),
(661,674,653,1394),(2983,3008,2971,6110).
In these five fixtures d1,d2 are coprime and the full combined denominator
is odd; neither fact is asserted universally. No blanket non-cancellation
claim is valid merely from the isolated corrections.

There is an actual order-dependent overlap bound at m=N=2^s. Let A_m be
the primitive integer polynomial proportional to the preceding p_m. Its
constant is odd, its nonconstant coefficients are even, and its leading
coefficient has2-valuation1 because v2(binom(2m,m))=1. Clearing odd
denominators and removing odd content preserves these facts. Its reversal
is Eisenstein at2, so A_m is irreducible over Q. Define
 V_m(X)=(A_m(2X)-A_m(X))/(2X), T_m=abs(Res(A_m,V_m)).
V_m is integral of degree m-1 and has odd leading coefficient. Thus T_m
is nonzero by irreducibility and odd by reducing Res(V_m,A_m) modulo2:
V_m keeps its leading unit while A_m becomes constant1.
At a=-8m, A_m(a) is odd and2a is a signed power of2. Hence
 gcd(A_m(a),A_m(2a))=gcd(A_m(a),V_m(a)) divides T_m.

With L_m=lcm_(k<=2m-2)den(h_k), the divided-difference square formula
bounds the two full Gaussian denominators by L_m*A_m(a)^2 and
L_m*A_m(2a)^2. Consequently
 gcd(d1,d2) divides oddpart(L_m)*T_m^2,
 g1 divides q*oddpart(L_m)*T_m^2.
These constants depend on m. No uniform nontrivial c1 follows. Even the
sufficient size comparison d1>q*oddpart(L_m)*T_m^2 fails at m=1, although
c1=13 there. Irreducibility and real roots alone do not imply coprimality:
the toy2X^2-6X+1 shares3 at(-16,-32); it is not the actual polynomial.

A separate sufficient local criterion retains explicit hypotheses. At odd
ell, assume h_k integral for k<=2m-1, the moment Hankel determinant is a
unit, and the leading coefficient of A_m and Res(A_m,A_m') are units.
At a root z modulo ell the integrated divided difference C(z) cannot vanish:
otherwise orthogonality puts A_m(X)/(X-z) in the kernel of the unit Hankel
matrix. The derivative numerator A_m'(z)*C(z)-A_m(z)*C'(z) is then a unit,
so a Gaussian pole has exactly even depth2*v_ell(A_m(z)). If ell does not
divide T_m, at most one evaluation has a pole. An odd positive depth of
q therefore survives in the combined predictor, either as that odd depth
or as a unique larger even Gaussian depth.

Every prime ell=1 mod4 with4m+3<ell<=8m+1 has depth1 in the actual q:
exactly one original BBP summand has that pole. Its moment-integrality
hypothesis is automatic since den(h_k) divides(k+1)*15^(k+1). What is
not proved is that arbitrarily large dyadic orders admit such a prime
avoiding the leading/discriminant/Hankel/dilation exceptional factors.
Even that missing lemma would obstruct clearing only; it would not locate
an interior target or control a nearest integer. No V result follows.

Immutable packet `/tmp/pi-m4-combined-gaussian.IV7zLb/` contains
`report-v2.md`, hash
`940af9e71cb50c9b08afed1424292c2b3fd9c68a9cc2bb383853e97c53a86208`,
checker hash `410f7be8a77a6251606f4a6194e382583f4cb5bbdd086ee09ef45a2d37f96d9b`,
and fixture hash `e5e444cb12faeb711060e4fbfc33bdfbad7e179d1a74155a2c46af0cccc2f730`.
The checker replay reproduces all five full rational fixtures exactly, with
no factorization, initialized phase, target or digit census. Paper proofs,
not the finite fixtures, support the valuation/resultant claims. Formatting
cleanup and independent mathematical/transcription review are complete.
No defects found; I1 local-screening simplification deferred, Q1 uniform
non-clearing and Q2 actual placement remain open. No Lean changes, V/M4 open.


### Forcing-sized steering has a height cost and a raw-pole boundary

This tests the preceding Gaussian consumer against restrictions closer to the
actual forcing. Put M=2^s, hmax=floor(s/(16*log_2(s+2))), vmax=floor(s/16),
T_s={h*(s+3)+v:1<=h<=hmax,0<=v<=vmax}, J=max T_s. For large s both
J and m_s=|T_s| are Theta(s^2/log s). Fix C>0, c=min(C/2,1/100), choose
fixed d>=2 with c*16^d>=2, and set H=ceil(s/2)+d, L=M-H, B=16^H.
Then B*c/M^2>=2. One edit A(L)+a/P can keep the actual entry floor and
0<abs(a/P)<=c/M^2, preserving actual history through L-1 and every later
forcing term. It also preserves positivity: A(L)>=15/(8L+6)^2>c/M^2.

Use quiet primes q=1mod4 with2(M+J)+3<q<8L. Their total logarithmic
mass is3M+o(M) by long-interval fixed-progression PNT. Each has one pole
before L and none through M+J. Protect any fixed r existing fresh slots
in[L,M+J] with log G_n<epsilon*n and r*epsilon<3, by omitting primes
dividing those G. Earlier slots are unchanged automatically; no fresh prime
in this polylogarithmic window is asserted to exist. Choose
k=ceil(8*(J+H)/s) remaining primes, P their product. Then log P=O(s^2/log s).
At each q exclude the class canceling its principal part and every class
making a fresh nearest numerator zero, at most H+J+2 classes. The
[quiet-prime argument](m4-crt-phase.md#actual-large-nearest-losses-are-rare-but-do-not-select-a-real-phase)
then preserves every Q_n,D_n,e_n,eta_n in the window and gives exactly
G'_n=G_n/gcd(G_n,P), including G'_n=G_n at protected slots. Full
numerators agree modulo Q_n/P. These are alternative nearest values on
one path, not sequential edits. At a fresh slot exactly L the same argument
holds because each q<8L<p, hence p does not divide P.

For any base phase theta choose the side of[0,c/M^2] or[-c/M^2,0]
that keeps the actual entry floor. Its image under theta+B*delta has
length at least2. One whole inverse component of any arc of width
w=c0*16^-J fits, leaving an integer-a interval of length at least wP/(2B).
CRT inclusion-exclusion counts it by its length times
product_(q|P)(1-u_q/q), with absolute error at most2*product_(q|P)(1+u_q).
The density is1-o(1); the base2 logarithm of the length is at least
k*s-4*(J+H)+O(1)>=4*(J+H)+O(1), whereas log(error)=O(s).
Thus many nonzero edits survive. This treats the actual-scale interval
and the multiplied target jointly, without an incomplete-sum assumption.
The edited forcing has log rational height O(s^2/log s), preserves
O(L^-2) size and positivity. It changes exactA and has the stated height
upper bound, rather than a polynomial-height guarantee.

The same-order-L rule gives the rational predictor

    F_(L,M)=16^H*(S_L+R_L(L))-R_L(M),
    0<16^j*(S_M-F_(L,M))<16^(H+j)*D_L^err, 0<=j<=J.

Its error is uniformly o(1), and unchanged by adding B*a/P to the predictor.
For j in T_s the actual shadow also transports exactly:
S'_(M+j)=16^j*S'_M+z_j-zeta_j, z_j integral and
0<zeta_j<dyadicShadowError(s). A predictor arc
(1/5,1/5+16^-J/100) therefore makes the comparison miss(1/3,2/3) at
EVERY selected recurrence index M+j+1. For each fixed0<=a<b<=1 and
any chosen admissible j, an inverse middle-third arc gives a comparison
hit there, uniformly once s is large. These are different finite comparisons,
not actual visits or one common infinite avoiding history. For one early
shift j<=K*s (notably j=s+3), a fixed number k'>2+4K of quiet primes
suffices. That variant has polynomial height AND actual-scale amplitude,
but controls only that one chosen time.

There is a matching-order GENERIC height obstruction for whole-window
steering, not a lower bound for the actual phase. Even allowing arbitrary
offsets of magnitude<=1/32, avoiding(1/3,2/3) at all j in T_s requires
excluding digits6,7,8,9 at all m_s distinct marked hexadecimal positions:
[6/16,10/16) stays strictly inside the target under those offsets. For
any fixed rational delta, the necessary set of base phases has Lebesgue
measure(3/4)^m_s. Since B is integer, at most floor(X_s)*(floor(X_s)+1)/2
rational classes have denominator<=X_s. Their union has measure at most

    min(1, floor(X_s)*(floor(X_s)+1)/2*(3/4)^m_s).

It tends to zero if log X_s=o(m_s), including every polynomial cap M^D.
Thus a guarantee for EVERY base phase requires log denominator Omega(m_s)
in the worst case. The construction matches order, not constants; the actual
F_(L,M) is not placed by a measure bound. Capping the edited forcing height
rather than the edit denominator changes its logarithm only by O(log M),
because A(L) has polynomial height. No actual polynomial-height impossibility
or actual hit follows.

A stricter natural-pole restriction gives stability. For bounded INTEGER
b_c on c in{1,4,5,6}, take delta=sum b_c/(8L+c). For j=h(s+3)+v,
put r=4H-2(s+3)+4v. Then0<=r<=s/4+O_C(1) and

    16^(H+j)=2^r*(8H-c)^(4h+2) mod(8L+c).

The positive representative is at most2^(s/2+o(s)), so such edits change
every selected phase by O(M^(-1/2+o(1))) on the circle. If sum b_c=0,
they also have actual-scale magnitude O(M^-2). Integers are essential for
discarding the integer quotients; large CRT coefficients and arbitrary
polynomial-height denominators are not covered. The steering primes above
divide none of the four original denominators at L.

Actual nearby forcing terms have a signed version. For
H_0=ceil(s/2)+2<=H<=H_0+floor(s/16), the representatives are at most
2^(3s/4+o(s)), and the combination with coefficients4,-2,-1,-1 is
positive because (8H-c)^(4h+2)/(8(M-H)+c) strictly decreases with c.
Uniformly in j in T_s,

    sum_H 16^(H+j)*A(M-H)=integer+epsilon_(s,j),
    0<epsilon_(s,j)=O(s*M^(-1/4+o(1)))=o(1).

Only this explicitly aligned block can be dropped at fixed margin; the
older initialized prefix and all other forcing remain exact and uncontrolled.
For ALL1<=H<=K*s with fixed K there is instead a dyadic decomposition.
Let e=ceil(4*(H+j)/(s+3)), w=e*(s+3)-4*(H+j), x_c=8H-c. Then

    16^(H+j)/(8(M-H)+c)
      =x_c^(e-1)/2^w+x_c^e/(2^w*(8(M-H)+c)) mod1.

The actual weighted sum of residuals is positive O(M^(-3/4+o(1))).
The dyadic part need not vanish: for even s and H=s/2+1-v, e=4h+2,
w=2, and the weighted numerator is1mod4. The actual single-term phase is
therefore1/4+positive o(1). This refutes blanket termwise nearby-suffix smallness,
not possible cancellation among multiple actual terms.

Next actual-arithmetic test: aggregate those explicit dyadic parts over an
adjacent O(s) block and check persistence or cancellation of the quarter,
retaining the older prefix. A residue calculation alone is not a consumer:
along the moving resonant site H(v)=s/2+1-v the amplification H(v)+j(v)
is constant, so the partial prefixes follow an affine radix update with
input1/4+o(1). Its limit is conjugate to multiplication by16 and does not
force a target. Any aggregate must still constrain the actual initial phase.

Immutable packet `/tmp/pi-m4-forcing-scale.HnXLAXqN/`: report
`3014bbbaa49887fd663f71b37466df0af2508b8e79d6097e2323884a408293a2`,
checker `4568bebb78c543cde7968964fd3672251dbb3d2a47792f26a3bebc0540caf650`,
receipt `a8396aeace2a770db48801d774d5ade3b8451a702898094a299ab76f9460f558`.
Parent replay1072 exact assertions matched byte-for-byte: three small late
edits, eight aligned modular fixtures, eight quarter-resonance fixtures and
one generic digit cylinder. Large modular fixtures evaluate no BBP prefixes;
small edits use true S_M and the signed bound, not independent quadrature.
They do not instantiate asymptotic admissibility or prove PNT/the paper
bounds. Independent review completed without defects. I1 height-upper-bound
and I2 termwise-resonance scope clarified and rechecked. Q1 actual aggregate
and old-prefix consumer remain open. No Lean change; V/M4 remain open.


### Actual suffix cancellation and joint grids of older prefixes

Keep M=2^s, d=s+3, X=8M, and admissible j=hd+v from the preceding
section. Let T_m be the actual positive tail, S_m+T_m=16^m*pi. The
checked integer raw moments are
U_k=sum_(r,c)16^(-r-1)*gamma_c*(8(r+1)+c)^k. For0<=D<=M/2 put
P_k(D)=sum_(r,c)16^(-r-1)*gamma_c*(8D-8(r+1)-c)^k, also integral by
binomial translation. Finite geometric division gives, for n>=1,

    T_(M-D)=sum_(k=0)^(n-1)P_k(D)/X^(k+1)+R_n(D),
    abs(16^E*R_n(D))
      <=2*2^(4E-(n+1)*d)*[8*(D+n+2)]^n.                 (SE)

Indeed X-x>=X/2 for x=8D-8(r+1)-c, and summing the absolute geometric
weights with (D+r+2)^n<=(D+n+2)^n*exp(r) proves this bound. This is
finite expansion, not a claim of convergence of an asymptotic series.

The actual suffix excluding A(M) has the exact endpoint identity

    C_B(j)=sum_(H=1)^B16^(H+j)*A(M-H)
          =16^(j+B+1)*T_(M-B-1)-16^(j+1)*T_(M-1).

The full initialized phase retains
16^j*S_M=16^(j+B+1)*S_(M-B-1)+C_B(j)+16^j*A(M).
For even s take B=s/2+1, D=B+1. At the first endpoint use n=4h+2,
E=j+D; then4E=nd+2+4v. At the other use n=4h,E=j+1;
4E=nd+4+4v. All polynomial terms clear integrally, and (SE) bounds
both scaled errors by2^(-s/2+o(s)), uniformly over admissible h,v.

There is also a sign. R_(4h)(1)<0 since u^(4h)/(X+u) increases for
u>0 and the actual weights put the positive coefficient at the smallest
u. At D=s/2+2, terms r<=D-2 have positive combined remainders.
The r=0 contribution in X^n*R_n(D) is at least
5*n*(8D-14)^(n-1)/(16X); the possibly negative tail is at most
16*16^(-D)*[8(n+2)]^n/X. As n/D tends uniformly to zero, the latter
is negligible. Thus X^n*R_n(D)>=1/X eventually, and

    C_B(j)=integer+eta, 0<eta<=2^(-s/2+o(s)).

The isolated quarter cancels collectively in this actual adjacent block.
The dyadic part alone can approach the integer from the other side; it
must not be confused with this full signed raw sum.

This gives an opposite-sided actual bracket. Write W=16^(M+j)*pi and
Y=16^(j+D)*S_(M-D). Up to integer translations,
Y=W-epsilon_D with1/X<=epsilon_D<=2^(-s/2+o(s)), while
S_(M+j)=W-T_(M+j) and0<T_(M+j)<=1/(64M^2). The checked current
frozen phase is W+epsilon_M,0<epsilon_M<2^(-s/4), after translation.
Hence the actual output lies strictly between the two initialized prefix
lifts. For0<=a<b<=1, sufficiently large even s and admissible j,
fract(Y) in(a,b-2^(-s/3)) suffices for bbpRecurrence(M+j+1) in(a,b).
That placement premise remains unproved.

Other blocks need not vanish. For B=s, D=s+1 use n=4h+4. At v=0,1
the final uncleared term is P_(n-1)(D)/2^(8-4v); for v>=2 all terms
clear, with o(1) remainder. If h=1 and32 divides s, the residues at
v=0,1 are159/256 and15/16, using P_7(1)=159mod256 and D=1mod32.
A specified superlinear aligned block also vanishes: for fixed
0<beta<1/32 choose D=d*floor(beta*s^2/(d*log_2 s)), B=D-1.
Then(SE) gives an older-endpoint error at most
2^((-1/4+8beta+o(1))*s), still uniform. These excisions retain the actual
older prefix and do not estimate its real position.

There is a joint initialized-prefix grid at a COMMON output, distinct
from the prior tail grid at different times. Take t>=1, Q=16^t, q=Q/8,
and require d>=4t and1<=D_ell<=M/2 in the construction below. Even s
makes d odd, as needed for lifting. Fixed t and the stated growing Q
both meet these conditions for all sufficiently large even s. Choose
ell=h+t+1,...,h+t+q and set

    D_ell=(ell-h)*d-v-t, E_ell=j+D_ell=ell*d-t,
    F_ell=P_(4ell-1)(D_ell) mod Q.

For large even s,(SE) and integral clearing give the actual identity

    16^E_ell*S_(M-D_ell)=W-F_ell/Q-epsilon_ell mod1,
    epsilon_ell=16^E_ell*R_(4ell)(D_ell).               (JG)

The residues F_ell are exactly all7mod8. To prove this, use the finite
Taylor/Stirling weights w_a from the previously reviewed PB argument:
P_k(D)=-sum_a w_a*(a-8D)^k mod Q for odd k. Even bases vanish for
ell>=t+1, and odd weights have odd sum since U_1=-1. With b=2^i
and16b dividing Q, the odd-base exponent change contributes0mod16b;
changing D by db contributes8bmod16b, higher powers vanish. Therefore
F_(ell+b)-F_ell=8bmod16b. Binary lifting and the known7mod8 residue
prove a permutation of the q labels. No independence assumption is used.

The grid may grow: take the largest16-power Q<=s/(8*log_2(s+2)).
Then q tends to infinity, D_ell<=(1/64+o(1))*s^2/log_2 s,
4ell<=(5/16+o(1))*s/log_2 s, and(SE) gives uniformly

    abs(epsilon_ell)<=delta_s=Q^-1*2^((-3/8+o(1))*s)=o(1/q).

At EVERY admissible output of every sufficiently large even s these
actual amplified older-prefix samples have maximum circular gap at most
1/q+2delta_s=O(log s/s). Thus they hit every fixed open interval.
They are different initialized cutoffs amplified to the SAME output time,
not actual recurrence visits. For any fixed nonzero integer m the unweighted
Fourier mean is at most2*pi*abs(m)*delta_s eventually. Restoring each
matching tail makes EVERY sample exactly W and that mean exactly e(mW),
of modulus1. The late actual prefix further subtracts the same T_(M+j).
This is an exact failure of carrying the unweighted cancellation to the
corrected output average.

A canonical carry remains. Order cutoffs by F_ell=7+8k and write their
actual residues y_k=u_k/q_k in[0,1). The cyclic differences are congruent
to -1/q+epsilon_k-epsilon_(k+1). These chosen negative lifts sum to-1;
the actual real differences sum to0. Exactly one cyclic step is therefore
upwards. Its position locates W to O(log s/s), within delta_s of the
corresponding oriented grid arc. The exact sign test is
u_(k+1)*q_k>u_k*q_(k+1). This retains the initialized canonical branch;
the residue permutation or signed prefix bracket does not locate it.
A next actual-arithmetic test must bound those paired numerator signs
across unbounded anchors and admissible j, not infer output density from
the uniform uncorrected grid. No such estimate has been proved.

The shifted raw-moment prerequisite now has a Lean implementation in
[ShiftedTailMoments.lean](../PiDisjunctivity/BBP/ShiftedTailMoments.lean):
all signed integer shifts have the actual convergent geometric series,
finite binomial formula and integral value; initial moments are0,1,16D-23.
Build, root audits and independent review are complete. This does not
by itself formalize(SE), its remainder/sign bounds, the bracket or the moving grid.

Immutable Astra/Medium packet `/tmp/pi-m4-suffix-moments.mhstAjiJ/`: report
`f21c1392337816b574777c4704fbb56aa741d35c30bd9f1e771c9d82be8dbc1c`,
checker `7abdd2140ef54f16c4081a1e3c12db42fbcfc1fb1d1351f378e9750d97309da8`,
receipt `5f78ba6dcbc8e0da70c937a82d63e8b36b94ffb5318b4bd352b1bf28d6e556f6`.
Parent replay1308 exact assertions matched: eight signed half-blocks,
twelve boundary cases and five exact grids with610 labels (two growing).
The checks sample no pi digits or initialized prefix phases; they do not
prove asymptotic statements. New arguments are paper-level, relying on
checked integer-moment/dyadic results and the reviewed PB representation.
Independent review completed without defects. I1 fixed/growing grid
hypotheses made explicit and rechecked. Q1 actual canonical comparison
remains open. No Lean change; V/M4 remain open.


The generic finite expansion(SE) and absolute remainder bound now have a
kernel-checked implementation in
[ShiftedTailExpansion.lean](../PiDisjunctivity/BBP/ShiftedTailExpansion.lean).
The remainder is the convergent actual four-pole series, not defined as a
difference. Equality requires0<N,D<=N; the absolute/scaled bounds require
0<N,2D<=N and retain every K,E parameter. This includes K=0 and equality at
D=N. Root audits check a physical coefficient index and an order-three
shift-dependent tail correction. Full build/Test passed. Independent review
found no Lean defects; its order-three audit and amplification wording were
implemented and independently rechecked.
Signed endpoint estimates, admissible-scale decay, suffix assembly, joint grid
and actual initialized placement remain separate paper-level/open obligations.
V/M4 remain incomplete.


The endpoint sign and decay prerequisites also have Lean implementations in
[ShiftedTailSigns.lean](../PiDisjunctivity/BBP/ShiftedTailSigns.lean) and
[ShiftedTailShadow.lean](../PiDisjunctivity/BBP/ShiftedTailShadow.lean).
For N>0, shift one has negative remainder at positive even order. At K>=2,K+5<=D,
2D<=N, the remainder is at least(8N)^(-(K+1)), without a parity hypothesis.
For s>=512 and every original permitted h>=1 and v, both endpoint corrections
clear integrally and the actual tails approach integers from opposite sides,
with respective positive error bounds2^(-s/8) and2^(-s/4). The second endpoint
uses D=floor(s/2)+2 and order4h+2; the first uses D=1 and order4h. Odd s is
included. These explicit estimates are coarser than the paper asymptotic
2^(-s/2+o(s)); the latter rate is not claimed kernel checked here. Full pinned
build and root audits pass; independent review is complete. Its positive-anchor
status premise and odd-parity equality audit were clarified and rechecked. The finite
suffix identity/assembly, opposite-sided prefix bracket and moving grid
remain separate. No initialized-phase selection or V/M4 proof is supplied.


The actual finite suffix and opposite-sided initialized-prefix bracket are
now implemented in
[ShiftedSuffix.lean](../PiDisjunctivity/BBP/ShiftedSuffix.lean), with a refined
endpoint bound in
[ShiftedTailShadow.lean](../PiDisjunctivity/BBP/ShiftedTailShadow.lean).
For every s>=512 and original admissible h>=1,v, the actual B=floor(s/2)+1
suffix is an integer plus0<eta<=2*2^(-s/8). The first endpoint's absolute
error is at most2^(-s/4), the larger endpoint's at most2^(-s/3). These bounds
retain odd s and do not claim the paper's sharper asymptotic rate.

The older-prefix lift lies below the true phase by at least1/(8M), while
the current frozen-prefix lift lies above it. The actual output S_(M+j)
lies strictly between them. More precisely it is the older lift plus
0<delta<2^(-s/3). Consequently an actual older-prefix fractional placement
in(a,b-2^(-s/3)), with0<=a and b<=1, implies actual recurrence membership
in(a,b) at index M+j+1. All shift constraints and the interior margin are
retained. The placement premise is not proved; this is a conditional
consumer, not an actual visit. Full build/root audits and independent review
are complete; domain wording and an odd-boundary consumer were clarified and
rechecked. Joint-grid permutation/initialized phase selection and V remain open.


### Kernel bridge from actual moments to finite Taylor weights

[MomentTaylorWeights.lean](../PiDisjunctivity/BBP/MomentTaylorWeights.lean)
now identifies every actual raw U_k with the finite Stirling transform
sum_(i<=k)S(k,i)*i!*u_i. Here u_i are the integral formal Taylor coefficients
of-y(1+y)^9/(1-2y-2y^3-y^4). The signed numerator/denominator identity is
proved algebraically, and recurrence uniqueness connects it to the actual
convergent real BBP moments. No real convergence of a Taylor or asymptotic
series is assumed or claimed.

For every natural Q dividing c!, the finite weights

    w_a=sum_(i<c)u_i*(-1)^(i-a)*choose(i,a), 0<=a<c,

are independent of k and signed integer D, with choose(i,a)=0 when i<a.
For any integer z equal to the actual shifted P_k(D), the checked formula is

    z=sum_(a<c)w_a*(8D-a)^k mod Q.

The existing moment-integrality theorem supplies z. Odd k gives
-sum w_a*(a-8D)^k. The actual first moment proves the odd-index weight
sum equals1 mod2 whenever2 divides c!. All Taylor coefficients also satisfy
the explicit integer recurrence from denominator1-2y-2y^3-y^4. Modulus zero
has an impossible factorial-divisibility premise; modulus one is permitted.

Full pinned build/root audits and independent review are complete. I1 stale
row reference and I2 exact known-value factorial-cutoff audit were applied
and rechecked. This closes the exact finite-weight bridge used in the
paper PB/JG argument. The dyadic residue lifting/permutation,
grid geometry, corrected-output consumer and actual canonical comparison
remain separate obligations. No target placement or V/M4 proof follows.


### Kernel coverage of the actual moment residue grid

[MomentDyadicResidues.lean](../PiDisjunctivity/BBP/MomentDyadicResidues.lean)
proves, for actual integer representatives, P_k(D)=7 mod8 at every odd
k>=3 and signed D. For odd k>=i+4 and odd signed stride d it proves

    P_(k+4*2^i)(D+d*2^i)=P_k(D)+8*2^i mod16*2^i.

The uniform finite weights and their odd-index parity supply the actual
coefficient input; odd powers are periodic and even bases vanish under the
stated order bound. No arbitrary-moment assumption replaces the actual series.

[MomentResidueGrid.lean](../PiDisjunctivity/BBP/MomentResidueGrid.lean)
combines these congruences with binary lifting. For every t>=1, h,v>=0 and
odd integer d, let q=2^(4t-3)=16^t/8. The q slots x=0,...,q-1, with

    ell=h+t+1+x, D=(t+1+x)*d-v-t,

cover every residue7mod8 modulo16^t by the actual P_(4ell-1)(D).
The exported contract states coverage in exactly q specified slots. Signed
strides and moment shifts are allowed; the paper's d=s+3 with even s is a
special case of this arithmetic statement.

Pinned full build/root audits and independent review are complete; the
common-output wording was clarified and rechecked. The residue theorem alone
supplies no analytic estimates. The assembly below adds d>=4t,1<=D<=M/2,
the common output M+j with slot-dependent amplification E=ell*d-t=j+D,
integral clearing of the lower terms and a uniform scaled(SE) error. Complete older-prefix coverage would still not locate the
canonical initialized carry: restoring each matching tail makes every sample
the same actual phase. Target placement and V/M4 remain open.


### Kernel joint-prefix grid and matching-tail collapse

[JointGridBounds.lean](../PiDisjunctivity/BBP/JointGridBounds.lean) and
[JointPrefixGrid.lean](../PiDisjunctivity/BBP/JointPrefixGrid.lean) implement
the actual common-output grid. Retain s>=32 even, all original admissible
h>=1,v, and any t>=1 with Q=16^t<=s/(8*log_2(s+2)). Maximal Q is not
needed. Put M=2^s,d=s+3,j=hd+v,q=2^(4t-3)=Q/8. For every integer
r=7mod8 the checked theorem supplies x<q and integer z, with

    ell=h+t+1+x, D=(ell-h)*d-v-t, E=ell*d-t=j+D,
    16^E*S_(M-D)=16^(M+j)*pi-z-r/Q-epsilon,
    abs(epsilon)<=Q^-1*2^(-s/4).

The kernel proofs supply1<=D,2D<=M,4t<=d and all exponent identities.
Finite correction splitting clears every lower term and retains the last
actual moment divided by Q; no moment or initialized entry is replaced by
a generic model. The error is the actual amplified remainder. The rate is
coarser than the paper's Q^-1*2^((-3/8+o(1))*s), which is not claimed
kernel checked; the displayed bound is already smaller than the grid mesh
by the factor2^(-s/4)/8.

The exact matching-tail consumer proves

    16^E*(S_(M-D)+T_(M-D))=16^(M+j)*pi.

Thus restoring the different matching tails makes every sample the same
true phase. The grid gives different initialized cutoffs at one output,
not actual recurrence visits. Canonical numerator/carry selection and placement
of the specific D=floor(s/2)+2 suffix endpoint used by
shifted_prefix_interval_transfer remain open. That endpoint differs from
these sampled grid cutoffs; arbitrary grid-sample interval hits do not give
its placement. Full build/root audits and independent review are complete;
I1 analytic-status/specific-endpoint wording was clarified and rechecked.
V/M4 remain incomplete.


### Exact sparse-window equivalence, irrational-sum countermodels, and Wall-C dyadic rigidity

Research cycle 1 (2026-12-25) resolves three open structural questions on the
[checked dyadic comparison](../PiDisjunctivity/BBP/DyadicComparison.lean) and
the 13-pole avoiding model `F` (`wallCFModelRat` in
[WallCAvoidingModels.lean](../PiDisjunctivity/BBP/WallCAvoidingModels.lean)),
combining a kernel-checked Lean equivalence with two paper-level irrational-sum
countermodels and a Wall-C dyadic-anchor rigidity theorem. Universal late
visitation `V` and `PiHexadecimalDisjunctivity` remain open.

#### 1. Kernel-checked equivalence between permitted-shift prefix placement and ultra-sparse dyadic-window visitation

Write `N_s = 2^s`, `e_s = dyadicShadowError s = 2^(-s/4) + 1/(64 * (2^s)^2)`, and
`J_s = {h*(s+3) + v : 1 <= h <= floor(s / (16 * log_2(s+2))), 0 <= v <= floor(s/16)}`.
In [DyadicComparison.lean](../PiDisjunctivity/BBP/DyadicComparison.lean), six
new unconditional theorems (exported through the library root and guarded in
[Test.lean](../Test.lean) with standard axioms `[propext, Classical.choice, Quot.sound]`)
complete the bidirectional bridge:

- `dyadic_pi_orbit_hit_of_frozen_prefix`: a frozen-prefix placement
  `fract(16^j * bbpPartialSumRat(2^s)) in (a + e_s, b)` (`j in J_s`, `s >= 32`)
  transfers directly to `fract(16^(2^s + j) * pi) in (a, b)`.
- `dyadic_frozen_prefix_hit_of_recurrence_margin` and
  `dyadic_frozen_prefix_hit_of_pi_orbit_margin`: reverse pointwise transfers
  from `bbpRecurrence(2^s + j + 1) in (a + e_s, b - e_s)` and
  `fract(16^(2^s + j) * pi) in (a + e_s, b - 2^(-s/4))` back to
  `fract(16^j * bbpPartialSumRat(2^s)) in (a + e_s, b)`.
- `dyadic_frozen_prefix_placement_iff_sparse_recurrence` and
  `dyadic_frozen_prefix_placement_iff_sparse_pi_orbit`: cofinal permitted-shift
  placement of `bbpPartialSumRat(2^s)` with interior margin `e_s` is logically
  equivalent (`<->`) to cofinal visitation of `bbpRecurrence(2^s + j + 1)` on
  `j in J_s`, and logically equivalent (`<->`) to cofinal visitation of the pure
  hexadecimal orbit `fract(16^(2^s + j) * pi)` on `j in J_s`.
- `bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement`: cofinal
  permitted-shift placement unconditionally implies the full M4 contract `V`
  (retaining `n + 1` at `n = 2^s + j >= s > N`).

Because `|J_s| = Theta(s^2 / log s)` while `log Q_(2^s) = 6 * 2^s + o(2^s)` for
`Q_n = den(bbpPartialSumRat n)`, the union `W = union_(s>=32) (2^s + J_s)` has
counting density `O((log M)^3 / (M log log M)) -> 0`, and each window length is
`|J_s| = Theta((log log Q_(2^s))^2 / log log log Q_(2^s))`. Proving cofinal
permitted-shift placement of `S_(2^s)` is therefore strictly equivalent to
proving visitation of `pi` inside `W`. On general base-16 orbits, sparse
visitation on `W` strictly implies unrestricted late visitation `V`, while
sparse visitation on `W` and global base-16 normality are **logically
incomparable**: zeroing out `W` in a normal expansion preserves normality while
destroying `W`-visitation (above, §`Generic late visitation does not imply these sparse selected hits`),
whereas inserting every finite word at widely spaced anchors `2^s + s + 4` and
zeroing all other digits yields an irrational non-normal number (digit-zero
frequency `1`) with cofinal `W`-visitation. In particular, even full global
normality cannot by itself supply the selected-time premise.

#### 2. Closing the rational-sum loophole (`C = 32/21 in Q`) with exact-denominator and odd-polynomial-dipole models

The earlier 13-pole comparison `F` (§`Both resources alone do not supply selected target hits`)
had rational sum `C = 32/21`, leaving open whether irrationality of the weighted
sum together with `(DS)` (`16^j * E(2^s) = z - epsilon` with `0 < epsilon < 2^(-s/4)`
for all `s >= 32` and `j in J_s`), `(17-Grid)` (complete-period `Ico` discrepancy
`< 17^(-d)` at arbitrarily large nearby dyadic anchors `17^(r+d) <= 8 * 2^s < 2 * 17^(r+d)`
with `r = 1 mod bbpCoverLcm(d+1)`), zero initialization, strict positivity, and
denominator bounds forces permitted-shift hits. Two paper-level countermodels
(independently corroborated by Astra's sparse signed-pair construction
`delta(3*2^k) = 1/(16^(L_k)-1)`, `delta(3*2^k + L_k) = -1/(16^(L_k)-1)`) close
this loophole completely:

1. **Exact-BBP-denominator interpolation (Model I):** Let `Q_n = den(bbpPartialSumRat n)`
   (`log Q_n = 6n + o(n)`, `omega(Q_n) <= pi(8n+5) = O(n / log n)`). By elementary
   inclusion-exclusion, every real interval of length
   `H_n = 3 * 2^(omega(Q_n)) * (Q_n / phi(Q_n)) = exp(O(n / log n))` contains an
   integer `p_n` coprime to `Q_n`. Also recall that for actual BBP, the moment
   measure `dmu_A(u)` on `[9/8, 2]` is positive, so pairing consecutive alternating
   Taylor terms of `(2^s + u)^(-2)` at odd order `K_h = 4h - 1` gives
   `epsilon_A(2^s, j) = 16^j * (correction K_h (2^s) - bbpTail(2^s)) >= c_A * 4^(-s)`
   uniformly for all `s >= 32` and `j in J_s` (for an explicit constant `c_A > 0`).
   - *Threshold and initial segment:* Fix `s_1 >= 32` and `N_0 = 2^(s_1)` large
     enough that for all `n >= N_0`, `17 * H_(n-1) / Q_(n-1) < A(n) / 4`, and for
     all `s >= s_1`, `16^(s^2) * H_(2^s) / Q_(2^s) < (c_A / 2) * 4^(-s)`. Set
     `W_n = bbpPartialSumRat n` for all `0 <= n < N_0`.
   - *Target selection (separating interpolation threshold `N_0` from digit-restriction threshold `M_1 > N_0`):*
     Put `tau := min(A(N_0) / (4 * 16^(N_0)), (c_A / 2) * 4^(-s_1) * 16^(-N_0 - s_1^2)) > 0`.
     Because `(pi, pi + tau)` is a nonempty open interval, choose `M_1 > N_0` and
     an integer `m` such that the closed sub-cylinder
     `[m / 16^(M_1), (m + 1/2) / 16^(M_1)]` lies strictly inside `(pi, pi + tau)`,
     and choose `s_2 > s_1` with `2^(s_2) > M_1 + 2`. Set digit `M_1 + 1` (1-indexed
     fractional hex position after the integer part, i.e., weight `16^(-M_1 - 1)`)
     to `1`, so every real `xi*` with prefix `m / 16^(M_1) + 1 / 16^(M_1 + 1)` and
     subsequent digits in `{0, ..., 15}` satisfies
     `xi* in [m / 16^(M_1) + 1 / 16^(M_1 + 1), m / 16^(M_1) + 2 / 16^(M_1 + 1)] subset (pi, pi + tau)`
     unconditionally! Now prescribe digits for positions `>= M_1 + 2` in two ways:
     either restrict all 0-based fractional digits `d_n` for `n >= M_1 + 1` (weight
     `16^(-n-1)`) to `{1, 2}` following the aperiodic Thue-Morse sequence
     (canonical expansion, irrational, `fract(16^n * xi*) in [1/15, 2/15]` for all
     `n >= M_1`, so `fract(16^j * W_(2^s)) = fract(16^(2^s + j) * xi*) + epsilon* < 1/4`
     misses `(3/4, 7/8)` at all permitted shifts for `s >= s_2`), or set `d_n = 1`
     for all `n in union_(s>=s_2) [2^s, 2^s + s^2]` while concatenating all finite
     hex words infinitely often in the growing complementary gaps `n >= M_1 + 1`
     (canonical expansion via infinitely many `1`s, irrational and hexadecimally
     disjunctive so `V` holds via `E*(n) -> 0`, while `d_(2^s + j) = 1` keeps
     `fract(16^j * W_(2^s)) in (1/16, 1/8 + 2^(-s/4)) subset (0, 1/4)`, missing
     `(3/4, 7/8)` on `J_s` for every `s >= s_2`).
   - *One-sided coprime interpolation for `n >= N_0`:* Choose `p_n in Z` with
     `gcd(p_n, Q_n) = 1` on the strict lower side of `16^n * xi* - bbpTail n`, so
     `W_n = p_n / Q_n` satisfies `E*(n) := 16^n * xi* - W_n = bbpTail n + delta_n`
     with `0 < delta_n <= H_n / Q_n`.
   - *Verified conjunction:*
     - **Positivity at every `n >= 0`:** For `n < N_0`, `c_n* = A(n) > 0`; at
       `n = N_0`, `c_(N_0)* = A(N_0) + 16^(N_0)*(xi* - pi) - delta_(N_0) > (3/4)*A(N_0) > 0`
       (using `delta_(N_0) <= H_(N_0)/Q_(N_0) < A(N_0 + 1)/68 < A(N_0)/4`);
       for `n > N_0`, `c_n* = A(n) + 16*delta_(n-1) - delta_n > A(n)/2 > 0`.
     - **Exact `(DS)` for every `s >= 32`:** At `N = 2^s`, `0 < delta_(2^s)`
       (noting `delta_(2^s) = 16^(2^s)*(xi* - pi)` for `32 <= s < s_1`) satisfies
       `0 < 16^j * delta_(2^s) < (c_A / 2) * 4^(-s) <= epsilon_A(2^s, j) / 2`, so
       `16^j * E*(2^s) = z - (epsilon_A(2^s, j) - 16^j * delta_(2^s))` keeps
       strict error in `(0, 2^(-s/4))` at every anchor `s >= 32` and `j in J_s`.
     - **Exact `(17-Grid)` and identical denominators:** Because `W_n > 0` has
       reduced denominator `den(W_n) = Q_n` and `gcd(num(W_n), Q_n) = 1` at every
       `n >= 0`, `RationalHexOrbit.rational_period_grid_contract` applies with
       the exact same decomposition `Q_(2^s) = 17^(d+r) * M` (`gcd(M, 34) = 1`,
       `v_17(p - 1) <= r - 1` for `p | M`) and period `orderOf(16 : ZMod Q_(2^s))`
       as in [DyadicGrid.lean](../PiDisjunctivity/BBP/DyadicGrid.lean), giving
       complete-period `Ico` discrepancy `< 17^(-d)` at the exact same cofinal
       nearby dyadic anchors while missing `(3/4, 7/8)` on `J_s` for all `s >= s_2`
       (refuting cofinal permitted-shift placement).

2. **Mid-block positive cancelling-dipole hybrid (Model II):** Fix any smoothness
   order `K >= 1`. Build on the 13-pole completely monotone model
   `F(n) = wallCFModelRat n` by adding positive cancelling dipoles with a
   **block-constant span** `r_s := ceil((2K + 4) * (s + 1) / 4)`: for each block
   `s >= s_0(K)` and active endpoint `m` satisfying
   `2^s + 2^(s-1) + r_s <= m <= 2^(s+1) - 2`, add `w_m / (16^(r_s) + 1)` at
   indices `m - r_s` and `m`
   ([CancellingDipoleCountermodel.lean](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean)).
   - **Single-span odd polynomial denominators `O(n^(13 + 2K + 4))`:** Both
     `m - r_s` and `m` lie strictly inside `[2^s + 2^(s-1), 2^(s+1) - 2]`, so
     any index `n` in `[2^s, 2^(s+1))` receives dipole terms only with the
     **single** odd denominator `16^(r_s) + 1 = Theta((2^s)^(2K + 4)) = Theta(n^(2K + 4))`.
     Since `den(F(n)) = O(n^13)` is odd, `den(c_n^hyb) = O(n^(13 + 2K + 4))` is
     odd for every `n >= 0`.
   - **Exact integer collapse and `(17-Grid)` inheritance at every `N = 2^s`:**
     Every dipole from `s' < s` has `m <= 2^s - 2` and contributes
     `w_m * 16^(2^s - m) in Z` to `W_(2^s)^hyb`, while no dipole from `s' >= s`
     has started (`m - r_(s') >= 2^s + 2^(s-1)`). Thus `W_(2^s)^hyb - W_(2^s)^F in Z`
     at **every** `s >= 0`, preserving `den(W_(2^s)^hyb) = den(W_(2^s)^F)`, the
     multiplicative period, all shifted fractional phases
     `fract(16^t * W_(2^s)^hyb) = fract(16^t * W_(2^s)^F)`, and `F`'s nearby-anchor
     `(17-Grid)` discrepancy (§`Both resources alone do not supply selected target hits`)
     verbatim.
   - **Quantitative `(DS)` for every `s >= 32` and strict `K`-monotonicity:**
     From §`Both resources alone do not supply selected target hits`,
     `E_F(N) = integral_(9/8)^infty (N + u)^(-2) dmu_F(u)` with `mu_F >= 0` and
     `16 w(t) >= 14` on `[1, 9]`, so `mu_F([9/8, 2]) >= 49/8192 > 0`. For
     `u in [9/8, 2]` and `N = 2^s >= 4` (`u/N <= 1/2`), pairing consecutive terms
     of the alternating Taylor tail after `K_h = 4h - 1` gives
     `d_(4h-1)^F(2^s) >= 2h * (9/8)^(4h) * (2^s)^(-4h - 2) * mu_F([9/8, 2]) >= (49/4096) * (2^s)^(-4h - 2)`,
     hence `epsilon_F(2^s, j) = 16^j * d_(4h-1)^F(2^s) >= (49/4096) * 4^(-s)` for
     all `s >= 32` and `j in J_s`. Meanwhile, for `w_m in {0, ..., 15}`, future
     dipoles add `0 < R_s <= 16^(-max(2^(s-1), 2^(s_0 - 1)))` to `E_F(2^s)`;
     choosing `s_0(K) >= 64` ensures `0 < 16^j * R_s < (49/8192) * 4^(-max(s, s_0)) <= epsilon_F(2^s, j) / 2`
     for **every** `s >= 32` (both `32 <= s < s_0` and `s >= s_0`), preserving
     `0 < epsilon_F(2^s, j) - 16^j * R_s < 2^(-s/4)`. Likewise, from
     `(-1)^i Delta^i F(n) = integral_0^1 z^(8n) (1 - z^8)^i K_F(z) dz` with
     `K_F(z) >= (15/16)*(1 - z)` (`m4-rational-forcing.md`), Beta-integral bounds
     give `(-1)^i Delta^i F(n) >= c_K * (n + 1)^(-K - 2)` for `0 <= i <= K`, while
     `|Delta^i(c^hyb - F)(n)| <= 2^i * 30 / (16^(r_s) + 1) = O(n^(-2K - 4))`;
     increasing `s_0(K)` makes `(-1)^i Delta^i c_n^hyb > 0` for all `0 <= i <= K`
     and all `n >= 0`.
   - **Branch 1 (Irrational permanent avoidance):** Place one unit weight
     `w_(m_s) = 1` at `m_s = 2^s + 2^(s-1) + r_s` for each `s >= s_0(K)` (`0`
     elsewhere). Then `C^hyb = 32/21 + sum_(s>=s_0) 16^(-m_s)` is irrational by
     unbounded zero-run gaps `m_(s+1) - m_s > 2^s`. At every `n >= 0`, active
     dipoles (`m_s > n`) contribute `0 <= sigma_n < sum_(t>=1) 16^(-t) = 1/15`;
     combining with `31/350 < y_(n+1)^F < 11/21` (`m4-rational-forcing.md`) gives
     `y_(n+1)^hyb = y_(n+1)^F + sigma_n in (31/350, 62/105) subset (0, 3/4)`
     with no wrap across `1`, permanently avoiding `(3/4, 7/8)` at all `n >= 0`.
   - **Branch 2 (`V`-true universal visitation with 0 dyadic permitted-shift hits):**
     Choose weights `w_m in {0, ..., 15}` on `[2^s + 2^(s-1) + r_s, 2^(s+1) - 2]`
     (`s >= s_0(K)`) concatenating every finite hexadecimal word infinitely often
     (zeros outside those windows prevent `15`-tails). Then `Delta = sum w_m * 16^(-m)`
     is hexadecimally disjunctive, so `fract(16^n * Delta)` visits every open
     subinterval of `[0, 1]` arbitrarily late. By rational-affine invariance
     (`AffineOrbit.hitsOpenIntervals_late_rat_affine_iff` with `r = 1`, `s = 32/21`),
     `C^hyb = 32/21 + Delta` also has universal late open-interval visitation,
     and since `E^hyb(n) -> 0`, `y_(n+1)^hyb = fract(16^n * C^hyb - E^hyb(n))`
     satisfies the full contract `V` (`hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero`)
     while still missing `(3/4, 7/8)` at 100% of permitted shifts `j in J_s` at
     every dyadic anchor `N = 2^s` (`s >= 64`).

#### 3. Wall-C dyadic-anchor rigidity (resolving Astra's rational-perturbation test)

Both Model II and Astra's sparse pair construction rely on `W_(2^s)^G - W_(2^s)^F in Z`
via piecewise/sparse perturbations outside `Q(n)`. Testing Astra's proposed
Wall-C restriction—whether a fixed finite-pole rational perturbation
`R(n) = sum_(r=1)^(8B) c_r / (8n + r)` (`c_r in Q`) can achieve
`W_(2^s)^R = sum_(n=0)^(2^s) 16^(2^s - n) R(n) in Z` for infinitely many `s`
while having irrational sum—yields an unconditional rigidity theorem:

**Theorem (Wall-C Dyadic-Anchor Rigidity for `8n + r` Simple-Pole Forcing, paper proof).** *Let
`R(n) = sum_(r=1)^(8B) c_r / (8n + r)` (`c_r in Q`, `B >= 1`). If
`log den(W_(2^s)^R) = o(2^s)` along any infinite sequence of dyadic exponents
`s -> infinity`, then every shift-orbit invariant
`rho_r := sum_(k=0)^(B-1) 16^k c_(r + 8k)` (`1 <= r <= 8`) vanishes, so
`R(n) = 16 T(n) - T(n+1)` telescopes rationally and
`sum_(n>=0) 16^(-n) R(n) = 16 T(0) in Q`. If in addition `den(W_(2^s)^R) = O(1)`
(in particular if `W_(2^s)^R in Z`) for infinitely many `s`, then `R = 0` identically.*

*Proof.* Partition `{1, ..., 8B}` into exactly four strata indexed by
`a := min(v_2(r), 3) in {0, 1, 2, 3}`:
- `a = 0`: `r` odd (`r_0 in {1, 3, 5, 7}`),
- `a = 1`: `r = 2, 6 mod 8` (`r_0 in {2, 6}`),
- `a = 2`: `r = 4 mod 8` (`r_0 = 4`),
- `a = 3`: `r = 0 mod 8` (`r_0 = 8`).

Note that for each base offset `r_0 in {1, ..., 8}`, setting `t_(B-1) = 0` and
solving backwards via `t_(k-1) = 16 t_k - c_(r_0 + 8k)` (`1 <= k <= B - 1`) gives
`sum_(k=0)^(B-1) c_(r_0 + 8k) / (8n + r_0 + 8k) = 16 T_(r_0)(n) - T_(r_0)(n+1) + rho_(r_0) / (8n + r_0)`
with `T_(r_0)(n) = sum_(k=0)^(B-2) t_k / (8n + r_0 + 8k)` (supported on offsets
`<= 8(B - 1)`). Thus whenever `rho_(r_0) = 0`, that entire orbit telescopes at
`N = 2^s` into `16^(N+1) T_(r_0)(0) - T_(r_0)(N+1)`, whose denominator primes are
confined to a fixed finite set (from `t_k` and `T_(r_0)(0)`) together with
divisors of `prod_(u=1)^(8B) (8N + u)`—at most `O(B s)` primes of total
logarithmic weight `O(B s^2) = o(2^s)`.

Induct on `a = 0, 1, 2, 3`. Assume `rho_(r_0) = 0` for all orbits with stratum
`< a`, and let `m_a := ceil(8B / 2^a) + 2`. For large `s`, consider odd primes
`p` in the band `I_(s,a) := (2^(s - a + 2) + m_a, 2^(s - a + 3) - m_a]`:
1. *Higher strata `a' > a` do not interfere:* Here `a <= 2` and `a' in {a+1, ..., 3}`,
   so `2^(a') | 8` and `2^(a') | r`, hence `2^(a') | (8n + r)`. If an odd prime
   `p in I_(s,a)` divided `8n + r`, then `8n + r >= 2^(a') p >= 2^(a+1) p > 8 * 2^s + 8B`,
   impossible for `0 <= n <= 2^s` and `1 <= r <= 8B`.
2. *Unique pole isolation in stratum `a`:* For `r` in stratum `a`, `2^a | gcd(8, r)`
   and `(8n + r) / 2^a = 2^(3-a) n + (r / 2^a) <= 2^(3-a) * 2^s + (8B / 2^a) < 2 p`.
   Thus an odd prime `p in I_(s,a)` divides `8n + r` iff `2^(3-a) n + (r / 2^a) = p`,
   i.e., `8n + r = 2^a p`. Fixing the progression `p mod 2^(3-a)` (odd mod `8` for
   `a = 0`, odd mod `4` for `a = 1`, all odd `p` for `a = 2, 3`) selects a unique
   base offset `r_0 in {1, ..., 8}` of stratum `a`; setting
   `n_0 := (2^a p - r_0) / 8` and `n_k := n_0 - k` (`0 <= k <= B - 1`), the band
   margins ensure `0 <= n_k <= 2^s` for every `0 <= k <= B - 1`, and
   `16^(2^s - n_k) = 16^(2^s - n_0) * 16^k`.
3. *Compression congruence:* Excluding the `O(B s)` boundary/coefficient primes
   from strata `< a` and `c_r` denominators, multiplying `W_(2^s)^R` by `2^a p` gives
   `2^a p * W_(2^s)^R = 16^(2^s - n_0) * rho_(r_0) (mod p)`.
   By PNT in progressions mod `8`, each selected progression in `I_(s,a)` has
   `sum log p = Theta(2^s)`, whereas excluded primes have weight `O(B s^2) = o(2^s)`.
   Under `log den(W_(2^s)^R) = o(2^s)` along an infinite subsequence `s_i -> infinity`,
   infinitely many primes `p` cannot divide `den(W_(2^(s_i))^R)`, forcing `rho_(r_0) = 0`.

Once all eight `rho_(r_0) = 0`, `W_(2^s)^R = 16^(2^s + 1) T(0) - T(2^s + 1)` with
`T(infty) = 0`. Suppose `den(W_(2^s)^R) <= D_0` along an infinite subsequence of
`s` and `T != 0`. Put `q_s := den(W_(2^s)^R) <= D_0` and `d := den(T(0))`. Then
`T(2^s + 1) = 16^(2^s + 1) T(0) - W_(2^s)^R in (1 / (d * q_s)) * Z`. Because a
nonzero rational function has only finitely many zeros, `T(2^s + 1) != 0` for all
sufficiently large `s`, forcing `|T(2^s + 1)| >= 1 / (d * q_s) >= 1 / (d * D_0)`
along that subsequence, contradicting `T(2^s + 1) -> 0`. Hence `T = 0` and
`R = 0`. QED.

#### 4. Receipts and verification limits

- Frozen Carbon rational checker `/tmp/pi-m4-cycle1-carbon-20261225/checker.py`
  (SHA-256 `91d3086467b983285832cd0aac1aa29728d26f62a9925acd4e88c677392bcddd`)
  and `receipt.txt` (SHA-256 `130468aab8b34f53c698565378b72ea723a32f3131b3bf815f3405db133352a5`,
  exit 0): verifies 40 exact 13-pole `wallCFModelRat` identities, 61 exact
  BBP-denominator coprime-numerator checks (`n = 0..60`, target near `1/8`,
  largest observed search offset `max_gap = 64` for those targets),
  257 positivity/odd-denominator/Branch-1 avoidance checks on miniature
  block-constant spans `r = max(2, s - 2)` (`s = 3..7`), 4 mid-block
  `(3/4, 7/8)` visits in Branch 2 alongside 240 exact dyadic-anchor integer-collapse
  and fractional-orbit identities (`s = 3..8`, `t = 0..39`), and 747 single-dipole
  `K`-monotonicity checks (`K = 0, 1, 2` at `m = 224, r = 16`). Note: `checker.py`
  exercises finite algebraic/rational fixtures only; the asymptotic `N_0` / `s_0(K)`
  thresholds, overlapping-dipole `O(n^(-2K-4))` bounds, and two-way Lean margin
  theorems are established by the proofs above and in `DyadicComparison.lean`
  respectively.
- Frozen Wall-C dyadic rigidity checker `/tmp/pi-m4-cycle1-synthesis-20261225/verify_wallc_rigidity.py`
  (SHA-256 `139b4b7ea06bd0a758cc171aef8b76b0a0e963f32104a7ea511b158502d8b266`)
  and `receipt.txt` (SHA-256 `c8c612c93493a8bc4a5ba7d668f91635a20f0c7beaa4a64b685a96497bbbd476`,
  exit 0): verifies 37 exact 4-stratum prime-survival divisibilities at `N = 64`,
  7/7 multi-stratum Stratum-3 prime survivals at `N = 128`, and 4 exact rational
  telescoper non-integrality checks.
- Independent Astra exploration packet `/tmp/pi-m4-cycle1-astra-20261225/`
  (`assignment.md` `f3813e81...`, `full_packet.md` `39da8577...`, `response.md`
  `a17648d1...`, session `01a2aacd-a1ae-76c0-9ea9-d964d33fc5fa`, `gpt-6.3-astra`).
- Models I & II and the Wall-C dyadic rigidity theorem are paper arguments with
  finite exact rational fixtures, not Lean declarations; the six new
  equivalences/transfers in `DyadicComparison.lean` are kernel-checked in Lean.
  Neither discharges `V` or selected-time placement for `pi`.
