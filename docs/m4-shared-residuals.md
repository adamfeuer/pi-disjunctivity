# M4: shared tails, primitive lattices and a conditioned triple

Research checkpoint, 2026-11-26; independent review complete. The positive result
constructs three actual degree-two Pade vectors with safe slopes, coefficient
heights exp(2L+o(L)) and primitive evaluated denominator gcd one. This removes
a specific obstruction that every pair retains at the larger budget
16^L times a fixed polynomial. The remaining real separation from a forbidden
tail set is unproved. All results here are paper mathematics, not Lean exports
or M4 acceptance; the exact [V contract](proof-plan.md#5-prove-the-missing-universal-visitation-theorem)
is unchanged.

The explicit diagnostic is the closed omitted-F set

    C={sum_(j>=1) d_j/16^j : d_j in {0,...,14}}.

Its hull is [0,14/15]; c*=1/15 is an allowed point strictly inside that hull.
An enclosure of 16^s*pi disjoint from Z+C would certify a later F occurrence.
This is only a test case for the arbitrary-word target. An actual recurrence
visit also needs the checked B3 error bound and a suitable interior margin.

## Correlated moment bounds contain one exact scalar

Use the [signed-evaluation notation](m4-signed-evaluation.md) at L>=2: local
moments c=A(L-1), b=A(L), a=A(L+1), Delta=ca-b^2>0, monic orthogonal
p1(t)=t-mu and p2(t)=t^2-s0*t+t0, and

    h1=Delta/c, C0=p2(16), D0=p1(16),
    K_j=integral p_j(t)^2/(16-t) d rho_L,
    d rho_L=t^(L-1)*w(t)dt.

The constants satisfy 225<C0<256 and 15<D0<16. Orthogonality gives the
three-term identity p2(t)=(t-(s0-mu))*p1(t)-h1/c. Writing
I0=integral 1/(16-t) d rho_L, one obtains

    K1/D0=D0*I0-c,
    K2/C0=(16-s0+mu)*K1/D0-(h1/c)*I0,
    C0=(16-s0+mu)*D0-h1/c.

Eliminating I0 proves

    C0^2*K1-D0^2*K2=C0*D0*h1.                             (1)

Thus, with Z=K2/C0^2 and kappa(eta)=h1*eta/[C0*(C0-eta*D0)],

    F_L(eta)=Z-kappa(eta),
    rho(eta)=rho(0)+kappa(eta),
    x=16^(L-2)*pi=rho(0)+Z.                              (2)

Two slopes do not give independent remainder variables. Bounds l_j<K_j<u_j
instead give their correlated scalar intersection

    I_L=[l2/C0^2,u2/C0^2]
       intersect [(l1-(D0/C0)*h1)/D0^2,
                  (u1-(D0/C0)*h1)/D0^2].                 (3)

Using the correlation can improve the enclosure. Scalar dependence is not a
theorem against useful simultaneous approximation or improved precision/cost.

## The pair lattice and its necessary common factor

For actual integer Pade vectors Q_i, write V_i=256u_i0+16u_i1+u_i2!=0,
W_i=16b*u_i1+(16c+b)*u_i2 and

    rho_i=(S_L-W_i/V_i)/256=b_i/a_i reduced, a_i>0,
    R_i=a_i*x-b_i.

A common integer part k gives J_i=a_i*k-b_i and R_i-J_i=a_i*tau. With
g=gcd(a1,a2), the integer solutions of the cross-relation are exactly

    a2*J1-a1*J2=a1*b2-a2*b1,
    (J1,J2)=(-b1,-b2)+t*(a1/g,a2/g), t in Z.              (4)

They correspond to k=t/g. The full lattice also retains
J_i=-b_i modulo a_i, equivalent to t=0 modulo g. Dropping this condition
introduces false fractional candidates for the integer part. With it and the
same tau in C retained, the residual condition is exactly x in Z+C. Any
additional finite-prefix condition on k must also be retained.

Put q=den(S_L) and D=lcm(den(A(L)),den(A(L-1))). The
[actual evaluated divisibility](m4-prime-compression.md) q | D*V_i*a_i gives

    q/gcd(q,D*lcm(abs V1,abs V2)) divides g,
    g >= q/[273^2*D*height(Q_1)*height(Q_2)].               (5)

This follows prime by prime, then uses abs(V_i)<=273*height(Q_i).
Since log q=6L+o(L), the budget height(Q_i)<=16^L*poly(L) forces
log g>=(6-2*log 16)*L+o(L), with positive coefficient. This is a joint
constraint, not just a large individual denominator.

Every open interval of width greater than 1/g contains a point c*+t/g.
Such a point in rho(0)+interior(I_L) satisfies the same correlated moment
bounds and both integer residual equations with the single allowed tail c*.
It need not satisfy the omitted common-integer congruence. Every fixed order
of the existing moment bounds eventually has this issue: its endpoints are
rational functions of L, their intersection has strict interior containing
the actual scalar, and their eventual ordering is fixed. The positive
intersection width therefore decays at most polynomially, whereas 1/g
decays exponentially. The exact individual bound width at moment order r is

    integral p_j(t)^2*(1-t)^r d rho_L / (240*15^r).

Increasing r can give arbitrarily small widths; widths below 1/g are not
excluded. Their cost and actual separation from Z+C remain missing. This
obstruction applies only to the relaxed lattice in (4). The full nonconvex
set has genuine gaps, for example (7/120,1/16), that its hull loses.

Products of these residuals add no bound by themselves: the quadratic identity

    R1*R2-J1*J2=tau*(a1*J2+a2*J1)+a1*a2*tau^2

holds automatically at every relaxed witness. The earlier Hankel expressions
are affine in their common initial value. A new integral inequality or separate
pi-squared approximation could still improve a costed scalar enclosure; that
possibility is not ruled out by these algebraic observations.

## Three conditioned actual vectors with gcd one

The pair obstruction can be removed constructively. Write S_L=P/q reduced;
q is odd, and every whole prime-power factor of q is at most B=8L+6 because
q divides the odd part of lcm(1,...,8L+6).

First obtain quantitative safe evaluation coordinates. Set

    w0=-16b*s0+(16c+b)*t0, w1=b^2/c,
    r(eta)=(w0+eta*w1)/(C0-eta*D0).

Then W/V=r(eta), and C0*w1+D0*w0=-256h1 gives r'(eta)<0.
The interval J_L=(r(1),r(-1)) corresponds precisely to -1<eta<1 and has width

    w_L=512h1/(C0^2-D0^2)>0.                              (6)

Its midpoint m_L, its width and its reciprocal are fixed rational functions
of L, with polynomially bounded numerator/denominator sizes. This supplies
the cost of conditioning, beyond mere positivity of the width.

Partition whole prime-power factors of q into three products q_1*q_2*q_3=q
by always assigning the next factor to a smallest current product. The q_i
are pairwise coprime and max q_i<=B*q^(1/3): before the last factor f of a
maximal final group is assigned, that group is at most (q/f)^(1/3), so its
final size is at most q^(1/3)*f^(2/3). Empty groups are allowed.

Choose distinct primes k_i>B and k_i>256/w_L, all polynomial in L.
Bertrand's theorem gives them in successive intervals above K,2K,4K for an
integer K exceeding both bounds, hence k_i<=8K. The exact pinned declaration
`Nat.exists_prime_lt_and_le_two_mul` was inspected in
`Mathlib/NumberTheory/Bertrand.lean`; no new Lean interface is claimed here.

Set V_i=k_i*q_i and Q_i^*=q/q_i. Choose W_i in the congruence class

    W_i = k_i*P*(Q_i^*)^(-1) mod (256*q_i)                 (7)

nearest to V_i*m_L. The inverse exists because Q_i^* is coprime to 256*q_i.
The spacing is 256*q_i, so abs(W_i/V_i-m_L)<=128/k_i<w_L/2. All three
ratios are strictly in J_L. The large actual numerator P is used modulo
256*q_i; it does not become an uncontrolled coefficient height.

The associated evaluations satisfy

    rho_i=[k_i*P-W_i*Q_i^*]/[256*k_i*q],
    a_i=den(rho_i) divides k_i*q/q_i.                     (8)

The first numerator is divisible by the full 256*q_i, retaining every prime
power. Since the k_i are distinct and greater than every prime dividing q,
the three upper denominators in (8) have gcd one; so do the a_i.

To realize these coordinates in the actual Pade family, solve its three linear
equations. The inverse is

    u0=[-b^2*V+(b-16c)*W]/[256*Delta],
    u1=[a*(16c+b)*V+(256c-a)*W]/[256*Delta],
    u2=[(16a-256b)*W-16ab*V]/[256*Delta].                  (9)

The matrix determinant is 256*Delta>0. Formula (9) satisfies
a*u0+b*u1+c*u2=0 and the prescribed V,W. The safe interval forces u0>0
and -1<eta<1. This inverse depends only on local rational moments; clearing
its denominators costs a polynomial in L. Also abs(W_i) is at most
k_i*q_i*abs(m_L)+128*q_i. Thus the resulting integer vectors have heights

    height(Q_i)<=poly(L)*q_i<=poly(L)*q^(1/3)
               =exp(2L+o(L))<16^L eventually.             (10)

Scaling or primitive coefficient reduction changes neither slope nor evaluated
ratio. Equations (8)-(10) prove the construction for every L>=2 and its eventual
height budget; no explicit asymptotic threshold is asserted.

For a triple with gcd(a1,a2,a3)=1, integer residuals and all cross-relations
define one rational k with each a_i*k integral. Bezout then forces k integral.
The false grid is gone. Together with (5), three is the smallest number that
can do this eventually under the stated height budget. No inexpensive Bezout
linear combination is claimed: using those coefficients to create another
auxiliary vector would require its own height analysis.

## What the positive construction still needs

Keeping a common tau in C still asks whether x belongs to Z+C. The actual
correlated scalar enclosure has not been placed in a gap, nor given a uniform
positive separation from that set. The triple removes an arithmetic defect
of a relaxed pair test; it does not prove this missing real-position estimate.
A useful next bound must exploit the common tail and actual moment data at a
favorable cost, not repeat denominator growth or cross-relations. The complete
arbitrary-interval, arbitrary-threshold V contract remains open.

## Evidence

The parent read both reports and checker sources, reconstructed the moment,
lattice and construction proofs, inspected the pinned Bertrand declaration
and reran both checkers, exit 0. Frozen files:

- `/tmp/pi-m4-coupled-tail-report-v3.md`, SHA-256
  `f9c556006112fca6a9c1861a5138332d60e5557540df0378813a195197044b5e`.
- `/tmp/pi-m4-coupled-tail-check-v1.py`, SHA-256
  `5dc5633d34564f4d2d59d62ac92e8c782da477d1b65290c5ee7b04ba8ee9a590`.
- `/tmp/pi-m4-coupled-tail-receipt-v1.json`, SHA-256
  `5b0f585af94205aa27f9ef545a6cbeeac0c0b227745b7a97dcb844a6d4b5aab2`.
- `/tmp/pi-m4-three-residual-report-v1.md`, SHA-256
  `5ec2c752dade8551042a62b571eea5bc5a1adbffc40f08dcc5eb7536a3b4b8b4`.
- `/tmp/pi-m4-three-residual-check-v1.py`, SHA-256
  `b3279f0d8c553992b0c88edb44593c05231428467ff9f1913f6c8958b6fe0ca6`.
- `/tmp/pi-m4-three-residual-receipt-v1.json`, SHA-256
  `58b4733b22257a1df5916db59fe902353550592985de5dafefcd59332d94456a`.

The pair checker covers 95 moment identities, 570 joint divisibilities,
3,990 lattice points, 475 common moment intervals and 2,699 relaxed witnesses.
The triple checker constructs 78 safe actual vectors at 26 anchors, verifying
all full congruences, denominator divisibilities and gcd-one triples. These
finite diagnostics compute no pi digits and do not certify the universal
arguments. Report v3 only corrects v2's phrase "interior point": C has empty
interior; the chosen point lies inside its hull. Both versions are preserved.
The [review record](agy-reports/m4-continuation-review.md) owns independent
criticism and evidence limits. No production Lean, audit or pin changes.

## Quadratic periods and equal-cutoff enclosures

The earlier suggestion to use an independent pi-squared approximation has
a concrete test. Retain A and S_m, and define

```text
B(n)=16/(8n+1)^2-16/(8n+2)^2-8/(8n+3)^2-16/(8n+4)^2
     -4/(8n+5)^2-4/(8n+6)^2+2/(8n+7)^2,
T_m=sum_(k=0)^m 16^(m-k)*B(k),
F_m=sum_(r>=1)16^(-r)*B(m+r).
```

The [archived dilogarithm identity](m4-prime-defect-boundary.md#the-logarithmic-and-dilogarithmic-periods)
gives T_m=16^m*pi^2-F_m. Explicitly, expand
-(1/2)*Li_2(1/2)+Li_2(z_+)+Li_2(z_-)=pi^2/16, with
z_+=(1+i)/2 and z_-=(1-i)/2, in absolutely convergent series. Grouping
exponents modulo eight gives coefficients
16*(z_+^r+z_-^r-2*1_(2 divides r)*2^(-r/2)), exactly the seven above,
with residue-eight coefficient zero. This series has the special value of
the Cauchy square of the A-series, but different coefficients. The latter's
convolution is

```text
(A*A)(n)=2*sum_r c_r*H_r(n)*A(n+r/8),
H_r(n)=sum_(j=0)^n 1/(8j+r),  (c_1,c_4,c_5,c_6)=(4,-2,-1,-1),
```

by 1/(uv)=(1/u+1/v)/(u+v). Harmonic terms in that convolution do not
invalidate the distinct special-value identity.

For every n>=1, B(n)<0. Put x=8n and u=x-8>=0. The inequality
16/(x+1)^2-16/(x+2)^2<8/(x+3)^2 follows from the positive polynomial
u^4+34u^3+415u^2+2100u+3502. Also 2/(x+7)^2<4/(x+6)^2, and the remaining
terms are negative. Thus F_m<0 and T_m>16^m*pi^2 for every m>=0.
The sum of absolute coefficients is 66, so
|F_m|<=66/(15*(8m+9)^2). For the original positive tail,

```text
E_m=integral_0^1 t^(8m+8)*P_A(t)/(16-t^8) dt,
P_A(t)=(1-t)*(4+4t+4t^2+2t^3+t^4).
```

The last factor is at most 16-t^8 on [0,1], giving
0<E_m<=1/((8m+9)*(8m+10))<1/(8m+9)^2. Rational coefficient asymptotics
and geometric domination give m^2*E_m ->1/64 and m^2*F_m ->-1/32.

At the **same cutoff m**, define approximants to x=16^s*pi by

```text
L_(s,m)=16^(s-m)*S_m,
Q_(s,m)=16^s*sqrt(16^(-m)*T_m).
```

They satisfy L<x<Q, with exact errors

```text
x-L=16^(s-m)*E_m,
Q-x=16^(s-m)*(-F_m)/(sqrt(16^(-m)*T_m)+pi)
    <(11/15)*16^(s-m)/(8m+9)^2.
```

Their error ratio tends to 1/pi, independently of the scale s. In
particular sqrt(T_(2n)) and 16^(-n)*S_(2n) both approximate 16^n*pi
with error of order 16^(-n)/n^2. Comparing only with S_n would mistake
a longer cutoff for an improved exponential approximation rate.

There is an arithmetic cost. For every odd prime 4m+6<p<=8m+1, exactly
one denominator among B(0),...,B(m) equals p and none is a higher multiple.
Its coefficient is 16,-8,-4 or 2, a p-unit, so v_p(T_m)=-2. If P_m is
the product of these primes, P_m^2 divides den(T_m). The already assessed
ordinary PNT gives log den(T_m)>=8m+o(m), versus the archived
log den(S_m)=6m+o(m). At m=2n, the displayed primitive quadratic for
sqrt(T_(2n)) has denominator coefficient at least exp(16n+o(n)); the
rational lower approximant has denominator at most
exp((12+log16)*n+o(n)). This compares the displayed representations, not
every possible approximation. Irreducibility is not asserted; a factorization
could change the minimal polynomial's cost.

The mixed period cancels one leading term:

```text
B(n)+2A(n)=45/(256*n^3)+O(n^(-4)),
F_m+2E_m ~3/(256*m^3).
```

Consequently -1+sqrt(1+16^(-m)*(T_m+2S_m)) approximates pi with error
of order 16^(-m)/m^3. This improves one inverse power, not the exponential
rate. For arbitrary integral u,v, the exact scalar consumer is

```text
W_m=u*S_m+v*T_m,
v*16^(m-2s)*x^2+u*16^(m-s)*x-W_m=u*E_m+v*F_m.
```

An inverse-image enclosure requires a selected monotone real branch and a
derivative lower bound. At m=2s its linear coefficient is u*16^s, whose
scale must be charged. For v!=0 and a fresh prime not dividing v,
v_p(W_m)=-2 because v_p(S_m)>=-1. Hence
log den(W_m)>=2*log(P_m)-2*log|v|. Fixed coefficients retain the lower
exponent 8m; this bound alone does not settle varying coefficients.

A model limits the coarse inference. Let the archived positive avoiding
forcing be F, with sum F(n)/16^n=q=32/21 and leading coefficient 15/64.
Put

```text
u(n)=(1138/1323)/(8n+1)^2-(3784/1323)/(8n+2)^2,
B_model(n)=16*u(n)-u(n+1).
```

Since u(0)=q^2/16 and the two coefficients sum to -2, telescoping gives
sum B_model(n)/16^n=q^2 and B_model(n)+2F(n)=O(n^(-3)). Thus a squared
period and leading cancellation alone do not force visits. This model loses
irrationality, the exact four-pole A and the actual seven-residue B; it is
not a counterexample to a claim retaining those hypotheses.

Finally, if S_n=M_n+theta_n with M_n integral and theta_n=y_(n+1), then
fract(S_n^2)=fract(2*M_n*theta_n+theta_n^2). The integer part cannot be
discarded. In addition,

```text
T_(2n)-S_n^2=2*16^n*pi*E_n-E_n^2-F_(2n)
            ~pi*16^n/(32*n^2).
```

Its growth prevents inferring circular closeness from E_n tending to zero.
The actual inverse-image enclosure still needs separation from Z+C_w at
selected late scales to exclude a word-avoiding tail set. No such placement
result follows from the improved width, period relation or denominator cost.

### Varying primitive coefficients retain an odd divisor

For natural m and primitive integers u,v with v!=0, write
W_m=u*S_m+v*T_m=r/a reduced, a>0. When W_m=0 use r=0,a=1. Let
P_split and P_inert be the products of primes in (4m+6,8m+1] congruent
to 1 and 3 modulo 4 respectively, with empty products equal to 1. Then

```text
D_m=P_split*P_inert^2 divides a*v.
```

Indeed, at a split prime the unique p denominator occurs in both prefixes,
and B's coefficient is four times A's. Thus for a p-unit integer h and
p-integral sigma,tau,

```text
S_m=h/p+sigma,   T_m=4h/p^2+tau.
```

At an inert prime S_m is p-integral and v_p(T_m)=-2. Put j=v_p(v).
If j>=1, primitiveness forces u to be a p-unit. The complete cases are:

| Class | j | Additional condition | v_p(a*v) |
| --- | --- | --- | --- |
| Split | 0 | none | 2 |
| Split | 1 | u+4(v/p) nonzero modulo p | 2 |
| Split | 1 | u+4(v/p)=0 modulo p | 1 |
| Split | >=2 | none | j+1 |
| Inert | 0 or 1 | none | 2 |
| Inert | >=2 | none | j |

For the exceptional split row, the nonintegral term is
h*(u+4(v/p))/p; the other terms are integral. This includes arbitrarily
high cancellation and W_m=0. The other rows follow by the unique least
valuation. The stated divisor follows prime by prime.

At m=2s, the cleared polynomial and its exact content are

```text
Q(X)=a*v*X^2+a*u*16^s*X-r,
g=gcd(|a*v|,|a*u*16^s|,|r|)=gcd(|v|,16^s,|r|).
```

Reducedness of r/a and gcd(u,v)=1 prove the equality, including r=0.
Thus g is a power of two and D_m divides the nonzero leading coefficient
a*v/g of Q_prim=Q/g. The already assessed
[fixed-modulus PNT](m4-prime-compression.md#the-evaluated-denominator-exponent)
gives log P_split=log P_inert=2m+o(m), hence log D_m=6m+o(m).
This lower budget bound is uniform in varying u,v. It matches the exponential
scale of the linear prefix's odd denominator, not its complete height.
A joint synthetic local fixture attains the divisor exactly; it does not
claim attainment by actual BBP prefixes.

Clearing factors cancel from the normalized error comparison. With
x=16^s*pi, epsilon_m=u*E_m+v*F_m and d=u+2v*pi,

```text
Q_prim(x)=(a/g)*epsilon_m,
Q_prim'(x)=(a/g)*16^s*d.
```

Set alpha=16^(-m)*S_m and beta=16^(-m)*T_m. The actual bracket gives
0<alpha<pi and beta>pi^2, so

```text
Delta=u^2+4v*16^(-m)*W_m
     =(u+2v*alpha)^2+4v^2*(beta-alpha^2)>0.
z=(-u+sign(d)*sqrt(Delta))/(2v),   xi=16^s*z.
```

Irrationality gives d!=0, not a uniform lower bound as coefficients vary.
Here xi is the root selected by the sign of Q_prim'(x). Its exact error is

```text
|x-xi|=2*16^(s-m)*|epsilon_m|/(|d|+sqrt(Delta)),
|x-xi|/(x-L_(s,m))
  =2*|u*E_m+v*F_m|/(E_m*(|u+2v*pi|+sqrt(Delta))).
```

For fixed u,v this ratio tends to |u-2v|/|u+2v*pi|. The divisor does
not lower-bound that ratio for varying coefficients. A certified inverse
interval must control the derivative throughout its selected branch.
Complete coefficient height also includes a*u*16^s/g and r/g; no optimal
accuracy-versus-height comparison follows from the leading coefficient alone.

At W_m=0, the polynomial factors into X and a primitive linear factor
(v/g)X+u*16^s/g. The zero root loses the divisor; the nonzero root
xi=16^s*T_m/S_m retains it. Positivity of A and negativity of B past zero
give 16^(-m)*S_m>=47/15>3 and 16^(-m)*T_m<=12104/1225<10. Thus
T_m/S_m<10/3<2*pi, and that nonzero root is the selected branch for either
sign of v. Its error ratio to the direct
linear lower approximation tends to 1+2/pi. This special reducible boundary
does not classify factors of general quadratics.

### Rational roots retain the same selection problem

Factorization cannot simply be excluded. At fixed m=2s put L=S_m/16^s
and T=T_m, so 0<L<x<sqrt(T). The rational polynomial before clearing is

```text
P_(u,v)(Z)=v*Z^2+u*16^s*Z-(u*S_m+v*T_m).
```

Every rational rho!=L is a root for exactly one projective rational pair,

```text
u/v=(T-rho^2)/(16^s*(rho-L)).
```

Take its reduced numerator and positive denominator as primitive u,v. The
other root is rho'=(L*rho-T)/(rho-L), and
P_(u,v)(Z)=v*(Z-rho)*(Z-rho'). The value rho=L is impossible because
T>L^2. When L<rho<sqrt(T), both coefficients u,v are positive and
rho'<0, so rho is the unique positive root on the selected branch.
Rational roots on that branch are therefore dense in the existing enclosure.
The special rho=0 case instead has W_m=0 and other root T/L; the cheap
zero root is not in the positive enclosure.

Evaluating at the actual x gives

```text
u*E_m+v*F_m=v*(x-rho)*(x-rho').
```

Choosing a rational root first thus retains its unknown distance from x
in the exact residual. Density supplies no height budget or actual placement.
This refutes universal irreducibility of the family, not every possible
minimum-root-height theorem. A useful quadratic consumer must couple the
actual coefficients, full height, tail combination, derivative and selected
root to a separation from Z+C_w. None of the three tests supplies that step.
All statements here remain paper mathematics; the continuation review owns
the exact artifacts, caller checks and separate criticism.


## An Apéry precision test for rational edits of the initialized orbit

Paper work at b936f6fa16dab51e59b02f44968d9b7a97097d20. No Lean declaration or acceptance. The goal is still: for every real 0≤a<b≤1 and every natural threshold N0, some n≥N0 has a<bbpRecurrence(n+1)<b for the original zero initialization. The approximation-order index below is independent of this orbit index.

### Source contract

Beukers, *A note on the irrationality of ζ(2) and ζ(3)* (1979), journal pp.268–270, Lemma 1 and Theorem 1, equations (4),(5), [DOI](https://doi.org/10.1112/blms/11.3.268). The [Zudilin-hosted Russian translation](https://www.math.ru.nl/~wzudilin/zw/Beukers79.pdf), PDF pp.1–3, preserves those equation numbers. Visually checked all three translated pages. The journal bibliographic record and publicly parsed English reproduction identify the original. The saved Beukers PDF is a translation, not an English journal facsimile. Jain–Tzermias, *Beukers' integrals and Apéry's recurrences* (2005), [journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL8/Tzermias/tzermias5.pdf), pp.1–4 (recurrence, initial conditions, Theorem 1.1 and signed integral). We write A for their b and B for their a. Waldschmidt, *Transcendence measures for exponentials and logarithms* (1978), [author-hosted PDF](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/JAustralMS25-1978-445-465.pdf), printed pp.445,452, definition and Corollary 3.2, both visually checked.

For natural r, set d_r=lcm(1,...,r), d_0=1, z=ζ(2)=π²/6. Both rational sequences solve, for r≥1,

    (r+1)² u_(r+1) = (11r²+11r+3)u_r+r²u_(r−1).
    (A_0,A_1)=(1,3); (B_0,B_1)=(0,5).

With P_r(x)=(1/r!)(d/dx)^r[x^r(1−x)^r],
the integral of (1−y)^r P_r(x)/(1−xy) on the unit square equals A_r z−B_r. After r integrations by parts it equals (−1)^r times the positive integral of ψ(x,y)^r/(1−xy), where ψ=xy(1−x)(1−y)/(1−xy). Values at the exceptional corner may be assigned arbitrarily for integration. The integrable majorant 1/(1−xy) has integral z, by its nonnegative geometric series. The source gives max ψ=γ=((√5−1)/2)^5 ≈0.09016994. Positivity in the interior and strict inequality to its maximum off the maximizing set give 0<(−1)^r(A_r z−B_r)≤z γ^r, strict upper bound for r>0. For example, fix xy=t²: (1−x)(1−y)≤(1−t)²; maximize t²(1−t)/(1+t) on the diagonal. Differentiation gives t²+t−1=0. Truncation away from the singular corner, integrability/domination or nonnegative summation, and vanishing boundary terms in partial integration must be justified in a formal port. A convergence claim alone does not implement this proof.

Expanding the original numerator, coefficients of x^i y^j are (−1)^(i+j) binom(r,i) binom(r+i,i) binom(r,j). The diagonal monomial integral is z−Σ_(k=1)^i 1/k²; an off-diagonal integral equals (H_i−H_j)/(i−j), H_i=Σ_(k=1)^i 1/k. Therefore A_r=Σ_i binom(r,i)^2 binom(r+i,i) is a positive integer and d_r² B_r an integer. This explains the stronger integrality used here; the JIS theorem initially represents both source coefficients as rationals. The PNT gives log d_r=r+o(r), in particular d_r≤3^r for sufficiently large r.

### Rational predictor and full conductor

Fix N≥0, T=16^N, W=Tπ. The rational center C_r=6T²B_r/A_r has actual full reduced denominator Q_r. Let D_r=d_r² A_r. Since D_r C_r is integral, Q_r divides D_r; this includes all dyadic factors. The signed integral enclosure of width 6T² z γ^r/A_r has cleared cost ≤6T² z d_r² γ^r, tending to zero when N→∞ and r≥cN with fixed c>2 log16/(log(1/γ)−2)=13.65608... (and for fixed N as r→∞). A fully rational interval useful in the tests is between C_r and C_(r+1). By the recurrence its signed Wronskian is

    A_r B_(r+1)−A_(r+1)B_r=5(−1)^r/(r+1)².

The initial determinant is 5 and each next determinant is the previous one times −r²/(r+1)². Signed errors place W² strictly between the centers. Their exact distance is

    ε_r=30 T²/[(r+1)² A_r A_(r+1)].

The error W²−C_r belongs to an interval of width ε_r incident to zero, with side (−1)^r. The rational endpoint difference is used as a *width* of this tail interval. It is not an additional center denominator: the exact lattice being tested is the one at C_r with its full reduced denominator Q_r. If a chosen center were moved, its denominator would have to be recomputed.

The recurrence and positivity give A_r≤12^r, A_(r+1)≥[11r/(r+1)] A_r for r≥1, hence A_(r+1)≥3·11^r/(r+1). All B_r/A_r lie between 0 and 5/3 (successive ratios are weighted averages of the previous two). Therefore D_r ε_r≤10T² d_r²/[(r+1)11^r]. This entirely rational width crosses Q_r ε_r<1/2 eventually whenever r≥16N and N→∞, and as r→∞ at fixed N. This uses PNT for d_r=e^(r+o(r)); using only the coarser 3^r would require a larger multiple of N. The coefficient bit lengths and the reduced center bit length are O(r+N), independent of the large uniform rejection constant below.

### Consecutive modular tests reject every bounded-height nonzero edit

Let h=k/g with integers g≥1,k≠0, retaining the *literal* rational edit, including its integer part. No reducedness assumption on k/g is needed. If both W² and (W+h)² share the quadratic lattice plus the same tail interval, then for x=(W+h)²−W²=2Wh+h²,

    ||Q_r x|| ≤ Q_r ε_r ,

where the left side denotes distance to Z. This test lets the shifted quadratic numerator be any integer over Q_r. Fix K=max(2,g,|k|), Y=1+N+log K. There exists an absolute C such that some 0≤r≤C Y has

    ||Q_r x|| > 2 Q_r ε_r.

Different h can require different r. The collection of tests through this bound rejects every nonzero rational edit of the stated height, including any subset chosen by unit constraints and a guarded finite-word condition. The factor two allows certification using rational error in the initialized evaluator. No numerically explicit value or practically small constant C is asserted.

**Proof.** Suppose the weaker inequalities ||Q_i x||≤2Q_i ε_i hold for i=s,...,L. Multiply each nearest integer by D_i/Q_i. This gives an integer t_i with |D_i x−t_i|≤2D_i ε_i, preserving the implication in the correct direction even if the product integer is no longer nearest. Write r_i=t_i/d_i². Then

    |A_i x−r_i|≤2A_i ε_i≤20 T² 11^(−i).

For s<i<L, d_(i+1)² times the Apéry recurrence defect of r at i is an integer (nested d_i). Because A_i x solves the recurrence, the integer's magnitude is bounded by 25740 (i+1)² T² (9/11)^i once d_(i+1)≤3^(i+1). Indeed the sum of absolute coefficients is ≤13(i+1)² and each error is ≤20 T² 11^(1−i). Choose s bounded by an absolute constant times 1+N, sufficiently large that the bound is <1 at every i≥s and the lcm bound holds. Every interior defect is then zero. Consequently r_i=c A_i+e B_i throughout [s,L] for rational c,e, solved from the first two rows. Their determinant is 5(−1)^s/(s+1)². Both denominators divide F=5d_(s+1)^4. This conservative common multiple clears the products in Cramer's rule. From |x|≤8TK+K², A_i≤12^i, |B_i|≤2A_i, and |r_i|≤A_i |x|+20T²11^(−i), we obtain

    log max(16,F,|c|,|e|) = O(Y).

Here constants are absolute; only indices s,s+1 enter this height bound. At the far endpoint L, the bound for r_L and the adjacent signed enclosure for B_L/A_L give

    |x−c−e z| ≤ 20T²11^(−L)/A_L + |e| ε_L/(6T²)
                ≤ exp(O(Y)) 11^(−L).

Form the integer polynomial P(X)=6g² F[2T(k/g)X+(k/g)²−c−e X²/6]. Its linear coefficient 12gFkT is nonzero. Degree ≤2, and log max(16,height P)=O(Y). Waldschmidt's degree-2 specialization gives log |P(π)|≥−2^41(log max(16,height P)+2 log2)(1+log2). The endpoint upper bound, including factor 6g²F, is exp(O(Y)−L log11). A sufficiently large absolute multiple L of Y makes this upper bound strictly less than the source lower bound. This contradicts simultaneous survival and proves the finite-index statement. This is an existence bound with an unspecified starting threshold for the lcm estimate. In the qualitative version no quantitative measure is necessary: eventual exact recurrence would imply x=c+ez in the limit, contrary to transcendence of π for h≠0. Applying the qualitative argument after any fixed starting index yields infinitely many rejecting tests. A general real x passing all sufficiently late tests must lie in Q+Qz; we have not proved a converse for all rational coefficients.

For actual evaluation, let L_R=16^(N−R) S_R, R≥N, from the original zero entry, including its integer part. From the reviewed positive linear tail, 0<W−L_R<δ_R=16^(N−R)/[(8R+9)(8R+10)]. At xhat=2L_R h+h² the strict *rational* certificate is

    ||Q_r xhat||−2Q_r |h|δ_R > Q_r ε_r.

A rejecting index with slack two is certifiable when 4|h|δ_R<ε_r: one evaluation error transfers from W to its rational center and the second pays for certification. Since ε_r≥30T²/[(r+1)²12^(2r+1)], R=O(1+N+r+log K) suffices. The initialized prefix is rational, including all partial numerators, denominator factors and entire integer part. This evaluation does not replace W by its fractional part. The certificate uses no assumption about digits of π. It also does not permit a coarse quarter-scale approximation without charging the amplified error. The arithmetic length of any such individual input or test is O(N+r+log K) bits (prefix denominator bounded by the lcm through 8R+8 and possible rescaling by 16^(R−N)); enumerating all k may require exponentially many individual tests. A coherent raw edit multiplied by 16^(N−n0) may have an additional integer part; use that actual lifted k, never identify edits modulo 1 in the square test.

### Finite word-conditioned test and first missing implication

At N=15,30 use the three physically aligned initialized heads S_N, −Shat_N, P_(2N/15) from the reviewed Pschill construction. All old cutoffs are N here, so no raw-vs-output integer lift is lost. Set g equal to the actual gcd of the three full denominators. For each of two prescribed interior centers, enumerate integer k in a fixed radius-100 neighborhood of the displacement placing the changed output near that center. Retain k≠0 only if each actual head plus k/g has exactly its former reduced denominator and the full initialized rational W enclosure puts its altered phase strictly inside the requested guarded interval. Inspect the altered recurrence by its literal changed-entry value fract(S_(N+j)+16^j k/g). The target is the open cylinder (1/2,9/16) for digit 8. With center 1/5, all four altered indices N+j+1, j=0..3, lie in (9/50,11/50). With center 17/32 the altered recurrence at N+1 lies inside the target by margin >1/100. Exact finite results:

| N | approximation order | bits(g,Q_r,D_r) | linear cutoff for modular certificate | avoiding edits rejected | hitting edits rejected |
|---|---:|---|---:|---:|---:|
| 15 | 240 | 69,1485,1513 | 397 | 26 | 23 |
| 30 | 480 | 128,3009,3050 | 793 | 6 | 4 |

Each strict modular certificate has net margin >10^(−6), after charging both the signed quadratic interval and the full linear uncertainty. Also independently checked both signed square endpoints against a finer *rational initialized* enclosure. The fixtures use the actual numerator to construct artificial edits; they do not test or print the initialized orbit's target membership. Adding h to the three oriented heads preserves their pairwise differences and exact individual tails, but changes the head numerators and reconstructed common value from W to W+h. The unchanged pi and its zero-initialized heads are not alternative solutions. These two aligned diagnostic cutoffs are not dyadic transfer anchors. No recurrence hits for the original entry, cofinal dyadic guards or census of π digits follow.

The zero edit has x=0 and passes *every* necessary test, independently of every word and of hypothetical avoidance by the initialized recurrence. Thus the arithmetic discriminator rejects altered hitting entries as well as altered avoiding entries. An implication from actual avoidance to a nonzero rational displacement required to pass these same tests has no proof. No aspect of the word condition established here forces such a displacement, or rules out the surviving zero entry. This remains the first unsupported step toward V.

### Bridge and evidence limits

The local Orbit.lean theorems pow_mul_pi_eq_bbpPartialSum_add_bbpTail and bbpRecurrence_succ_eq_fract_bbpPartialSum give respectively the inclusive initialized enclosures' starting identity and original recurrence output n+1; the upper bound on E used above is paper mathematics in m4-shared-residuals.md. The checked B1 original series is not the Beukers identity. Pinned Mathlib source has the root theorem hasSum_zeta_two for the zero-based real reciprocal-square series, whose n=0 term is zero by Lean's division convention. Relating that series to z=Σ_(k≥1)1/k² requires reindexing. No existing local theorem proving the Apéry recurrence, its signed integral normalization, the degree-two π lower bound, or these modular conclusions is claimed. The supervisor's declaration search located irrational_pi, but the transcendence-measure argument requires more. Any formal attempt would have to prove its analytic and arithmetic inputs within the existing Mathlib-only trust boundary; no external proof code, axiom, compiler run or Lean edit is supplied. No M5 assembly.

The separate mixed-poles.md records the actual initialized p² arithmetic, its first uncancelled pole, density estimate and remaining obstruction. These are supervisor/worker paper reconstructions; neither that document nor this one replaces independent review.

Run python3 -u check.py in this packet. Only Python standard-library integer/rational arithmetic is needed. It checks 13 monomial integral coefficient expansions, 481 exact signed determinants, two initialized finite enclosures, 59 changed-entry certificates (32 avoiding, 27 hitting), and local residues. No actual phase membership is reported. An initial finite-fixture run exited 1 after the modular certificates: its new mixed test mistakenly called the unsquared-denominator helper for T. The retained initial stderr and receipt show the assertion failure; a direct squared-denominator sum repaired it. The accepted checker was run twice with exit 0, matching receipts and empty stderr. The fixture counts are examples only. The finite rejection theorem, average conductor bounds and open V status are paper arguments, not certified by those runs.

## Mixed squares and the actual quadratic conductor

Different arithmetic test at the same baseline; paper reconstruction, reviewed source inputs as in docs/m4-{shared-residuals,prime-compression,prime-square-lift}. The result addresses both valuations and the real size. Forcing before the cutoff is exactly initialized.

At natural n let W=16^nπ, S=S_n, H=Shat_n with its original negative period, T=T_(2n) the quadratic prefix. Define

    C = T−(S−H)²/4−(S+H)²/2 = T−3(S²+H²)/4−SH/2.

The quadratic expression subtracted from T has the same leading real squared period as T, so that leading term cancels in C. It cancels the old double poles in (16n+7)/3<p≤8n, where p is prime, say p>5. The real leading-period cancellation and the displayed simple-pole formula retain the original sign of H. The old double-pole cancellation itself is unchanged on negating H: the resulting change in C is SH, with pole order at most one in this band. Throughout, congruences of rationals require p-integral input.

In the indicated band the quadratic table sees p and 2p and no other multiple. Each of these denominators occurs at one row. The old tables see p only (never 2p), and only S for p=1 mod4 or only H for p=3 mod4. Put χ=(2/p), s=2^(−(p−1)/2). For r=p mod8 in {1,3,5,7}, the active linear coefficients times 2^((r−1)/2) are 4,−4,−4,4, i.e. 4χ. Thus the pole part of the normalized active head is a/p with a=4χs≡4 mod p. Write its p-integral remainder as σ, and the normalized inactive head as τ, both normalized by 16^(−n). For the normalized T the coefficient of 1/p² is 16χs−4s²: the four odd coefficients times 2^((r−1)/2) are 16,−16,−16,16, and the even (2p) row contributes −4s² in both classes. The other T terms are p-integral. Consequently the principal coefficient of 16^(−2n)p²T is 12 modulo p whereas that of 16^(−2n)p²(S²+H²) is 16 and that of the normalized p²SH is zero. The mixed coefficient in C removes the entire p^(−2) pole.

Let q_p(2)=(2^(p−1)−1)/p. At the next order the p-integral normalized residual has actual residue

    R_p(n)=p16^(−2n)C ≡ 8 q_p(2)−6σ−2τ  (mod p).

Indeed the remaining top-row quantity before dividing by p is 16s(χ−s). From s²≡1−p q_p(2) mod p² and s≡χ mod p one gets s≡χ(1−p q_p(2)/2) mod p². The linear cross term then contributes −a(3σ+τ)/2. Thus a simple pole survives exactly when R_p(n)≠0 mod p. This involves the complete initialized regular parts, including the incomplete endpoint. None of those contributions is interchangeable with complete residue-block identities; the prior exact endpoint-lift boundary in docs/m4-prime-square-lift.md applies. In particular independence or distribution of Fermat quotients is not a premise or an outcome.

There is a coarse but unconditional aggregate result. As M tends to infinity, the total missing log weight

    Σ_(M≤n≤2M) Σ_((16n+7)/3<p≤8n, R_p(n)=0) log p = o(M²).

Fix an integer H0≥1 first. For a fixed eligible p the n in this interval form a consecutive interval of length O(p), and p is comparable to M. For 1≤h≤H0 and both n,n+h in that interval, the pole part a/p stays fixed in the normalized old head. Taking differences of the actual initialized sums gives

    R_p(n+h)−R_p(n)
      = −2·16^(−n) Σ_(j=1)^h 16^(−j)[3A_active(n+j)+A_inactive(n+j)]  (mod p).

Here A_active is the rational forcing row function (A or Ahat according to p mod4), not the Apéry integer. The denominator of every intervening row is a p-unit in the band; the only possible singular row is the already included p below the first increment. For fixed h and choice of active class the sum in brackets with weights is a rational function f_h(n) over Q. Its rational numerator has degree O(h) upon multiplying all shifted row denominators. That numerator is nonzero: the leading 1/n coefficient of A is zero, that of Ahat is −15/16, and the coefficient of Ahat is either 1 or 3 times the positive sum of the geometric weights. Hence only finitely many primes can annihilate the entire polynomial for any h≤H0 and either class. All such exceptions disappear in the limit M→∞ at fixed H0. A nonzero polynomial over F_p then has O(h) roots; the physical n interval is shorter than p (also O(p) suffices). Each ordered zero pair at distance h gives a root. Across h≤H0 there are O(H0²) such close pairs. Partition the interval into blocks of at most H0 consecutive integers; at most one zero per block need not be paired with another zero, and every extra zero accounts for a close pair. Thus #zeros ≤O(p/H0+1+H0²), uniformly for eligible p sufficiently large for that fixed H0. PNT gives Σ_(p≈M) log p=O(M). The total weight is therefore O(M²/H0)+O((1+H0²)M), with an absolute coefficient in the leading term. First M→∞ then H0→∞ yields the assertion.

For fixed η>0, all but o(M) of the n in [M,2M] have missing log weight ≤ηn, by Markov's inequality. PNT gives total old-band log weight (8/3)n+o(n). Fresh primes 8n+7<p≤16n+1 always have v_p(C)=−2: both old heads are p-integral and T has only d=p at an odd row, a p-unit coefficient (normalized principal residue 16). Thus log den(C)≥16n+o(n) at every large n. More strongly, for every η>0,

    #{M≤n≤2M : log den(C_n)<(56/3−η)n}=o(M).

This is a lower bound in density, not a uniform statement at dyadic anchors, nor an asymptotic for the full reduced conductor. The finite check at n=19, p=113 has C p-integral despite an old active pole and a quadratic double pole. Thus the simple pole does not survive at every old prime. The other 104 old-band pairs in the fixed fixtures n=15,30,45,60,90 all retain theirs. The density estimate uses the rational row-difference proof, independently of these counts.

The real remainder does not decay. With E=W−S, F=F_(2n)=W²−T, and V0=S+H, the exact value is

    C = W(2E+V0)−E²−E V0−3V0²/4−F.

The established V0~1/(16n), E~1/(64n²), F=O(1/n²) imply C~16^nπ/(16n). Retaining its full integer part matters. It cannot simply serve as a small real or circular square residual. There is no useful word-conditioned sign or target separation of C. A different next inquiry is whether retaining the actual incomplete endpoint in the simple-pole identity supplies a mixed CRT phase correlation for the literal residual W(2E+V0), after removing its full integer part with a certified margin, under the hypothesis of an avoided block. A density-one collection of nonzero residues gives no such correlation, especially at the specified dyadic indices. Uniform primitive reductions that ignore the normalized regular parts are already blocked by n=19, p=113. No new source, kernel assertion or target hit is implied by this inquiry.

### Raw quadratic cost and strict aggregate denominator saving

A further parent-suggested comparison evaluates the complete baseline. With the seven actual quadratic coefficients β_r=(16,−16,−8,−16,−4,−4,2) at 1≤r≤7 and zero at residue zero, put b_r=2^floor(r/2) β_r. The list is (16,−32,−16,−64,−16,−32,16). For odd p with p²>8R+7, p≤8R+7, the normalized p²16^(−R) T_R mod p equals

    Σ_(a=1)^floor((8R+7)/p) χ_2(p)^a b_(ap mod8)/[a²2^floor(a/2)].

Indeed d=ap, j=(ap−r)/8; use 16^(−j)=2^(−a(p−1)/2) 2^((r−a)/2), and Fermat/Euler for p-integral terms, setting the unsupported residue zero to zero. All other physical rows vanish modulo p after multiplication by p². The first cofactor equals +16, and the second, if present, is −4. For a≥3 the absolute tail has bound (64/9)Σ_(a≥3)2^(-floor(a/2))=32/3, so *every* real compressed initial sum is ≥4/3. The positivity refers to real rational sums; their canonical residues need not be positive or nonzero uniformly in the cutoff. For fixed integer H and R/(H+1)<p≤8R+7, p²>8R+7 eventually and the number of cofactors is bounded by 8(H+1)+O(1). Thus only finitely many nonzero rational sums occur at fixed H. Their finitely many prime numerator/denominator exceptions disappear as R grows. All these primes then have v_p(T_R)=−2. PNT first with H fixed, then H→∞, gives log den(T_R)≥16R+o(R) in the liminf sense. The denominator divides d_(8R+7)^2, and no dyadic denominator remains (the even offsets 2,4,6 are cleared by their respective numerator factors 16,16,4). Therefore log den(T_R)=16R+o(R). At quadratic cutoff R the uncorrected sign-to-zero enclosure of the original probe thus has at least the earlier vacuity exponent with 16 in place of 8. Scaling leaves its odd denominator unchanged.

For C_n the full denominator divides 16 d_(16n+7)^2 by construction: the coefficient denominators of S,H are cleared by 2d_(16n+7), those of T by its square up to that constant, and the outer quadratic coefficients cost at most 4. Every old-band prime contributes at most one power to den(C_n), while it occurs twice in d_(16n+7)^2 once n is large. Deducting their entire log weight yields log den(C_n)≤(32−8/3)n+o(n)=(88/3)n+o(n), uniformly, strictly smaller on this exponential scale than log den(T_(2n))=32n+o(n). This does not determine the exact asymptotic exponent of C_n. Its remaining fresh poles, the density lower bound and the exponentially large literal real residual still preclude reading this saving as an actual interval placement.

### Frozen evidence and review status

Immutable packet `/tmp/pi-m4-beukers-shifts.kf0vJIcw/`:
core15d6c604b019ad93764002f370120fd1dafdf479b7d73a6f0e1e8c8c26df64d5,
mixedc6a6aa580ff835e10e62ad77b5c37be72728850862ef363367a8a1c2515aa011,
checkeredba5b22bce5c771874a82e84c53a8d26c9d2bca78da4a50005afbef0e501b75,
receipt3669878b73590d8d2876635ee594d8262ea66ae216ee7c106e194f5315f20481.
Parent read both complete reports and checker, reconstructed the finite-bank
height proof, exact mixed residues, density quantifiers and raw conductor
comparison, and replayed unchanged: exit0, empty stderr, identical receipt.
Parent also visually inspected Beukers translation pages1–3, JIS pages1,2,4
and Waldschmidt definition/corollary pages445/452. These are source checks,
not Lean proofs. The ambiguous child phrase about C's leading squared period
is clarified here: the subtracted quadratic expression shares T's leading
term; C itself grows as16^n*pi/(16n), not as16^(2n)*pi².

The separate source-contract extraction retained domains, signed integrals,
absolute convergence/endpoint obligations, source-symbol swap, divisions,
indexing and unavailable formal inputs. No kernel implementation is claimed
for these new paper arguments. The fixed-loop and shifted-entry fixtures
check identities and strict rational certificates only, not any unbounded
visitation or empirical phase distribution. Independent review identified D1
(overstated H-sign dependence of double-pole cancellation) and I1
(changed-entry versus unchanged pi wording); both are corrected here.
Focused recheck completed with no remaining defects; V/M4 remain incomplete. The first missing implication is a genuinely
word-conditioned exclusion of the ACTUAL zero edit, or a new absolute
initialized phase estimate; relative edit rejection does not supply it.


## Actual quadratic cofactor and the word-scale collision test

Baseline 39bf3a0d901e95e5a187d3b65a7fed83e02508a2. Paper calculations, offered for review. V remains open. No production edit, git mutation, Lean check, review claim or acceptance. The branch and dirty tree were read only. All series below are exactly initialized. The prior cubic pair screen in docs/m4-crt-phase.md already bounds cylinder collision energy under a hypothetical arithmetic estimate. The additional comparison recorded here uses a quadratic-source cofactor, its exact finite-field row differences, and a power separation between its word-conditioned joint statistic and its source-only statistic.

### Source and integer choices

Use the rational rows A, Ahat and the genuinely squared-denominator row B from docs/m4-shared-residuals.md; S=S_n, Shat=Shat_n, U=S+Shat, T=T_(2n), C=T−(S−Shat)^2/4−U²/2. Write W_n=16^nπ, P_n=floor W_n and Z_n=floor sqrt(T). The digit d_(n+1)=P_(n+1)−16P_n is in {0,...,15}. M_n=floor S_n can differ from P_n and its forced carry can reach 16. We never identify the two integer parts.

The prior signed quadratic-tail estimate gives 0<T−W_n²≤66/[15(16n+9)²]. Therefore 0<sqrt(T)−W_n≤66/[15(16n+9)²·2W_n]. It follows that e_n=Z_n−P_n∈{0,1} for large n, even at an integer crossing. Z_n is a square-root floor of an initialized rational; exactly Z_n=isqrt(floor T). The exact real identity C=aP_n+a fract(W_n)+b' has a=2E+U, b'=−E²−EU−3U²/4−F_(2n). Dividing back recovers W_n. Nothing about a target is gained by this division.

For prime p>5 in (16n+7)/3<p≤8n put D_p^K(n)=p16^(−n)(C−K_n U) mod p for an integer sequence K. Eligibility of n below includes this inequality. With R_p(n)=p16^(−2n)C from the reviewed mixed-pole calculation this gives D_p^K(n)=16^n R_p(n)−4K_n, since p16^(−n)U≡4. The incoming prime occurs in A alone for p=1 mod4, Ahat alone for p=3 mod4. Use that row as active and the other as inactive. Define g_p(X)=−2(3A_active(X)+A_inactive(X)). The actual incomplete-endpoint difference, not a complete-block substitution, gives the congruence

    D_p^K(n+1)−16D_p^K(n) = g_p(n+1)−4(K_(n+1)−16K_n).

It holds when n,n+1 are eligible. Common normalization and signs matter. For K=P the last parenthesis equals d_(n+1). For K=Z it equals d_(n+1)+e_(n+1)−16e_n and is bounded but need not be a digit. Both D^P and D^Z are absolute centered residues; D^Z uses only rational table data and exact integer square root.

### What an actual omitted word forces at critical length

Suppose the V contract fails: for some open (a,c)⊂[0,1] the actual y_(n+1)=fract S_n avoids (a,c) at every sufficiently large n. Choose a hexadecimal word w of length h with its entire closed B-adic cylinder strictly inside (a,c), B=16^h. Its distance from both endpoints is positive. Since W_n−S_n>0 tends to zero, occurrence of w as the next h ordinary digits would put y_(n+1) in (a,c) for every sufficiently large starting index n. This includes targets bordering 0 or 1 by choice of the strict interior cylinder. Thus w is eventually absent from the ordinary digit tail. A finite omission at one window does not give this premise.

Take an arbitrary sufficiently large prime p, H=floor(log_16 p), b=16^H≤p, and the consecutive interval I of n with n,n+H eligible. Its endpoints are ceil(p/8), floor((3p−8)/16)−H; |I|~p/16. Set

    G(n)=sum_(j=1)^H 16^(H−j) g_p(n+j),
    V(n)=D_p^Z(n+H)−bD_p^Z(n),
    J(n)=P_(n+H)−bP_n,    Jz(n)=Z_(n+H)−bZ_n.

Then V−G=−4Jz mod p exactly. At this H the control has ordinary size O(p), so it can survive on the macroscopic prime circle. The integers J are the actual H-digit blocks with leading zeros allowed. Partition each into disjoint h-chunks and a terminal remainder r. Under omission, at most 16^r(16^h−1)^floor(H/h)≤C_w p^s values occur, with s=log(16^h−1)/(h log16)<1. The integer Jz differs by one of 0,1,−b,1−b, so at most 4C_w p^s residues of V−G occur. Cauchy–Schwarz applied to their occupancies gives at least c_w p^(2−s) ordered pairs with equal V−G, including diagonal pairs in this first lower bound.

In contrast G is a nonconstant rational function over F_p, with at most 7H simple finite poles and numerator after clearing denominators of degree ≤7H. For all sufficiently large p, 8H+7<p. The offsets 8j+r (1≤j≤H, 1≤r≤7) are distinct as integers and modulo p. In particular r=1 is a pole only of A, with coefficient 4, and its coefficient in g_p is either −8 or −24. Its geometric multiplier is a p-unit. This pole survives for every j and prevents G−c from being identically zero for every c. Physical n∈I avoids all intervening poles. Each value of G has at most 7H preimages on I. Therefore at most 7H|I| ordered pairs have G(n)=G(m).

Subtracting those pairs proves that actual omission forces, for every sufficiently large prime, at least c'_w p^(2−s) ordered pairs satisfying

    V(n)−V(m)=G(n)−G(m)≠0 in F_p.

There is a closer-shift version. Partition I into full consecutive blocks of length L=floor(p^((1+s)/2)); discard only a final partial block. In each full block at least L²/(4C_w p^s) pairs have equal V−G. There are ≍p/L such blocks. Subtracting even the entire 7H|I| source-equal pairs leaves ≫_w p^(1+(1−s)/2) matches with 0<|n−m|<L. Constants and sufficiently-large thresholds may depend on w. This loss of a power is small for long words and really is present.

Parseval gives a related signed test. With e_p(u)=exp(2πiu/p), p times the first collision energy equals sum_(t mod p) |sum_I e_p(tV(n)) conjugate(e_p(tG(n)))|². Removing t=0 costs |I|², negligible compared to p^(3−s) at fixed w. Some t_p≠0 therefore has absolute joint sum ≫_w p^(1−s/2), for EVERY sufficiently large prime. The pure source sum at the same potentially varying frequency satisfies O(H sqrt(p) log p), as proved in the physical-source and entropy section below. A common active class is held fixed for each p. This is an actual word-conditioned necessary correlation with a power gap relative to the source-only bound.

The missing estimate is precise. For every candidate w, a cofinal sequence of primes on which the number of the displayed NONZERO-source-difference matches is o_w(p^(2−s)) would contradict eventual omission. Alternatively one may pursue the smaller closer-shift count with its own little-o threshold. A uniform p^(1+o(1)) total upper bound would suffice simultaneously for each fixed w. Such a uniform bound imposes local block complexity beyond mere visitation and need not follow from V. No bound on the joint statistic follows from the pure source's degree or exponential sum: subtracting G cancels the initialized cofactor seed and leaves exactly the modular quadratic-root block Jz. Altering a digit control to alternate 1,2 while retaining *the actual rational source*, its initial uncentered R and its entire recurrence produces Θ(p²) such matches, with the same source-only bounds. That control is not the canonical square root Z or the actual P. This algebraic separation cannot refute a theorem using that selection.

A different next investigation is the shorter-shift pair bound for the actual integer square roots: retain Z_(n+H)−Z_(m+H)−b(Z_n−Z_m) divisible by p for 0<|m−n|<p^((1+s)/2), with G(n)≠G(m); test whether genuine initialized square-gap estimates yield a saving against p^(1+(1−s)/2). A bound on G(n)=G(m), or equidistribution of G alone, addresses the discarded pairs. Reapplying the reviewed zero-edit tests would not bound these pairs.

### Comparison with ordinary digit-block collision energy

Let E_P=sum_j #{n in I:J(n)=j}² and
E_Z=sum_r #{n in I:Jz(n)≡r mod p}². Since J∈{0,...,b−1},
Jz=J+a−b c for a,c∈{0,1}, and b≤p, each J value sends to at most
four residues and each residue receives at most four J values. Partition
counts by (J,a,c) and apply Cauchy–Schwarz on each side. This gives

    E_P/4 ≤ E_Z ≤ 4E_P,
    E_P/4−7H|I| ≤ N_p ≤ 4E_P.

Here N_p is the displayed nonzero-source-difference count. It differs from
E_Z by at most 7H|I|, since equality of V−G is equality of Jz residues.
Thus at any fixed omitted-word exponent s<1 the proposed cofinal
little-o bound for N_p is equivalent to the same little-o bound for E_P.
The quadratic residue presentation has not supplied a saving over ordinary
actual digit-block collision energy. The comparison also holds after summing
energies within disjoint length-L blocks; this does not identify that sum
with the count of all pairs at distance below L.

Moreover Jz∈[−b,b]. At primes 2b<p<4b, a cofinal family by PNT,
congruence of two Jz values is literal equality. This removes wrap but gives
no estimate for actual root-prefix repetitions. The next test should first
ask whether an initialized square-gap input improves this ordinary collision
question; further source-only cancellation cannot do so.

### Absolute phase scale without time differencing

The old band alone has product of primes Q_old with log Q_old=(8/3+o(1))n. A single nearest-grid approximation t/Q_old to j/B (1≤j<B) has ordinary error at least 1/(BQ_old), as B is a power of two and Q_old odd. Multiplication by Z_n~16^nπ makes the raw error grow since 8/3<log16. This rules out that literal uniform real tolerance; it gives no impossibility of accidental circular cancellation.

Take instead Q=product_(4n+4<p≤8n) p. The two old heads collectively contain one p-pole, in the active head, with no second multiple; p16^(−n)U≡4 remains true. The quadratic head sees only terms with p-valuation ≥−2, and the old squares share that lower bound. Put a=p²16^(−n) C and a'=p²16^(−n)(C−Z_n U), both p-integral. They have the same leading canonical digit r=[a]_p=[a']_p. Let u=[(a−r)/p]_p and v=[(a'−r)/p]_p. Then u−v≡4Z_n mod p even at primes where the original C has a double pole. This subtraction does not round a real quantity to a residue.

PNT gives log Q=(4+o(1))n>log(16)n. For t nearest jQ/B, choose l_p≡t*(4Q/p)^(−1) mod p (the expression 4Q/p is the integer 4*(Q/p)). The complete product Π_p e_p(l_p(u−v)) equals e(t Z_n/Q), e(x)=exp(2πix). Its circular phase differs from jZ_n/B by ≤Z_n/(2Q), exponentially small at fixed B, uniformly in n. If the closed w-cylinder is strictly inside the omitted target, then Z_n mod B differs from w at every sufficiently large n: W_n−Z_n belongs to (−o(1),1], hence W_(n−h) would have phase in the cylinder enlarged by o(1)/B, and the recurrence error at n−h still tends to zero. Equivalently one can shrink the cylinder enough to accommodate the ±1 root-prefix difference directly. Consequently the sum over j=1,...,B−1 of real parts of e(−jw/B) times this product is −1+O(B Z_n/Q) at every sufficiently large n. This absolute necessary inequality depends only on rational source tables and their root floor; high-frequency individual factors cannot be discarded. The full product simplifies to the root word phase, so estimating its joint signed sum remains a genuine integer-square-root distribution question. Full conductor precision by itself supplies no estimate of that sum.

See the physical-source and entropy section below for a strict local limitation even when one can prove a nonsingular cofactor marginal from the true incomplete endpoints. Run `python3 -u /tmp/pi-m4-absolute-cofactors.RiTc6CHd/check.py` for exact arithmetic comparisons; finite fixture outputs give no actual digit census or visitation evidence.

## Physical source differences, absolute cofactor marginal, and the scale of a word

This supplements the critical-length result above. Haar means normalized Lebesgue measure on the circle. The formulas apply to D^P and D^Z. They hold more generally for integer controls K with |K_(n+1)−16K_n| bounded by a constant independent of n and p. Thus these local laws survive even under prescribed controls omitting a word. The fully initialized canonical choice is distinct from such controls.

### Primary finite-field input and interval cost

[Cochrane and Pinner, Theorem 1.1, printed p.3](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf). The author PDF is in this packet with SHA-256 b7f6a6318cb322f361ed66e815e2ebb753bee0054d148878505d6a0065a975de; author and parent visually read rendered pp.1–3. Source-statement use, not a proof audit. Their (1.5)–(1.7) and (1.11)–(1.13), pp.2–3, specialize as follows. For a prime field F_p, nontrivial additive character, multiplicative input g≡1, and nonconstant rational f with s simple finite F_p-poles and polynomial part of degree M=0 or 1 (M=0 by convention for a proper fraction), the complete sum away from the poles is at most (M+2s−1)sqrt(p) in absolute value. The source writes the sum as a negative sum of M+L−1 characteristic values of modulus 1 or sqrt(p), with L=2s here. The field-extension index is one. All finite pole orders are 1; M=0 or p∤M. A surviving simple pole also excludes f=h^p−h+c, since every pole of a nonconstant h^p−h has order divisible by p. This is a pure additive rational-function bound, not the polynomial-only inequality (1.3). No finite-field theorem is asserted proved in local Lean.

Take h fixed and p>8h+7, p>5. For any nonzero frequency vector k=(k_1,...,k_h)∈F_p^h, f(x)=sum k_j g_p(x+j) has ≤7h finite poles, all simple. The denominators are disjoint across shifts; offset r=1 in any nonzero shift has the nonzero coefficient described in the main report. Thus f and every f(x)+t x for t∈F_p have a surviving simple pole. The polynomial part has degree at most 1. The complete source sum after any such twist is O(h sqrt(p)), uniform in frequencies including those depending on p. Complete using the function e_p(f) zero at poles; if some unused row poles are removed as well this costs only O(h) points. No pole occurs in the actual interval. With 1_I normalized by the ordinary unnormalized finite Fourier transform, its coefficient at t=0 is |I|; at t≠0 its absolute value is at most min(|I|, p/(2|t|_p)) by geometric summation and the chord bound, |t|_p=min([t]_p,p−[t]_p). The coefficient sum is O(p log p). Inversion divides by p. Hence the incomplete exponential sum on a consecutive physical interval costs O(h sqrt(p) log p).

In the paper's critical test h=H=floor(log_16 p) and k_j=t 16^(H−j) mod p. For t≠0 all frequencies are nonzero, poles remain disjoint, the implicit constant in the O(h) pole count is absolute, and the scalar incomplete bound is still O(H sqrt(p) log p). This scalar bound at growing H does not give high-dimensional equidistribution at growing H. At FIXED h, applying the bound to every fixed nonzero integral k (nonzero mod p eventually) on a window of length ≫p yields convergence of all nonconstant Fourier moments to zero. Trigonometric approximation gives joint Haar distribution of ([g_p(n+1)]_p/p,...,[g_p(n+h)]_p/p). In this statement n ranges over the old-band interval with room for h successors, or any consecutive subinterval of length bounded below by a positive multiple of p. It is not evaluation at a prescribed n, nor a distribution across p for fixed n.

### Absolute residue marginals cannot concentrate on a null set

Let X_n=[D^K_p(n)]_p/p. Over the whole common old-band interval at each p, take any weak subsequential limit μ of its empirical marginal on the circle as p→∞. We claim that it has a density ρ satisfying

    ∫ ρ log ρ dλ ≤ log16.

Here λ denotes Haar; the bound does not assert uniformity. Fix a continuous real f on the circle, a small ε>0, and an integer h≥1, in that order. Over h steps X_(n+j) evolves by 16 times the previous circle point plus the physical g_p(n+j)/p in the canonical-residue sense, with a perturbation bounded by a constant/p at each step from the integer control increment. The total deviation from the unperturbed fractional trajectory with the same initial condition is ≤C16^h/p at fixed h. Choose a deterministic grid of at most 1+16^h/ε initial points, with a point within ε16^(−h) of every X_n. Forward distances on the circle expand by at most 16 per step. Thus the actual h states lie within ε+o_p(1) of one grid trajectory driven by the actual same source increments. This does not use independence between the source and X_n.

Write F_h for sum f of the next h states. Exponentiate the upper estimate over the gapped actual trajectory and bound the maximum of the grid exponentials by their sum. At fixed grid starting point, each grid exponential is a continuous function of the h source increments; joint Haar yields its limiting average equal to (∫exp f dλ)^h. Indeed the map from h independent Haar increments to h successive states with this fixed start is triangular with unit diagonals, preserving product Haar. Jensen bounds exp(average F_h) by average exp(F_h). Dropping h endpoints changes individual state averages by o_p(1). With ω_f a modulus of continuity we obtain, along the weak subsequence,

    ∫ f dμ ≤ ω_f(2ε) + h^(−1)log(1+16^h/ε) + log ∫exp f dλ.

First p→∞ at fixed h,ε (as in the displayed bound), then h→∞, then ε→0. The result for every continuous real f is ∫f dμ≤log16+log∫exp f dλ. The same conclusion holds on any of the consecutive macroscopic subwindows above.

Here is an elementary measure-theoretic justification of the claimed density inequality. For a compact Haar-null K and t>0 take an open neighborhood O with λ(O)<exp(−2t) and continuous f equal to t on K, zero outside O and between 0 and t. The inequality gives t μ(K)≤log16+log(1+exp(−t)). Let t→∞, then use inner regularity to obtain μ≪λ. Put ρ=dμ/dλ. By bounded continuous approximation in L¹(μ+λ) with common upper and lower bounds, the same variational inequality holds for bounded measurable f (exponential is Lipschitz on bounded real intervals). Use f=log(max(1/k,min(k,ρ))) and let k→∞. The integral of exp f tends to ∫ρ dλ=1, as the clipped values are dominated by 1+ρ for k≥1. The positive part of ρ f increases to the positive part of ρ logρ, and on ρ<1 its absolute value is ≤|ρ logρ|≤1/e. This proves the entropy inequality directly.

The bound is sharp at the level of the source law. Let X_j be independent uniform points in [0,1/16). Set U_j=X_(j+1)−16X_j on the circle. Conditional on all X_(j+1),X_(j+2),..., the variable 16X_j is independent Haar, so U_j is uniform and independent of all later U's. Backward induction gives product Haar for each finite vector U. The marginal of X has density 16 on a single interval of length 1/16 and zero outside, giving relative entropy log16 and missing an open interval of length 15/16. This ideal process is not the source-selected BBP sequence. The construction screens attempts to infer uniform cofactor states, or visits to small arcs by those states, solely from the product Haar law of differences. In the true deterministic recurrence a finite tuple of arbitrary forcing increments also admits an initial state that stays in [0,1/16] throughout: prescribe a terminal state there and pull back each step by x={x'−u}/16. That start is not claimed to be the actual one.

The centered literal rational and its canonical residue need different notions of magnitude. For K=P, C−P U=2E P+O(1/n), hence p16^(−n)(C−P U)=O(1/n) in the real embedding in these windows, since E=O(n^(−2)) and p≈n. The same estimate holds for Z by |Z−P|≤1 and U=O(1/n). Its canonical p-residue divided by p can have the nonsingular limits just proved: the modular inverse of its actual prime-to-p denominator is retained. Neither small real size nor an omitted actual word has been shown to force singular cofactor marginals. Fixed h washes out bounded integer increments, while H=floor(log_16 p) retains word-scale source/cofactor collisions as described in the main report.

### Frozen evidence and acceptance boundary

Packet `/tmp/pi-m4-absolute-cofactors.RiTc6CHd/`: report
0413415552c8e37a8f727f027a0cbae14586e1739b0097ac64909505879b9866;
source-and-entropy
2cc3e8a202928037d1aefb908f33ea65bbbbdeb2158d817905b576835b6c9509;
checker d144e8fe47c4bee1abd922cfcaa936f4c5d6cda73de87a6eec1130ac5c0aefd5;
receipt 1374f88c4f1f5c6a669130289e4d741021edd3512d0035714c86b254cff85d5a.
Parent read both reports and checker, reconstructed the argument, viewed
source pages1–3, and replayed unchanged: exit0, empty stderr, identical
receipt. Fixtures cover 243 initialized cutoff/prime pairs, 1890 absolute
phase checks with Z, plus 453 one-step and 855 multistep congruences using
P, zero, and 3·16^n controls. The latter do not separately replay old-band
Z telescoping; its justification is the general-K paper identity. The three synthetic
alternating-control examples preserve the rational source, but replace the
canonical square-root selection. They are not actual π digit censuses.
No Lean changes, source theorem formalization, joint upper bound, or V claim.
Independent read-only review completed without defects. I1 notation/pole
wording and I2 control-specific fixture limits were corrected and rechecked;
Q1 actual root-block upper estimate remains open. The energy comparison was
separately reconstructed by the reviewer. All claims in this section remain
paper-level, with the full review in the existing continuation review record.


## The initialized near-shift square gaps

Paper derivation against f3eb3b1932ded131f09d24714bb74e50bce34009. The eventual avoidance hypothesis and all windows, retained nonzero source differences, and word exponents are those of the actual quadratic comparison in the actual quadratic comparison above. No full repetition upper bound or unconditional V follows.

### Two-radical elimination with the entire integer parts

Write T(i)=T_(2i), X_i=sqrt(T(i)), Z_i=floor X_i, θ_i=X_i−Z_i, W_i=16^i π, η_i=X_i−W_i. The reviewed sign/tail gives 0<η_i≪16^(−i)/i². For b=16^H and Jz(i)=Z_(i+H)−bZ_i,

    bθ_i=Jz(i)+θ_(i+H)+bη_i−η_(i+H).

Hence Jz(n)=Jz(m), n<m, implies |θ_m−θ_n|≤1/b+O(η_n+η_m+(η_(n+H)+η_(m+H))/b). No identification of the two floors of X and W was made. Put d=m−n, a=16^d, k=Z_m−Z_n. Here k is the full integer of size comparable to 16^m. Since X_m=aX_n+η_m−aη_n, the corresponding one-radical difference |(a−1)X_n−k| is O(1/b+a16^(−n)/n²). The reviewed raw denominator has log q=32n+o(n), q=den T(n). The reduced denominator of (a−1)²T(n)−k² is exactly q/gcd(q,(a−1)²), with log 32n+o(n) uniformly at 1≤d<L=floor p^((1+s)/2), fixed s<1, n comparable to p. This rational is nonintegral. The squaring multiplier is of order 16^m. Its elementary rational-spacing bound after division by that multiplier is exp(−32n−m log16+o(n)), smaller even than the size scale a16^(−n)/n² of the source correction and far below 1/b. Translation back to π gives a rational approximant with unreduced denominator 16^n(a−1) and an error at most O(1/[b16^n(a−1)]); this precision against the displayed height is not an irrationality-measure contradiction. No bounds on reduced approximation height beyond what is proved here are needed.

The exact two-radical elimination retains the actual short recurrence. Put D=T(m)−a²T(n), equal to the sum over 2n<j≤2m of 16^(2m−j)B(j). It is negative. Its reduced denominator v divides the product of the seven squared row denominators in all 2d rows, so log v=O(d log n)=o(n) uniformly on the stated windows. Its absolute real size is O(a²/n²) from the signed tail. Put c=a²−1, t=T(n)=u/q reduced. The product of the four signed factors (X_m−X_n−k)(X_m−X_n+k)(X_m+X_n−k)(X_m+X_n+k) is

    R=(ct+D−k²)²−4k²t.

Indeed the product also equals (T(m)−T(n)−k²)²−4k²T(n). The integer A=q²v²R satisfies A≡v²c²u² mod q. Hence gcd(A,q)≤v²c² and gcd(A,q²)≤(vc)^4, prime by prime. The denominator of v²R is at least q²/(vc)^4, and dividing by v² cannot decrease this denominator. Also den R≤q²v². It follows that log den R=64n+o(n) uniformly. R is nonintegral and in particular nonzero; this proves exact noncoincidence of the actual fractional roots at all such lags. The remaining three factors have sizes comparable respectively to 16^m,16^n,16^m, since X_m−X_n−k=θ_m−θ_n∈(−1,1) and a≥16. The resulting spacing bound is exp(−64n−(2m+n)log16+o(n)). Under literal block equality the allowed absolute numerator is as large in the bound as O(den R·16^(2m+n)/b). No estimate puts it below one or limits the number of such numerators. The short conductor of D does not remove the initial denominator of R. This answers the real elimination question without any transcendence or external approximation measure.

### Reversed squared row has zero 2-adic sum

Use the genuine B(k)=Σ_(r=1)^7 β_r/(8k+r)² with β=(16,−16,−8,−16,−4,−4,2). Every row at integral k, including negative k, has odd reduced denominator and belongs to 8 Z₂. In fact after simplifying even offsets 2,4,6 their terms are −4/(4k+1)², −1/(2k+1)², −1/(4k+3)². Odd squares are 1 modulo 8, and the resulting coefficients sum to 0 modulo 8.

In K=Q₂(i) take i²=−1. For integers j≥0, 1≤r≤8, m=8j+r, set β_0=0, using β_(8−r). Direct expansion of (1±i)^r and (1±i)^8=16 gives

    16^j β_(8−r)=(1+i)^m+(1−i)^m−2·1_(2 divides m) 2^(m/2).

The r=8 term vanishes. Thus, regrouping convergent series,

    Σ_(j≥0)16^j B(−1−j)=Li₂(1+i)+Li₂(1−i)−Li₂(2)/2=0.

Here is the proof of the last equality entirely by formal series. Write Li₂(x)=Σ x^l/l² and log(1−x)=−Σ x^l/l. For y=x/(x−1), the identity

    Li₂(x)+Li₂(y)=−log²(1−x)/2

holds formally over Q. Indeed y'/y=1/[x(1−x)], log(1−y)=−log(1−x), and differentiation of the left side gives log(1−x)/(1−x), the derivative on the right; the constants vanish. Specialization when v₂(x)>0 is justified on every closed subdisk of radius less than one: y has the same valuation as x, the Taylor series of 1/(1−x) is convergent there, and the log/dilog coefficients have valuations bounded below by −2 log₂(l). At 1±i the valuation is 1/2 and at 2 it is 1. At x=1+i the transformed argument is 1−i; at x=2 it is 2. The factors 1−x are −i and −1 with orders 4 and 2. The convergent formal logarithm satisfies log(u^r)=r log u on u in 1 plus the maximal ideal (differentiate the formal identity). Both logs are zero. These equalities prove the reflection with explicit constants; no p-adic continuation or value at 1 is involved.

### An exact selected-index isometry and the tagged pair bound

For x∈Z₂ put F(x)=Σ_(j≥0)16^j B(2x−j). The odd unit denominators define all terms, with uniform convergence. In the jth row the term −1/(4x−2j+1)² has divided difference at x≠y of valuation exactly 3: the denominator slope is 4 and the sum of the two odd denominator values has valuation 1. Every other term has divided difference of valuation ≥4, since its denominator slope is divisible by 8 and the sum of the two odd denominators is even. Hence v₂(B(2x−j)−B(2y−j))=3+v₂(x−y). All terms beyond j=0 have the further factor 16. Consequently F/8 is an isometry into Z₂ and gives a permutation on every finite residue ring by injectivity and equal cardinality. The compatible inverse permutations also give surjectivity on Z₂. Splitting at j=2n and using the reversed zero gives F(n)=T(n) exactly in Q₂ for every n≥0, without a transient. In particular

    v₂(T(n)−T(m))=3+v₂(n−m)  for n≠m.

The preceding project isometry for S_n gives v₂(S_n−S_m)=v₂(n−m); these are exact simultaneous functions of the same index. Abstract isometries and large residue cycles can coexist with real avoidance as in the existing two-adic models record. The new reflection concerns the initialized squared row, not a classification of its Archimedean square floors.

Define Q_i=T(i)−Z_i², an odd-denominator literal rational in [0,2Z_i+1). On the prime windows 2b<p<4b, for n<m in I set K=log₂ b, i=n+H, j=m+H. Their positive lag d satisfies d<p/16<b/4. Equal Jz implies Z_i≡Z_j mod b. Then v₂(Z_i²−Z_j²)≥K+1 (with v₂0=∞), since the sum of the roots is even. By the strict upper bound on d, 3+v₂(d)≤K. The valuations cannot cancel, giving the actual separation

    v₂(Q_i−Q_j)=3+v₂(d).

In each fixed root-word fibre the residues Q_i mod 2b are therefore distinct. At any 4≤k≤K+1, the subset of ordered off-diagonal equal-root pairs with Q_i≡Q_j mod 2^k in the length-L blocks has size ≤2|I| floor((L−1)/2^(k−3)), since the lag must be a positive multiple of 2^(k−3). At k=K+1 there are none. Restricting further to nonzero G differences preserves the upper. Such tagged pairs are only a subset of the requested ones. Under absence of w the bounded number O_w(p^s) of root words and |I| comparable to p force at least c_w p^(1−s) different gap residues modulo 2b somewhere on the window. The physical window allows this diversity; no upper bound on it is supplied.

### Which real selection is still unknown?

For any length-h word w take the length-ell word w, its nibblewise complement, then a final 4 (ell=2h+1); r is its integer, M=16^ell. Both r and −r mod M, and both minus 1, contain w, including leading zeroes as full suffix digits. Indeed high nibbles in −r are complemented since the low nibble is 4. Subtracting 1 in either case leaves all higher nibbles intact. Here r=4u with u odd. By the isometry there is a unique residue class of n mod M with T(n)≡r² mod 8M. On it,

    Q_n≡0 mod 8M   iff   Z_n≡r or −r mod M.

To see the forward direction write Z_n=4v with v odd by the square congruence. For M=2^t, v₂((v−u)(v+u))≥t−1 and one of these factors has valuation exactly 1 (allow the other to be zero). Hence one has valuation at least t−2. The reverse direction uses 8 | Z_n±r on the branch with M | Z_n∓r. The actual P_n differs from Z_n by 0 or −1 in the sense P_n=Z_n−e_n, e_n∈{0,1} eventually. Thus arbitrarily late successes of this divisibility test for every word would give arbitrarily late ordinary word occurrences, sufficient for V by an interior-cylinder choice and vanishing recurrence tail. Divisibility here is exactly the selected pair of suffixes on the prescribed progression. The raw quadratic congruence has not been shown to supply that additional canonical gap condition on the prescribed word-guard progression. A weaker, unqualified finite raw-square implication is false: at n=25 one has T(n)≡16 mod256 while Z_n≡0 mod32, so Q_n≡16 mod256 although the raw value is the square of 4 mod256. This example does not use the prescribed M=16^(2h+1) progression and refutes no eventual claim about it.

There is already a small unconditional limit on regularity of these selected gaps. Their residue sequence Q_n mod256 is not eventually periodic, even with a period that is not a power of two. For all sufficiently large n the genuine B(2n+1),B(2n+2)<0 and X_n−W_n→0 imply

    0<16X_n−X_(n+1)=16η_n−η_(n+1)=o(1).

Thus c_(n+1)=Z_(n+1)−16Z_n belongs to {−1,0,...,15}. A pair of consecutive root-square bytes uniquely determines |c_(n+1)|. Indeed compare roots z,y=16z+c and z',y'=16z'+c' with matching bytes z²≡z'² and y²≡y'² modulo 256. The previous parities agree. If v₂(y)≥4 then both increments equal 0; if v₂(y)=3 then both increments equal 8 by reduction modulo16. If v₂(y)≤2, y' has the same valuation; one of v₂(y−y'), v₂(y+y') is at most 3, so the other is at least 5. Thus y'≡±y mod32. Subtracting 16z' gives c'≡±c mod32 since z,z' have the same parity. In the allowed range this determines |c|. Mod128 alone cannot give this universal two-square decoder (z=z'=0 and c=4,c'=12).

If Q mod256 were eventually periodic, so would Z_n² mod256 be, because T(n) mod256 has period32. The decoder makes |c| eventually periodic. Any c_(n+1)=−1 places X_(n+1) strictly below the integer 16Z_n by at most 16X_n−X_(n+1)=o(1). For any fixed positive R, at every such sufficiently late event X_(n+1+j) lies strictly below 16^j·16Z_n by less than one for 0≤j≤R: propagate the deficit by multiplying by 16 and adding the positive o(1) one-step error. These floors give the next R consecutive increments all equal to 15. Infinitely many −1 events would force an entire period of |c| to be 15, contradicting its value 1 at those events. Thus only finitely many −1's occur, and c itself is eventually periodic. The recursion for Z_n and lim Z_n/16^n=π would represent π by an eventually periodic base-16 expansion, contradicting its irrationality. This proves the byte assertion. A continuous function from Z₂ to the finite byte ring factors through a fixed power of two by compactness. In particular no such function eventually represents the chosen Q_n byte. This is a weak actual-selection fact; the same proof works for other irrational periods with these signed root errors.

For clarity in the one-episode claim, after the first flag e_i=1 put
B_j=16^j Z_i. For every fixed r and sufficiently late i,
B_j−1<W_(i+j)<B_j and W_(i+j)<X_(i+j)<B_j+1 for0≤j≤r.
The upper bound uses X_(i+j)≤16^j X_i<B_j+16^r η_i and
16^r η_i=o(1). Thus the flag at i+j is exactly whether X_(i+j)≥B_j.
Once false it remains false, since X_(k+1)<16X_k. This includes the
integer crossing and gives one consecutive run of ones on each fixed window.

There is a concrete complexity cost for a length-r gap-byte string. Count only words occurring arbitrarily late, and fix r before taking late starts. On such a window the flags e_i=Z_i−P_i form at most one consecutive run of ones. From the first e_i=1, the distances of W_(i+j) below 16^j Z_i are positive and at most 16^r η_i=o(1) for j≤r; hence their true floors are 16^j Z_i−1. Once X_(i+j) falls below that integer boundary 16^j Z_i, it stays below the corresponding later boundaries by X_(k+1)<16X_k. The preceding flags were zero. Thus there are at most 1+r(r+1)/2 flag patterns. The true r+1 consecutive digits determine all r successive P_i mod256, and the raw T byte schedule has 32 possible starting classes. If D(r) and A(r) count the recurring words of length r of the ordinary digits and of the gap bytes respectively, this proves

    A(r) ≤32[1+r(r+1)/2] D(r+1).

Conversely r+1 gap bytes and one of 32 initial residue classes determine r successive |c| values. A negative c is possible only on exiting a flag-one run: if c_(i+1)=−1 then X_(i+1)<16Z_i, W_i<Z_i by W_(i+1)<X_(i+1), e_i=1, and the subsequent true and root floors agree for that step at sufficiently large i. There is therefore at most one minus sign to locate. The flag pattern at r+1 indices and sign location (r+1 choices including none) determine the digits by d_(i+1)=c_(i+1)−e_(i+1)+16e_i. The number of supplement choices is polynomial in r, giving

    D(r) ≤32(r+1)[1+(r+1)(r+2)/2] A(r+1).

Finite families of words permit counting recurring words in both bounds by discarding a finite initial part at each fixed length. The two languages thus have equal exponential growth rates (the logarithmic word counts are subadditive). Word omission implies A(r)≤O_w((r+1)² 16^((r+1)s)) by the established disjoint-chunk count. A full exponential rate log16 for these actual bytes would give V, and full digit language would give that rate. This identifies an equivalent complexity question, not a weaker independent hypothesis. The next arithmetic question is whether any superlinear quantitative lower on the recurring gap-byte word counts can be obtained from the doubly initialized 2-adic graph and the real nearest-square selection, beyond the nonperiodicity just proved. The full-rate conclusion and requisite high-divisibility distribution remain open. A tagged subset estimate or the raw T permutation does not bound the full original collision count.

Nonperiodicity already gives the linear baseline A(r)≥r+1 for every r≥1.
If A(k+1)=A(k), every recurring k-word has exactly one recurring right
extension. Discard the finitely many occurrences of all nonrecurring
(k+1)-words. The remaining sequence then follows a deterministic finite
graph of k-words and is eventually periodic. Also A(1)≥2, since a single
recurring symbol would make the sequence eventually constant. Strict growth
therefore gives the stated baseline. The next proposed superlinear lower
bound means a genuine improvement over this baseline, and would still be
far below the full exponential rate required for V.

An optional causal-source observation helps exclude one tempting interpretation. For the seven-pole rational row g_p of the prior cofactor report, thirteen consecutive exact values determine the index modulo p for sufficiently large p on pole-free windows. For fixed x,y the numerator of g_p(x+t)−g_p(y+t) with both seven-pole denominators cleared has degree ≤12 since the leading 1/t terms cancel. Thirteen distinct equalities make it identically zero. Translation by nonzero x−y cannot preserve the nonempty seven-element pole set when p>7. All seven residues survive for sufficiently large p in either row choice. Thus any actual initialized state on this interval can be viewed as a function of these past exact values. Such measurability gives no conditional independence of future source. This observation has no standalone word consumer.

No production files, theorem libraries, external source inputs, or Lean checks. Exact fixture categories are in the receipt. Synthetic equal-suffix labels in the checker test arithmetic under its premise, not the count of canonical root repetitions. The one actual raw-square counterexample tests a specific implication. The universal statements rest on the paper proofs.

### No fixed algebraic curve for the joint analytic graph

The functions used here are analytic, in addition to the isometry statements.
For the new F/8, expand each odd reciprocal-square denominator of
B(2x−j)/8 at zero. The smallest slope is4. Its degree-d coefficient has
valuation at least2d−3, uniformly in j; finitely many low coefficients are
integral by the row cancellation and unit linear coefficient. The other
slopes are divisible by8 or16. Summing with16^j preserves convergence and
coefficient valuations tending to infinity, hence gives a restricted power
series on Z_2. The original Acal analyticity is in the reflected-zero record.

Use the accepted paper asymptotics in docs/m4-shared-residuals.md: W=16^n*pi, S_n=W−E_n, n²E_n→1/64, T_(2n)=W²−F_(2n), and F_(2n)=O(n^(−2)). Set U_n=T_(2n)−S_n². Then

    S_n~pi*16^n,
    U_n=2W E_n−E_n²−F_(2n),
    U_n/S_n~1/(32n²).

In particular S_n→+∞, r_n=U_n/S_n>0 eventually, r_n→0, and S_n^(-1)*r_n^(-A)→0 for every fixed A≥0.

Let P∈Q[X,Y] be any fixed nonzero polynomial. Substitution Q(X,U)=P(X,X²+U) is an automorphism of the polynomial ring, so Q≠0. Write Q=sum c_(i,j) X^i U^j. Let D=max{i+j:c_(i,j)≠0}, and let j0 be the least j with c_(D−j,j)≠0. Then

    P(S_n,T_(2n)) /
      (S_n^D r_n^j0) → c_(D−j0,j0) ≠0.

Indeed the degree-D part, after normalization, is its nonzero constant coefficient plus positive powers of r_n. Every lower-total-degree monomial contributes S_n^(i+j−D)*r_n^(j−j0), which tends to zero by exponential growth versus each fixed power of n. Thus P(S_n,T_(2n))≠0 for all sufficiently large n (threshold depends on P). This is stronger than merely infinitely many nonzero evaluations. It also works for fixed complex coefficients, but rational coefficients suffice for descent.

Application to the common-index graph just established on paper: let Acal(x) be the established original analytic isometry with Acal(n)=S_n, and Qcal(x) the new quadratic analytic function with Qcal(n)=T_(2n). If a nonzero polynomial over Q_2 related Acal and Qcal identically on Z_2, its finitely many monomials would give a nonzero Q_2 vector in the kernel of the rational evaluation rows (S_n^i T_(2n)^j)_ij for all n≥0. Their Q-row span has a finite basis. Its rank remains the same over Q_2, so it would have a nonzero rational kernel vector as well. That vector would define a nonzero rational polynomial vanishing at ALL n, contradicting the preceding asymptotic. Hence no nonzero polynomial over Q_2 relates the two analytic functions identically. The no-polynomial-relation claim does not require analyticity of the inverse isometry. No separate assertion about that inverse is needed here.

Limits: this excludes a fixed algebraic-curve description, not growing-degree polynomial approximations modulo powers of two, arbitrary analytic methods, or any finite-field estimate with independently checked hypotheses. It does not imply a word, bound root-block repetitions or control the canonical square-gap labels. Irrationality of pi is not used here: positive nonzero W with the same tail asymptotics already gives the argument. Therefore it is a structural limitation of one possible consumer, not independent evidence of pi visitation. No claim of a generic p-adic rational-point theorem or its applicability is made.

### Frozen evidence and review boundary

Author `/root/actual_root_gap_astra`, baseline
f3eb3b1932ded131f09d24714bb74e50bce34009. Frozen
`/tmp/pi-m4-actual-square-gap.1HtZ1UCq/`: report
606f7a628521b2fad4afcc832bdc1b08810fac0b7d39eb1c53a186a838a7d561;
checker b72fbb3e2bb0ab14568669a91a6cb1fec062b48f5f54cf5091b4eb479b3cba02;
receipt 8a26228d05b8879ba20313ecb06890e66353d45994655c0e5cba1e0b653bbb1b.
Parent read the full report/checker, reconstructed the derivations and replayed
unchanged: exit0, empty stderr, identical receipt. Fixtures cover80 reversed
coefficients,32 reflected truncations,8256 actual difference valuations,
7 complete residue blocks,4 elimination identities,20 artificial equal-suffix
gap fixtures,4352 byte decoder cases, and32 guarded sign/rounding examples.
One actual counterexample at n=25 refutes a specific raw-square implication;
no actual repetition-count or digit-frequency census was performed. Finite
fixtures do not establish the infinite identities, asymptotics, complexity
bounds or nonperiodicity. Parent algebraic-graph supplement frozen at
`/tmp/pi-m4-quadratic-joint-graph-parent.md`,
SHAd0e11e5ea2f983e6e8b099bade94273bb3cb740741640e0c9675c3d9350585b1.
No Lean/code/library changes or external new analytic source input.
Independent read-only review and focused recheck completed. D1 finite-counterexample scope corrected; I1 flag endpoints and I2 linear complexity baseline made explicit. Q1 actual selection remains open; full returns and dispositions are in the existing continuation review. Full collision upper,
full gap-byte complexity, high-divisibility supply and V/M4 remain open.


## Canonical gap bytes: exact adjacent obstruction and finite-precision comparison

Baseline 3e260bc132c6f8291c33fa03a3da5063b7bdb3bd. No production edits, Lean claims, or actual pi digit computation. A(r) denotes the recurring complexity of the actual byte Q_n mod256. The question of unbounded A(r)-r is open.

### Exact local obstruction and an unaccepted finite screen

Put T(n)=T_(2n), Z_n=floor sqrt(T(n)), and Q_n=T(n)-Z_n^2. There cannot be identical consecutive **even** residues Q_(n-1) and Q_n modulo 16. Indeed T(n) belongs to 8Z_2, so an even Q residue is 0 or 4 modulo 8. If the equal residues are 0 mod8, both roots are multiples of 4 and both squares are 0 mod16. If they are 4 mod8, both roots have valuation 1 and squares 4 mod16. Either case would give T(n)-T(n-1)=0 mod16, contradicting its exact valuation 3. This shows, for instance, that an alphabet of two recurring even residues modulo16 would force that mod16 stream to alternate. It does not show an actual complexity lower beyond r+1 without extra input.

The preliminary parity-state alphabet and phase claims are withdrawn. Byte square computation needs s=Z_(n-1) mod8, not parity: shifting the previous root by 2 shifts the next root by 32, changing its square by 64 times the next root mod256. This does not invalidate the accepted two-square decoder, which uses *both* measured square bytes and does not predict the second byte from previous parity.

The corrected finite screen uses a 32-phase exact clock tau(n)=T(n) mod256 (period from the accepted isometry, evaluated by exact initialized recurrence). For a normal increment d in [0,15] the edge is (n mod32,s) to ((n+1) mod32,d mod8) with label tau(n)-(16s+d)^2 mod256. It is exact for normal integer-recursion paths. Each actual sufficiently late negative increment is followed by any fixed number of 15s, so arbitrarily late normal paths of every fixed length exist, using only the recurring alphabet after a finite prefix. Taking at least 287 normal steps permits reanchoring a 256-edge subpath at phase zero. For any proposed alphabet of size at most 3, the corrected checker found no path of 256 edges beginning at phase zero and with a compatible previous symbol. A graph with 256 vertices would need a cycle for such a path. The optional pair-cover rejection is safe: test independently each candidate pair of adjacent symbols against all preceding roots mod256, then against every next digit; a 32-phase path using the alphabet with its preceding symbol would supply such a pair in each phase. Counts (failed pair cover, passed pair cover but died, survived): size1 (96,0,0), size2 (4288,272,0), size3 (121408,21472,0). This is finite evidence not yet independently reviewed for a candidate fixed gain A(r)>=r+3, not a paper classification or Lean proof. The older files preserve the failed parity calculation, not evidence for its conclusions.

### A quasi-Sturmian rational comparison, with actual quadratic denominator and first pole residues

Let T(n)=u_n/q_n in lowest terms, q_n odd, and let R_n=rad(q_n). From the accepted log q_n=32n+o(n) and q_n dividing lcm(1,...,16n+7)^2, log R_n=16n+o(n): the possible contribution above exponent 2 is o(n) by the elementary prime-power bound and the PNT, so log q_n <= 2 log R_n+o(n), while log R_n <=16n+o(n). Put M_n=2^(8n+8). For any prescribed real target Y_n we may choose an integer j_n so that
```
T'_n=(u_n+M_n R_n j_n)/q_n,
abs(T'_n-Y_n) <= M_n R_n/(2q_n).
```
The numerator is a unit at every prime dividing q_n, so the reduced denominator stays exactly q_n. The difference T'_n-T(n) is divisible by M_n in Z_2. For each odd p^v exactly dividing q_n, the unit p^v T'_n mod p equals p^v T(n) mod p. Thus every first normalized odd pole digit of the raw quadratic remains fixed. In a linear combination with unchanged S/H and an odd-prime unit coefficient multiplying T, this perturbation also preserves any cancellation of the p^(-2) term at v=2. This says nothing about the next prime digit. The real mesh is exp((8 log 2 - 16)n+o(n)), exponentially small.

For an irrational slope rho in (0,1), let u_j^*=floor((j+1)rho)-floor(j rho), j>=0. It is not eventually periodic, since its frequency of ones is rho by telescoping. Its length-k word count is at most k+1, since the k cut points {-h rho}, 1<=h<=k, partition the intercept interval into k+1 half-open intervals on which the first k differences are constant. Define alpha with integer part 4 and fractional hexadecimal digits given by the 32-uniform coding D_0=32 fours and D_1=the same block with its second digit changed to C. Distinct aligned blocks and the nonperiodicity of u^* imply alpha irrational. Its tails lie between 4/15 and 12/15, so all its scaled real fractional parts are bounded away from both endpoints.

Write f_n=T(n)-(16^n pi)^2, positive with f_n~1/(128n^2) by the actual quadratic tail. Choose Y_n=(16^n alpha)^2+f_n in the lattice above. Then T'_n=(16^n alpha)^2+f_n+exponentially small error. Thus X'_n=sqrt(T'_n) exceeds 16^n alpha by an asymptotic positive constant times 16^(-n)/n^2, and X'_(n+1)<16 X'_n eventually (the ratio of the errors tends to 1/16). The root floor is Z'_n=floor(16^n alpha) at all late n by endpoint separation. The exact quadratic period and forcing are not preserved. The growing 2-adic agreement must not be confused with an analytic replacement: if a continuous F' on Z_2 represented T'_n on the integers, comparing along n=m+2^k would give F'(m)=F(m) for the actual analytic F, contrary to the changed real period.

Write d_n for the nth digit of alpha. Since d_n and the prior integer prefix are multiples of 4, (16Z'_(n-1)+d_n)^2=d_n^2 mod256 at late n, so the model gap bytes are tau(n)-d_n^2. All aligned 32-blocks start in the same clock phase. Consequently they are the two fixed distinct words E_0,E_1, where distinction at the changed digit follows from 4^2=16 and C^2=144. An eventual period p of the gaps would also be a period by 32p, giving period p on the aligned input bits, a contradiction. For each output start offset t=0,...,31, an r-word spans ceil((r+t)/32) input bits. Thus its recurring word count is at most
```
sum_(t=0)^31 (ceil((r+t)/32)+1) = r+63.
```
In addition Z'_n^2=16 mod128 throughout the late model, so its gap sequence mod128 is eventually periodic of exact period16 although its gap byte sequence is aperiodic. This is a global sharpness example for modulus 256 under the retained comparison hypotheses, not a claim about actual Q mod128.

The construction retains exact denominator, raw clock, raw growing dyadic congruences, leading raw odd pole units, the eventual sign and asymptotic scale of the errors relative to the substituted period, and the canonical root of *the altered rational*. The lattice rounding term means the exact real tail is not retained; the root-error leading constant depends on alpha. It drops the initialized rational T(n) itself, its exact seven-pole forcing, next odd digits, exact analytic graph equality and same-pi relationship to the unchanged first-order sequence. It does not contradict a theorem using the missing exact joint information.

### Quantitative boundary and next test

If the same lattice also fixes the second normalized digit at a set of primes p with v_p(q_n)>=2 whose log product is w n+o(n), its mesh becomes exp((8 log 2-16+w)n+o(n)). Arbitrary real steering still follows under w<16-8 log 2 and no longer follows from this mesh at w>16-8 log 2 (~10.4548). Equality is unresolved by its exponent. Taking all second digits gives mesh M_n exp(o(n)); this eliminates the present small-mesh construction but proves neither any gap complexity nor any distribution. An appropriately changed next question is whether the exact joint initialized source produces second-normalized-digit constraints at sufficient log weight, with an explicit real consumer, rather than merely additional leading-pole or fixed-dyadic tests.

A blunt stammering consumer also loses scale. Even assuming late root floors equal ordinary floors, two repeated gap words of length r+1 in the same clock phase only give matching r ordinary digits. At starts n<m this yields abs(pi-k/(16^m-16^n)) <= 16^(-r)/(16^m-16^n) for k=P_m-P_n. Pigeonhole on the phase tags of r+O(1) recurring factors gives a repeat in O(32r) starts *after an uncontrolled cutoff N_r*; hence no useful bound on exponent 1+r/m. Even if the ordinary digits themselves were quasi-Sturmian (not justified here), the Bugeaud–Kim 5/2 necessary exponent is not contradicted by the published Zeilberger–Zudilin upper 7.103205... . The [Bugeaud–Kim primary paper](https://irma.math.unistra.fr/~bugeaud/travaux/BugeaudKimFourier.pdf) gives the 5/2 statement precisely in Theorem 3.1, PDF page 6; [Zeilberger–Zudilin primary paper](https://arxiv.org/abs/1912.06345) gives the upper bound. No best-current-upper claim is needed.

The corrected checker and receipt independently exercise the finite graph, 16 synthetic aligned blocks, 512 offset identities and 37 synthetic lattice fixtures preserving exact actual reduced q_n and every leading pole digit. Figures in the final lattice fixtures use a simple rational positive n^-2 term and the exact actual rational denominator/residue, not evaluation of pi or its root digits. The infinite comparison rests on the paper argument.

### Exact polynomial for the raw byte clock

Paper algebra supplement for independent review at baseline3e260bc132c6f8291c33fa03a3da5063b7bdb3bd. This concerns raw T_(2n), not the canonical gap byte or any digit occurrence.

For the accepted squared row B(k)=sum_(r=1)^7 beta_r/(8k+r)^2, expand B(2x)/8 at0. Its degree-h coefficient is

    c_h=sum_(r=1)^7 beta_r*(-1)^h*(h+1)*16^h/(8*r^(h+2)).

The r=4 term has valuation2h−3+v₂(h+1); all other terms have at least this valuation. Thus for h≥3 every coefficient is divisible by32 (at h=3 the extra v₂(4)=2 matters). The expansion converges on Z₂, as previously established. Exact rational arithmetic gives

    c_0=1513/1225 ≡1 mod32,
    c_1=−62090449/1157625 ≡7 mod32,
    c_2=19227793394/13505625 ≡2 mod32.

Hence B(2x)/8≡1+7x+2x² modulo32 for every x∈Z₂. The proved row divided-difference valuation gives that x↦B(2x−1)/8 is an isometry of Z₂. Its value at0 is B(−1)/8=−1216/11025, divisible by2; therefore B(2x−1)/8≡x modulo2. In the reflected sum F(x)/8=sum_(j≥0)16^j B(2x−j)/8 all j≥2 terms vanish modulo32. Combining the first two terms and using the exact reflected zero,

    T_(2n)/8 ≡1+23n+2n² mod32,
    T_(2n) ≡8+184n+16n² mod256,
    T_(2(n+1))−T_(2n) ≡200+32n mod256.

This agrees with all32 residue classes independently computed from the literal rational recurrence. Those fixtures only check the finite algebra; the coefficient proof supplies the universal statement. No new source theorem, Lean declaration, canonical floor control, alphabet lower bound or V claim. In particular this does NOT justify computing a next root-square byte from the preceding root parity: (16z+c)^2 mod256 depends on z mod8 through32zc+c², not only on parity.

### Cost of forcing a dyadic gap tag

Paper argument for independent review, baseline3e260bc132c6f8291c33fa03a3da5063b7bdb3bd. Bounded question: does the new actual tagged-subset upper bound gain against the missing-word lower bound after charging the cost of forcing a tag?

Retain the no-wrap prime window 2b<p<4b, H=floor(log_16p), b=16^H, K=log_2b, I of size comparable to p, L=floor(p^alpha), alpha=(1+s)/2 with fixed omitted-word exponent0<s<1. Write J(n)=Z_(n+H)−bZ_n and q(n)=Q_(n+H). On every distinct literal collision J(n)=J(m), the independently reviewed identity says

    v_2(q(n)−q(m))=3+v_2(n−m).

For4≤k≤K+1 put R=2^(k−3). Consequently, ON THIS COLLISION SET,

    q(n)≡q(m) mod2^k  iff  n≡m modR.

Thus the arithmetic tag upper counts a residue partition of the index. It does not express a new independent restriction on a pair already known to collide. Multiple such precision tags are nested: imposing all of them is just imposing the largest R, not multiplying their moduli.

Under eventual omission the number of J values is at most C_w p^s. In each full length-L block, partition by J and n modR. There are at most C_w p^s R cells. Cauchy–Schwarz gives at least L²/(C_w p^s R) ordered pairs in the same cell, including diagonals. Sum over floor(|I|/L) full blocks, discard the final partial block, and subtract at most |I| diagonals and at most7H|I| source-equal pairs. The lower bound on tagged nonzero-source pairs is therefore

    c_w p L/(p^s R) − O(p logp).

The actual unconditional upper is at most2|I| floor((L−1)/R)=O(pL/R). If R=p^(t+o(1)) for any fixed0≤t<(1−s)/2, the lower has order p^(1+(1−s)/2−t+o(1)), whereas the upper is larger by the factor p^s. Both bounds pay the SAME factor R. At the highest precision R=b/4, R≫L eventually and the tagged upper is zero; the missing-word pigeonhole estimate supplies no off-diagonal pair there. In fact even a positive power lower needs R well below L/p^s, not just below L. There is no contradiction at any tag precision from these two estimates.

This screens only the combination of the proved tag bound with word compression and this nested dyadic filtration. It does not rule out stronger actual estimates, a different coupling, or a new way to supply tag coincidences. Such a supply must add information about the actual selected floors beyond these nested index congruences; it cannot follow merely from treating the same index congruences as independent randomness. The byte nonperiodicity and the absence of a fixed algebraic raw graph supply no quantitative conditional collision saving here.

A small-support hypothesis for the actual q labels would be sufficient but has no evidence: within each fixed J fibre, q mod2b is injective, so omission forces at least c_w p^(1−s) different labels somewhere in the window. For a fixed w, an upper o_w(p^(1−s)) on the total labels along cofinal primes in these no-wrap windows would contradict omission. This is only a sufficient hypothesis: no such small-support bound or actual label distribution is claimed, and no finite digit census is used.

### Frozen evidence and acceptance boundary

Frozen corrected Sol author packet `/tmp/pi-gap-complexity-sol.jBC3d5/`:
report77b1b99352c2a66b8dc5c69d2ece69b9bd5808639ee940bfeca9683373a7ad8f;
checkerd2c5505586d2df55fe18f1cd9c17bf232587ee0a1eb23daa847efa6c83e84e65;
receipt46fb1918c079d606212bc0864027df884b35fddfe4207807a27343a20b3ad9cd;
retraction4db1ed2ffd189e9069b4c97d0b196d54aa6e8d50555984d8b01bd30c6a2896c9.
Parent read the full corrected report/checker/retraction and replayed unchanged:
exit0, empty stderr, identical receipt. Failed parity-state files remain
historical, with all their alphabet/phase conclusions explicitly withdrawn.
No actual r+3 or r+4 complexity lower bound is accepted. The corrected
8-state enumeration remains only finite candidate evidence, not a paper
classification or kernel proof of an actual alphabet bound.

Parent tag-cost supplement:
`/tmp/pi-m4-gap-tag-cost-parent.md`,
SHAa48e3923da623a4344f47b097b11cbcfb18d6af08a63a6949e97ccc582df8042.
Parent byte-clock supplement:
`/tmp/pi-m4-quadratic-byte-clock-parent.md`,
SHA3d00cca5e490ffb40ca5ea3e51321eddc907569772e3e4ea1c04a0a0db8e7c3b.
Parent reconstructed the coefficient and sieve-free lattice arguments.
Bugeaud–Kim Theorem3.1 statement was read and PDF page6 visually inspected,
local `/tmp/pi-m4-gap-complexity-sources/bugeaud-kim.pdf`,
SHAdadbafc5e39d056c37e1bc3ff8412178c8551b780868064489f6ef1ed783c5e4.
The primary Zeilberger–Zudilin v2 abstract/title supplies only the stated
published upper bound; no claim to audit its proof or identify the latest
bound. Neither external theorem is an input to the comparison model.
Python urllib had a local certificate-chain failure; curl downloaded with
normal verification. Existing native PDFKit rendered the page without an
installation. No permission, trust-store or TLS setting was changed.

Independent read-only review and focused recheck completed without defects. I1 exact-tail wording and I2 no-wrap/support scope were clarified and rechecked; Q1 actual joint consumer remains open, Q2 finite candidate certificate is deferred. The surviving exact local obstruction and model
supply no stronger actual recurring complexity lower than the reviewed r+1.
Full collision upper, actual high-divisibility supply and V/M4 remain open.
No Lean/code/library changes or actual digit-frequency census.


## Second pole digits, guarded positive square roots, and window coherence

Paper derivation at baseline a627d298c76163a6b799ab9fe122483219f3d106, with the elementary finite rational locking core now implemented separately in Lean. The actual quadratic source application and asymptotics remain paper mathematics; no new dependency. All logarithms are natural. The established quadratic normalization is A_i=16^i, X_i=16i+7, T_i=sum_{k=0}^{2i}16^{2i-k} B(k)=A_i²π²+f_i, f_i>0 eventually, f_i~1/(128i²). Here B(k)=sum_{r=1}^7 β_r/(8k+r)² with β=(16,-16,-8,-16,-4,-4,2). Write T_i=u_i/q_i reduced with q_i odd. The accepted inputs are q_i|lcm(1,...,X_i)², log q_i=32i+o(i), log rad q_i=16i+o(i), and the previously proved nonzero bounded-cofactor leading terms for all sufficiently large primes at any fixed cofactor cutoff. We use the PNT as in that analysis. No new outside analytic estimate.

### Actual second digit

Let p be odd, p²>X=X_i, p≤X, l=floor(X/p). Include all multipliers a=1,...,l, assigning zero to 8|a. For r=ap mod 8 nonzero, k=(ap-r)/8 lies in [0,2i]. Every supported denominator divisible by p occurs once in this list. Every other term in p² A_i^{-2} T_i vanishes modulo p². Define b=(0,16,-32,-16,-64,-16,-32,16) periodically modulo 8, c_a=b_a/(a² 2^floor(a/2)), C_l=sum c_a, H_l=sum a c_a. Let χ(p)=(2/p) and q_p(2)=(2^{p-1}-1)/p. In Z localized at p,

    p² A_i^{-2} T_i ≡ C_l - (p/2)q_p(2) H_l  (mod p²).

Indeed the singular summand is β_r 2^{(r-ap)/2}/a², equivalently b_r 2^{-floor(a/2)}(2^{-(p-1)/2})^a/a² since r≡a mod 2. For odd a the table gives b_r=16χ(ap) (the mod-8 character); for even a the table is constant on odd-unit multiples of each residue. Thus χ(p)^a b_r=b_a. The p-unit t=χ(p)2^{-(p-1)/2} reduces to 1 by Euler and has t²=(1+p q_p(2))^{-1}; hence t≡1-p q_p(2)/2 mod p². This proves the identity including the sign. The actual canonical second digit is obtained by reducing the whole rational expression modulo p² and taking the quotient by p after subtracting the representative modulo p; the rational C_l itself may carry. No distribution of Fermat quotients is used. The first five c's are 16,-4,-8/9,-1,-4/25. Their initial H_l are 16,8,16/3,4/3,8/15. Each first-five C_l>0, so at fixed l≤5 eventually v_p(q_i)=2; each H_l is also a unit for large p. The correction determines q_p(2) mod p in these bands. The five-band formula does not require p to have a particular class mod 8.

For fixed L≥1 take X_i/(L+1)<p≤X_i. Eventually p²>X_i and v_p(q_i)=2 throughout (for larger fixed L use the reviewed positivity argument). The sum of log p is [16−16/(L+1)]i+o(i). The two-pole mass is 32i/3 and the five-pole mass is 40i/3. Four poles cost 64i/5. Define d_L=16/(L+1), c=log16. Against a mesh that matches all first digits and the growing dyadic class below, the step in T has exponent 2c−d_L. Two poles cross the signed square-error scale, four still lie below whole root-cell width exp(ci), and five cross it. A coarse step does not prove permitted suffixes absent or present.

### Lattice and fixed-gap denominator bounds

Set M_i=256 A_i². For alterations with denominator exactly q_i, matching (i) T_i mod M_i in Z_2, (ii) p^{v_p(q_i)}T_i mod p for every p|q_i, (iii) that normalized unit mod p² at the specified band, gives the exact lattice

    T'_i = T_i + M_i v_i,    v_i ∈ (1/D_i) Z,
    D_i = q_i/(rad(q_i) product_band p).

Here matching the published p² A_i^{-2}T_i mod p² is equivalent because A_i is a p-unit and v_p(q_i)=2. For finitely small i one should use only band primes with v_p(q_i)≥2 dividing q_i; the assertions are eventual. Congruences follow after multiplication by q_i and CRT; numerator primitivity at p|q_i is preserved. An optional additional condition matches the FULL normalized unit mod p^{v_p(q_i)} at every p≤sqrt X_i dividing q_i (equivalent to integral T'_i−T_i there). This removes those primes entirely from D_i and costs O(sqrt X_i log X_i)=o(i) more log precision, since v_p(q_i)log p≤2log X_i. Both constructions preserve dyadic precision; higher p digits at small p are a separate optional hypothesis.

All primes of D_i are ≤X_i/(L+1). Exponents above one contribute O(sqrt X_i log X_i), because v_p(q_i)≤2 outside p≤sqrt X_i. For any fixed h≥1, log lcm(D_i,D_{i+h}) ≤ d_L i+o_h(i) by bounding their union with the primes through X_{i+h}/(L+1) and applying the same prime-power bound. The log of each D_i is d_L i+o(i), from the indicated conductor and band masses. These estimates hold with or without the extra saturation. Using the product in place of the lcm loses the two-pole conclusion.

### Elementary finite rational locking lemma

For consecutive members of a finite chain let v_i∈D_i^{-1} Z, D_i≥1. If for each edge i,j,

    |v_j−v_i| < 1/lcm(D_i,D_j),

then all values equal a constant v, with reduced denominator dividing the gcd of every D_i on the chain. Indeed multiplying each difference by the lcm gives an integer of absolute value below 1. If two endpoint denominators are coprime and |v|<1 somewhere, every v_i=0. The numerical finite-chain core is kernel checked in [RationalLock.lean](../PiDisjunctivity/RationalLock.lean): positive allowed denominators D, divisibility of each rational denominator into D, strict adjacent absolute-difference times allowed-LCM bound below1, and, for zero reconstruction, coprime endpoint grids and initial absolute value below1. The three exported theorems are rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one, rat_finite_chain_eq_of_den_dvd and rat_finite_chain_eq_zero_of_den_dvd. They assert only generic rational arithmetic. The actual second-digit, PNT, growth and carry premises in this paper application are not formalized by those exports.

On a fixed progression of spacing h, suppose T'_i has one common positive period α with T'_i=A_i²α²+O(i^{-2}). Then v_i=(α²−π²)/256+O(i^{-2} A_i^{-2}). For L=2, d_2=16/3<2c, so on all sufficiently large progression edges the preceding strict inequality holds. The shift (α²−π²)/256 is rational and equality eventually makes the squared tail identical, not merely comparable. An O(1) squared error suffices as well. Without the extra saturation or further input this does not rule out a rational shift.

At L=5 one can instead consume the actual scale of root words. Require 3A_i≤sqrt(T'_i)≤5A_i (full positive lift) and |Z'_{i+h}−16^h Z'_i|≤C_h with Z'_i=floor sqrt(T'_i). This includes candidate floors within a fixed error of the prefixes of any one real expansion in the interior of that coarse range. Restoring the two fractional parts gives |sqrt(T'_{i+h})−16^h sqrt(T'_i)|≤C_h+16^h+1. Divide by A_{i+h}, take difference of squares with both normalized roots ≤5, and subtract the corresponding normalized actual squares π²+f_i/A_i² to get |v_{i+h}−v_i|=O_h(A_i^{-1}) (constant depends on the specified C_h). Since d_5=8/3<c, all sufficiently large such edges lock. This uses the integer part and handles either floor crossing. No comparison to a modular square root is involved.

With complete small-prime saturation start at sufficiently large n on the progression and end at m on it with sqrt X_m≥X_n/(L+1). All primes in D_n are absent from D_m. A terminal m=O_h(n²) suffices. Apply the exact lemma: the normalized coarse range at n gives |v_n|<1 from 9≤T'_n/A_n²≤25 and the analogous eventual actual bounds. Thus T'_i=T_i identically on the finite coherent chain at L=5. The analogous saturation also forces the two-pole common-period shift to be zero under the same coarse bound. The literal giant interval [3A_i,5A_i] contains both the actual period and the previous 4/C altered period in its interior; no prior identification of α with π is assumed. This excludes the previous permanently altered root model once all additional hypotheses are imposed. There is no inference that an avoided word invalidates the initialized chain. Lack of overlap of the strict exponents d_L>c for *nearest-point* root-cell steering versus d_L<c for locking does not settle root-suffix steering; the following construction addresses that distinction.

### One actual-congruence window can still spell an arbitrary prescribed block

Use L=5 with the optional small-prime saturation included. Fix 0≤η<d_5/c−1/2 (about 0.4618), take m=n+H with H=floor(ηn) or more generally H/n→η, and G=gcd(D_i : n≤i≤m). Then log G=d_5 n+o(n). Upper bound by D_n. For lower bound fix K sufficiently large; all primes X_m/(K+1)<p≤X_n/6 appear with v_p(q_i)=2 for every i on the window. Indeed l≤K uniformly, l≥6 at the left endpoint (including equality), and all the finitely many exceptions in the bounded-cofactor unit argument eventually disappear. They are outside the second-digit band for every i, and exceed sqrt X_m eventually. Thus they divide each D_i. PNT gives liminf n^{-1}log G≥16/6−16(1+η)/(K+1); let K tend to infinity after taking n large. This proof is uniform for each fixed η,K and uses no conditional random-prime input.

On this interval make a single shift

    T'_i = T_i + 256 A_i² j/G,      α=positive sqrt(π²+256j/G).

This keeps the reduced q_i, all specified local digits, the exact initialized forcing differences T'_{i+1}−256T'_i=T_{i+1}−256T_i, and the entire signed actual tail f_i relative to α. It can enter the window with a changed seed; it does not keep the original initial value throughout its history. For any prescribed H+1 hexadecimal digits, including leading zeroes, there is a j making those the successive terminal digits of floor(A_i α), i=n,...,m, and the same digits of floor sqrt(T'_i). One can require α→any prescribed γ in (3,5) as n→∞, even γ=π. The period α and shift j/G may change between windows.

Here are details that ensure either endpoint of a real cell is correctly charged. Write A=A_m, B=16^{H+1}, Δ=256A²/G. For real j put f(j)=sqrt(A²π²+Δj), on its positive domain. We have B/A→0, A/(GB)→∞ (exponent c−d_5>0 after division by n), and sqrt(AB)/G→0 (exponent c(1/2+η)−d_5<0). Pick a positive multiple k of B nearest Δ/(2γ A). Then y*=Δ/(2k)=(γ+o(1))A; j*=(y*²−A²π²)/Δ has f'(j*)=k. The literal tangent identity is

    f(j)−k j = y*−k j* − (f(j)−y*)²/(2y*).

To the right of j*, let f(j) increase from y* to y*+4 sqrt(y* B). The tangent residual decreases by 8B. For integer samples in that interval including the two nearest outside endpoints, consecutive f values differ by O(Δ/A)=O(A/G). Their residuals therefore differ by O(sqrt(AB)/G+A/G²)=o(1), from the exact square difference; endpoints incur the same bound. This interval is inside the domain and f(j)/A→γ uniformly because B/A→0. The decreasing integer-sampled residual thus reaches some translate of (b+1/3,b+2/3) modulo B for any 0≤b<B. Since kj is divisible by B this gives full floor f(j) mod B=b with fractional margin ≥1/3. At earlier indices i=m-s the corresponding fractional part of A_i α is between 16^{-s}/3 and 1−16^{-s}/3 from radix division of the terminal integer and fractional part. Uniformly for i≥n, sqrt(T'_i)−A_i α= f_i/(sqrt(T'_i)+A_i α)=O(16^{-n}/n²)=o(16^{-H}) since η<1. Thus every literal root floor equals floor(A_i α) and they give the specified block, even for long final runs of 0 or F. Taking all 4s, or a constant nibble avoiding any requested fixed nonempty word inside the block, gives a guarded omission fixture. The window may be anchored at indices of any fixed arithmetic progression, since the construction holds for all sufficiently large n. This does not impose an independent phase or suffix predicate for the altered period at that index; simultaneous arbitrary-word and independent-guard realization is not proved. One must not infer global avoidance or any actual success at a permitted shift. The finite calculation uses sqrt(T'_m) itself in place of A_m α; their difference is exponentially smaller than the terminal interior margin.

### Status and next test

The two- and five-cofactor second digits give concrete real rigidity, and five bands with small-prime saturation can reconstruct the initialized positive floors from sufficiently long bounded-carry chains in [3,5]. Even with actual-window forcing and exact same signed tails relative to its single chosen period, a window of relative length η<0.4618 can support any prescribed root block after changing the entering seed. Thus a guard must use stronger information or relate windows; increasing local precision past the width of a root cell does not certify even one fixed suffix. The identity shift is still consistent if the actual π orbit omits a word. Neither reconstruction nor the artificial suffix realizes a positive target for the exact initial seed. No V, M4, empirical frequency, or kernel claim.

A changed question is to impose the *fixed incoming numerator* on the surviving window classes, rather than count all rational shifts: compare adjacent guarded windows and test whether an exact incoming-seed congruence or boundary estimate can rule out the zero class when the chosen word is absent across both. The shared normalized denominator loses all factors once the small-prime endcap is reached, while the zero class survives every such sieve; a useful estimate must act on the literal selected floor of that class. A separate quantitative finite problem between these regimes is whether the initialized-pole comparison still admits a completely prescribed root block at relative lengths η≥d_5/c−1/2 (the elementary tangent sweep no longer gives the spacing margin); when η>d_5/c, there are only O(G) shifts in the fixed coarse neighborhood, fewer than the 16^{H+1} candidate blocks. Neither finite question assumes that V follows.

Checker is standard-library exact integer/rational arithmetic. It independently sums B, compares the p² identity and Fermat correction, checks a finite LCM chain and coprime endcaps, and constructs synthetic positive rational heads with four prescribed suffixes and coherent roots. It does not inspect actual digit frequencies or infer the asymptotic results from fixtures.

### Evidence, kernel boundary and review status

Author frozen packet `/tmp/pi-second-digit-consumer.JIvBAQua/`: report
1dd94a44256483887139bff3fcea235ba76b30901e67f61cf066d26e84d22f15;
checker007c4d2fd382d1b0bdc45c3f27afdc5c667b36a84aec7ee9c6d89fd6444ce4ac;
receipt4a478b90f27aaeb94ea4fd0dfbd270fa6185a70c7899a89d6038f8f5a847d0dc.
Parent read the full packet, reconstructed the prime-square formula, locking
bounds and tangent construction, and replayed unchanged: exit0, empty stderr,
identical receipt. Fixtures:2270 actual prime-square identities,134 adjacent
finite LCM bounds, a coprime endcap pair and4 altered coherent windows with
prescribed0000,4444,ffff,01f4. These are source identities and synthetic
changed-entry windows, not an actual digit-frequency or repetition census.
The finite LCM checks do not assert an eventual threshold for the analytic
carry estimates. The universal claims are the paper arguments above.

Parent implemented only the generic arithmetic core. An early root-import
probe checked full exported signatures and boundary instantiations before
extending [Test.lean](../Test.lean). The final full build passed7301 jobs;
Test.lean passed with three new exact-output standard-axiom guards. A local
cast/absolute-value rewrite needed a denominator-specific sign proof; a test
normalizer left Odd3 open and was replaced with kernel decide for the concrete
coprime2,3 fact. Neither was a mathematical failure or a proof bypass.
Strict spacing at product1, a nonzero constant chain, zero-length and
length-two zero reconstruction, and the magnitude-one boundary explicitly
instantiate the exported theorems. No project axiom, unsafe shortcut or pin
change. Independent mixed mathematical/Lean review and focused recheck completed without defects. I1 independent-guard scope and I2 uniform-error summary were clarified and rechecked; Q1 actual zero-class word selection remains open. Full returns and dispositions are in the existing continuation review. The source
application remains paper-level and the actual selected zero class has no
proved target word. V/M4 remain incomplete.


## Two initialized quadratic edges and regular gap digits

Paper investigation at baseline29cf6fc1c0f2684033402b09edb3c651192422ba.
Independent review and focused recheck are complete. No Lean change or new analytic assumption.
The statements below use the previously reviewed quadratic identity, tail
asymptotic and ordinary PNT; they give no V/M4 acceptance.

Let A_i=16^i, X_i=16i+7, T_i=sum_{k=0}^{2i}16^{2i-k} B(k)=A_i²π²+f_i with B(k)=sum_{s=1}^7 β_s/(8k+s)², β=(16,-16,-8,-16,-4,-4,2), f_i~1/(128i²)>0. Put Z_i=floor sqrt(T_i). Eventually Z_i differs from P_i=floor(A_iπ) by 0 or 1. For h≥1 put r=16^h and D_i=T_{i+h}−r²T_i; D_i is the 2h rows strictly after 2i with the original integer powers of 16. D_i=f_{i+h}−r² f_i<0 and |D_i|=O(r²/i²) uniformly for i large, all h≥1 (use e.g. factor-two one-sided comparison with 1/(128i²), r²≥256).

### The concrete false two-window consumer

Keep T_n, its numerator, all real and rational heads and all subsequent forcing literally fixed. Fix B=16^k with k≥1 and one integer b in [0,B). Keep the exact entering y_n=Z_n. At every i>n set y_i=Z_i+1 if Z_i=b modulo B, and y_i=Z_i otherwise. Then no trial endpoint i>n ends in b, on two adjacent windows of any lengths. Every trial satisfies |T_i−y_i²|<2y_i+1 (if raised, y_i²−T_i≤2y_i−1) and is within one of the correct root floor. Carries y_{i+h}−r y_i have absolute value O(r) uniformly from |y_i−A_iπ|≤2 eventually. Enlarging a bound for bounded carries is allowed here; coherent ordinary radix carries 0,...,r−1 are NOT proved. All principal pole digits of T_i−y_i² are identical to those of T_i−Z_i² at every pole, since an integer was subtracted; the same holds after dividing by A_i² at every odd prime. This includes the actual second normalized digit and its entire rational carry. Thus the unsigned gap bound, full principal data and bounded carries do not certify the terminal word of an arbitrary lift. The signed half-open real bound 0≤T_i−y_i²<2y_i+1 rejects EVERY raised lift. Under actual avoidance y=Z throughout the tested positions, and there is no contradiction. There is no change to the source even in the countertest. The arbitrary trial sequence is not an alternative literal floor or an alternative π expansion.

At a raised position a fresh p in (X_i/2,X_i] has a unique double pole with p-adic unit coefficient. The first regular digit after subtracting the common normalized pole part changes by −A_i^{-2}(2Z_i+1) modulo p. Misses divide 2Z_i+1=O(16^i); their total log weight is ≤i log16+O(1). Thus at least (8−log16)i+o(i) log weight detects any specified raise that actually occurs. This is conditional on a raise, with no lower bound on the number of raises.

### Actual coupled restriction

Use any integers y_0,y_1,y_2 at j=i,i+h,i+2h, respectively. Write d=y_1−r y_0, e=y_2−r y_1, |d|,|e|≤C r with C fixed. The actual Z triple qualifies. Let G_j=T_j−y² at its corresponding index and Q_i=G_{i+h}−r²G_i, Q_{i+h}=G_{i+2h}−r²G_{i+h}. Then

    Q_i = D_i−2r d y_0−d²
    d Q_{i+h}−r e Q_i = F(i) = d D_{i+h}−r e D_i−de(rd+e).

For all common fresh primes X_{i+2h}/2 < p ≤ X_i, each of the three normalized heads has EXACTLY the same sole singular summand H_p=16^{-k_p} β_s/p², s=p mod8, k_p=(p−s)/8. Its order is −2 as β_s is a signed power of two. Set L_j(p)=(A_j^{-2}G_j−H_p) mod p (p-integral). These are regular digits in the common exact subtraction convention; canonical digit representatives add the same p-dependent carry at all three endpoints. All three L equal iff Q_i=Q_{i+h}=0 modulo p, since modulation multiplies the successive normalized differences by the unit A_{j+h}². Thus equality requires p|num F(i), or p|num D_i when d=e=0. The Fermat-quotient part of H_p cancels identically in this test.

For fixed h, F(i)≠0 eventually if (d,e)≠(0,0). Both nonzero and rd+e≠0 leave a nonzero integer limit for each possible pair as D→0. If rd+e=0 with d≠0 the combination is d(D_{i+h}+r²D_i)=d(T_{i+2h}−r^4T_i)≠0. If exactly one is zero the relevant single D is nonzero. The rational numerator has magnitude i^{O_h(1)} from the fixed rows, also true for D_i. Hence at every sufficiently large i at most O_h(1) common fresh primes have triple equality. Importantly this same theorem applies to any bounded-carry trial, independent of the sharp real gap, so no particular word is forbidden by it.

### Two linearly growing windows at the unchanged source

Take h=floor(i/100). If d≠0, exclusive primes X_{i+h}<s≤X_{i+2h} have total log weight 16h+o(i). Each occurs as a unique double pole in T_{i+2h} (endpoint ratio <2) and in D_{i+h}, while T_{i+h}, T_i and D_i are integral there. Since log|d|≤h log16+O(1), some such s does not divide d. Then F has an uncancelled double pole and is nonzero. For d=0,e≠0 use F=−reD_i, for both zero use D_i.

The denominators of D_i,D_{i+h} divide the square of the LCM of [16i+8,16i+32h+7], of length L=32h; all 4h raw rows fit. Put N=16i+32h+7. For any prime power with maximal exponent a in that interval, put b=floor(log_p L). For b<j≤a the interval contains a multiple of p^j while floor(L/p^j)=0, so each contributes at least one to v_p(binomial(N,L)). The remaining Legendre terms are nonnegative. If a≤b the exponent is already supplied by lcm(1,...,L). Thus this interval LCM divides binomial(N,L) lcm(1,...,L). From binomial(N,L)≤(eN/L)^L and PNT, the log squared denominator is ≤2L[2+log(N/L)]+o(i). Also |F|=O_C(r^4) from its formula and the bound on D, and this bound applies to D alone. Thus the total log weight with all three regular digits equal is ≤log|nonzero numerator| ≤ [0.64(2+log51)+0.04log16]i+o(i)<3.91i+o(i). The available common fresh weight is 7.84i+o(i), so at least 3.93i+o(i) detects movement on one of the two adjacent edges, for EVERY sufficiently large i including any prescribed actual carry fibre that exists. No lower bound on a specified carried word. For a coherent countertest choose the same entering root y_0=Z_i and append a repeating digit c avoiding the specified nonempty word (choose c whose constant word differs from it). Use that same integer digit expansion for both windows: the motion bound holds with the original T throughout even here. This countertest loses the real unit gap at subsequent positions in general. It asserts no independent suffix guard. It is separate from the unsigned-gap, generally incoherent edit test.

### Fixed prime and logarithmically long words

For a fixed odd p sufficiently large let h=floor((log_16 p)/2), r=16^h, and use the physical starts with X_{i+2h}/2<p≤X_i. They form an interval shorter than p, i comparable to p, with all 4h intervening rows p-integral. For any fixed d,e modulo p, not both zero, and fixed scalar v modulo p, the number of those actual starts with those carries and d Q_{i+h}−r e Q_i=v mod p is ≤56h. Indeed the rational function F(t)−v over F_p uses distinct denominator factors 16t+8j+s, 1≤j≤4h, 1≤s≤7, because p>32h+7. Its common denominator is their squared product, degree 56h. If d≠0 the last row of the second block has a unique double pole with nonzero coefficient (take s=7). If d=0 and e≠0 use the last row of the first block. Hence its cleared numerator is nonzero, degree ≤56h. For d=e=0 modulo p use scalar Q_i=D_i instead; D_i(t)−v has a double pole and the same bound. These bounds also hold for arbitrary trial integer triples. In particular any occurring pair of residue carries with multiplicity M demands at least M/(56h) distinct such scalar tags, and any fixed joint pair of increments (Q_i,Q_{i+h}) occurs at most 56h times in that carry fibre.

For a fixed actual omitted ordinary word w, of length k≥1, an ordinary block of length 2h after i has at most C_w 16^{2hs} possibilities with s=log_16(16^k−1)/k<1, by partition into disjoint length-k boxes. The two actual carried root blocks are the ordinary two with endpoint corrections δ_{i+h}−rδ_i and δ_{i+2h}−rδ_{i+h}, δ_j=Z_j−P_j in {0,1} eventually. At most 8 root pairs per ordinary pair. Thus any fixed increment pair, for example (0,0), occurs at O_w(p^s log p) physical starts under eventual omission. This is a joint intersection upper only. One possible extra premise for this specific consumer would be a cofinal supply of primes where the actual zero-pair count dominates p^s log p for that w. No argument supplies that premise and it is especially demanding: even without omission, at logarithmic h there is little all-prime supply. For i comparable to p, r≤sqrt(p)=O(sqrt i), both D are O(r²/i²). If d,e,rd+e nonzero, the ratio of the two nonconstant terms' combined absolute bound to |de(rd+e)| is ≤|D_{i+h}|+r|D_i|=o(1). The other cases reduce to a nonzero single forcing as above. Thus F (or D_i) is again nonzero, with log numerator O(h log i) even by the blunt product denominator. At fixed i only O(1) values of h(p) arise across the indicated comparable p; for actual y=Z the pair d,e is fixed for each such h. Hence all zero-pair primes at i have total log weight O((log i)^2). Summing at i comparable to P, the mean count per prime in [P,2P] is O((log P)^2) by PNT. This does not exclude unusual individual primes. A large count at a positive proportion of primes is unavailable even before imposing word avoidance.

### Boundary and next question

The unconditional forcing restriction is genuine even on linear windows but is valid for artificial avoiding carry paths. It does not select the rooted real floor. The trial edit demonstrates that the source's fixed-base principal digits cannot distinguish any pair of integer square subtractions, regardless of their distribution. The first new place seeing such changes is the regular digit, and exact source regular-label oscillation can all take place inside a single avoiding carry fibre. The lower count required for the displayed zero-pair consumer is wholly unsupported. No ordinary word-fibre upper follows.

A different next test is a *moving* pair of comparison regular increments computed from an independent real enclosure (e.g. the original linear BBP head), with their exact values as functions of the shared physical t charged in the rational-function zero count. One needs both a source lower on matches AND a nonidentity/dimension bound after inserting those actual moving predictions. First split out comparisons with the same residue carries (d,e): their eliminated scalar is F(i) identically even with a different entering seed. On the zero-carry fibre Q_i=D_i is also an identity. A match lower must not count only these automatic cases. Substitution of the true unknown floor or freeing two arbitrary labels defeats that test. The normalized pole part cancels from every comparison above. No fixed-base Fermat quotient distribution would establish the missing coupling by itself.

For a positive V transfer one needs arbitrarily late genuine word visits with room: for target (a,b) take a finite closed radix cylinder strictly inside it with positive distance from its endpoints to a,b, use the ordinary digits of frac(A_nπ) (terminal residue at n+k for a k-digit word) and then the established decaying BBP error to obtain bbpRecurrence(n+1) in (a,b) past every threshold N. If placing only a Z terminal residue instead, control the possible endpoint carry, e.g. a uniform ordinary fractional margin away from 1 at the terminal index. No such placement has been derived.


### Fixed-base source-contract screen

The actual second pole digit contains q_p(2) with p varying. Shparlinski,
[*Fermat quotients: Exponential sums, value set and primitive roots*,
arXiv1104.3909v1](https://arxiv.org/html/1104.3909v1), Section1.1, Theorem8
and Corollary9, studies S_p(a;N), a sum over bases1≤u≤N. Its average over
primes retains this base sum; the cancellation corollary requires growing
N≥P^epsilon. Setting N=2 does not give fixed-base cancellation. Cobeli,
Zaharescu and Zhang, [*Pattern formation Statistics on Fermat Quotients*,
arXiv2506.17684v1](https://arxiv.org/html/2506.17684v1), Theorem1 averages
b=1,...,p−1, and Theorem2 averages matrix positions for fixed geometric
patterns. Neither supplies q_p(2) distribution across primes or the needed
root-word correlation. This is a mismatch with these particular contracts,
not an exhaustive literature claim. Only the relevant statements and context
were inspected, not their full proofs. No fixed-base marginal law alone
would justify a word-sensitive conditional estimate without a further bridge.

### Evidence and limits

Frozen author packet `/tmp/pi-regular-gap-pair.Zhi9xyYW/`: report SHA-256
b06a9180036d2bc98cad9604ec3de59204c568cab04dbdddb47ef14280fcbbf3;
checker04345574b8bfafa97eb268cdfc5b508a7162fa88df10efc119c3b8243be62547;
receipt669166dd6f1e6a3b59e9679b93aa79948a3e5758fedf6e9845fd7a42ad23fdf7.
Parent read the full report/checker, reconstructed the identities and unchanged
replay exited0 with empty stderr and identical receipt, saved at
`/tmp/pi-m4-regular-gap-parent-replay.txt` and
`/tmp/pi-m4-regular-gap-parent-stderr.txt`. Fixtures:13 unsigned-gap tests,
234 eliminations,5760 regular-label and raised-lift tests each,821 exclusive
pole tests,3485 interval-LCM tests,5490 field-fibre entries. These are exact
finite screens, not asymptotic verification or a pi digit-frequency census.
The universal claims remain paper arguments.

Root's source screen is `/tmp/pi-m4-fixed-base-source-8mrpr9kf/report.md`.
Cached HTML SHA-256:1104.3909v1
57876ececd2cf2261cea6edb2ab05229a90f99517e94bd63a7ad6807b0d86f83;
2506.17684v1
25d014e557df26ac71ccc483b38b6e0110b056494b8bfc0d117b99d621af4bf7.
No new source theorem, proof axiom, dependency, or formalized source input.


## Moving linear-head predictions and sparse regular matches

Paper investigation at baseline7507cdf034111ade48d944e6fa08f421c3371783.
Independent review and focused recheck complete. No Lean change, new analytic input or V/M4
acceptance. The exact initialized linear source and quadratic root floors
remain fixed in the match theorem; the finite countertest states its seed
change explicitly.

### Physical range and the two predictions

Write S_j=16^j π−t_j, t_j>0 and O(j^-2), T_j=16^(2j)π²+f_j, f_j eventually positive and O(j^-2). These are the original exact linear and quadratic BBP heads in the project. Z_j=floor sqrt(T_j), P_j=floor(16^jπ), and eventually Z_j=P_j+ε_j for ε_j in {0,1}. Take a prime p sufficiently large and h=O(log p), h≥1, r=16^h. Put X_j=16j+7. Physical starts i satisfy X_(i+2h)/2<p≤X_i. The interval length is p/16+O(h+1), hence <p. Remove its possible upper endpoint p=8(i+2h)+5. All linear heads through i+2h are then p-integral: the largest possible denominator 8(i+2h)+6 is <2p, and only the excluded odd number above 8(i+2h)+3.5 can equal p. The remaining starts form an interval. All intervening quadratic short rows are p-integral, although individual T_j have a common pole. All field comparisons below use units for the normalized versus unnormalized differences.

Put u=i, v=i+h, w=i+2h. Let a=S_v−rS_u, b=S_w−rS_v, D_0=T_v−r²T_u, D_1=T_w−r²T_v. For a triple of integers y_0,y_1,y_2, write d=y_1−r y_0, e=y_2−r y_1. The two Q's are successive differences of T_j−y_j² with multiplier r² (here y_j indexes the corresponding endpoint). The proposed raw H's are the analogous differences of E_j=T_j−S_j². In particular

    H_0=D_0−2r a S_u−a²,   H_1=D_1−2r b(rS_u+a)−b².
    Q_0=D_0−2r d y_0−d²,   Q_1=D_1−2r e y_1−e².

The match event is Q_0=H_0 and Q_1=H_1 modulo p. A necessary condition is equality of the scalars with weights (−r e,d). The integer triple always has scalar F=dD_1−r eD_0−de(rd+e). Subtraction gives

    dH_1−r eH_0−F = −2r²(db−ea) S_u + C,
    C=−2r d a b−d b²+r e a²+de(rd+e).                         (1)

There is no D on the right, and in fact each Q−H already cancels D. Only the actual choice y=Z can retain the quadratic source through the floor. In particular the earlier 56h upper for *fixed* scalars cannot be invoked after substituting this moving value.

For fixed d,e in F_p not both zero, a(t) and b(t) use the two disjoint successive sets of h translated rows of the same coefficient A(t)=4/(8t+1)−2/(8t+4)−1/(8t+5)−1/(8t+6). Their 8h linear denominator factors are all distinct for p>16h+6, and all four residues and row multipliers are nonzero. Thus db−ea is not identically zero. With the product of the 8h factors as common denominator M, write a=U/M and b=W/M. The coefficient has at most 8h exceptional regular roots. Away from them, (1) requires S_i=R(i), where R=C/[2r²(db−ea)]. Its numerator after clearing is at most degree 16h, with denominator 2r²(dW−eU)M of degree at most 16h. This is a rational *target* for the true S_i. It does not represent S_i at every start.

When d=e=0 the scalar comparison is always true. The full pair gives the stronger a(2rS_i+a)=0 and b(2r(rS_i+a)+b)=0. If a b≠0 then S_i=−a/(2r) and b=−ra. Therefore full zero-carry matches lie in the roots of a b(ra+b), numbering O(h). Each factor is a nonzero rational function, since ra+b is the 2h-row sum with distinct poles. This conclusion applies also to d,e merely zero modulo p.

A separate rounded prediction uses an integer triple, for example floor S. Whenever its carry residues equal (d,e), its eliminated scalar equals F *regardless* of its entering seed. Actual equality of floors yields both full increments automatically. Such comparisons have already encoded the ordinary floor up to boundary corrections. Real closeness alone does not give a mod-p equality for the raw rational heads. For the fixed initialized T, replacing y by any other triple in both sides of a gap difference of type (T−y²)−(T'−y²) cancels the common square identically.

### Sparse matches of any low-degree rational target

Let J be a consecutive physical interval as above and let R in F_p(t) have numerator and denominator degrees ≤D, with 2D+4<p (p sufficiently large). Let m count indices in J where R is regular and S_i mod p equals R(i). Then, uniformly in R and J,

    m = O(p^(2/3) + sqrt(p D)).                                (2)

We use the *existing* project's rational conjugacy and pole count in docs/m4-transform-phases.md, section “Finite-field conjugacy and the split-prime constant.” It gives the unique rational solution to V(t+1)−16V(t)=A(t) and its denominator degree (5p+O(1))/8 for every residue class of p>5. Translating t by one gives the same count for A(t+1); adding a constant to the forcing changes the solution by a constant, preserving the poles. The previously reviewed consecutive interpolation bound in the same owner is not new here. For clarity its local argument gives N−1≤2D+4 for a rational target on N consecutive matching starts when the alternative global pole count exceeds D, and hence D≥(N−5)/2 in this range.

For 1≤l<p let a_l(t)=sum_(j=1)^l 16^(l−j) A(t+j). The rational lag defect

    J_l(t)=R(t+l)−16^lR(t)−a_l(t)

cannot vanish identically. Indeed with sigma(t) the translation acting on functions by (sigma g)(t)=g(t+1), put B=(sigma−16)R−A(t+1). The telescoping identity (sigma−16)a_l=(sigma^l−16^l)A(t+1) and commutation show that an identically zero J_l would imply B(t+l)=16^l B(t). B has numerator and denominator degrees ≤2D+4<p. Any finite pole in the algebraic closure would generate p distinct poles under translation by l. Therefore B is a polynomial of degree <p. Comparison of leading coefficients gives B=0 if 16^l≠1. Otherwise B is constant, since the first difference of a nonconstant polynomial of degree k<p has leading coefficient k l times its leading coefficient. Then R solves the one-step equation with forcing A(t+1)+constant, which has more than D finite poles in its solution. This contradiction also covers resonant l with 16^l=1. It rules out a rational-function identity, without assuming that equality on F_p automatically implies one.

At every pair of matches distance l, J_l(i)=0 because S_(i+l)=16^l S_i+a_l(i), and the intervening denominators are units. The cleared numerator has degree ≤2D+4l, hence at most that many distinct starts. Split J into at most K=ceil(p/L) consecutive blocks of length ≤L. If their match counts are n_j, there are at least (m²/K−m)/2 unordered within-block pairs by Cauchy. Each has positive lag <L, so there are at most sum_(1≤l<L)(2D+4l)=O(LD+L²). Solving the quadratic inequality gives m=O(p/L+sqrt(pD)+sqrt(pL)) for 1≤L≤p. Choose L comparable to p^(1/3). This proves (2) for arbitrary sparse subsets, with no distribution or complete-period visitation assumption.

### Critical carry length and absent lower

With D=16h for h=O(log p), (1) and (2) bound the scalar matches on a fixed (d,e)≠(0,0) by O(p^(2/3)) including exceptional roots. The same upper holds for the full pair. Use the separate O(h) bound on the zero fibre for the full pair only.

Fix an ordinary word W of length k≥1. Suppose it never occurs past some initial index in the radix-16 expansion of π. Put s=log(16^k−1)/(k log 16)<1. The two successive length-h digit blocks of the P-triple form a length-2h word avoiding W, with at most O_W(r^(2s)) possibilities by partition into disjoint k-blocks and a shorter remainder. For the actual Z-triple, the three ε corrections allow at most eight images of each carry pair. For all sufficiently large p every tested digit lies past the threshold. At h=floor((log_16 p)/6), the number of starts with the *full raw pair* matching satisfies

    O_W(p^((2+s)/3)).                                           (3)

Restoring the single endpoint with undefined raw linear reduction would change a count by at most one only if some other convention defined it. Our match count simply omits it. At h=floor(θ log_16 p), 0<θ<1/6, even *arbitrary* integer triples with |d|,|e|≤Cr yield O_C(p^(2/3+2θ)+h)=o(p) full matches over starts when one may choose a triple at each start (equivalently, bound the union of starts for which any such triple matches). This unconditional upper uses O_C(r²) residue carry choices; there is no assumption on their entering seeds. At θ=1/2 the word-dependent carry cost is O_W(p^s), too high for a saving via (2) for long W.

The first unsupported implication is that the exact initialized S and Z produce sufficiently many nonautomatic **full raw matches** on the *critical* physical windows. For example counts p^(1−o(1)) along unbounded primes would contradict (3) under each fixed omitted word and imply arbitrarily late occurrences. No such supply follows from the recurrence or real sandwich. The estimate at θ<1/6 even rules out a positive-proportion supply there. The all-zero scalar and coincident rounded-carry scalars cannot supply a usable lower. If all words occur arbitrarily late one may select a closed target cylinder strictly inside each (a,b), keep the positive margin and use tail decay for bbpRecurrence(n+1) at a sufficiently late orbit index n. There is no unconditional visit or V theorem here.

### A finite compatible countertest preserving the literal quadratic roots

Fix any finite family of sufficiently large p with their physical windows, keep every T, Z, actual carry and tested word fixed. For S'_j=S_j+16^j η all short row increments a,b stay fixed. At a given p and i with a≠0 mod p, the first full edge equality Q_0=H'_0 determines one possible η mod p because the coefficient of η is −2r a 16^i, a unit. If a=0 and b≠0, the second equality does likewise using −2r b 16^(i+h). Thus excluding at most one residue per start suppresses all these full matches. The number of physical starts is <p, so at least one residue survives. Remaining possible matches have a=b=0 and number O(h) irrespective of the true carry labels.

Choose one surviving residue per p, use CRT on their product M, select a positive integer numerator u in the prescribed class, and let η=u/(1+M K) with arbitrarily large positive K. This realizes the selection simultaneously and keeps η as small as desired. On this finite set of endpoints and intervening indices one can preserve all floor S_j by choosing 16^jη smaller than the strictly positive distance to the next integer, including when S_j itself is integral. Taking also 16^jη<t_j preserves S'_j<16^jπ and every upper half of the sandwich at sufficiently large j. Any prescribed positive finite approximation tolerance can be retained. The signed perturbed lower-tail error lies between zero and the original O(j^-2) bound there. The quadratic data never changed.

This perturbed model has S'_0=A(0)+η, unlike the source. It retains the short forcing identity globally, whereas its tail approximation is only a finite-window property. It does not settle the case η=0 or disprove an exceptional match law for that seed. It isolates exact initialization or an equivalent global constraint that such a law would have to exploit, even with accurate simultaneous real enclosures and all true words fixed. For nonzero η the limiting normalized period is π+η, so the perturbed head cannot keep the global decaying tail for the same π.

### Different experiment

A direct signed observable uses fixed B=16^k and terminal residue b. Sum W((T_i−z²)/(2z)) over positive z≡b mod B with a nonnegative smooth W compactly supported inside (ε,1−ε). At large i any nonzero term has z=floor sqrt(T_i) and its positive margin also gives z=P_i, since sqrt(T_i)−16^iπ tends to zero. It is important to keep the individual signed gap. Comparing two heads at the same z by subtracting the two gaps removes that information. A finite next test is to derive the Fourier cost of this congruence-restricted annulus *before* replacing T_i by (16^i π)², and check whether a genuine source-dependent quadratic cancellation survives on the physical intervals. The control is quantitative: write x=sqrt(T_i), δ=x−z. The exact argument equals δ+δ²/(2z). If either this kernel or W(δ) is nonzero, support forces 0<δ<1 and the only possible integer is z=floor(x). Their sums differ uniformly by O_W(1/x)=O_W(16^(−i)) by Lipschitz continuity. The periodized root test is globally Lipschitz even across integer crossings because W vanishes near its endpoints. Replacing x by16^iπ therefore adds only O_W(16^(−i)i^(−2)); both errors have exponentially small sums on the physical windows. Thus the annulus is the same word observable up to these errors, not a numerical gain. An exact representation would still need an independently justified estimate that survives its coefficient or completion cost. Positivity and this control supply no lower count. The experiment should be abandoned if the exact kernel only reproduces that old obstruction. No new source theorem is assumed.


### Evidence and limits

Frozen author `/tmp/pi-moving-linear.NIyp5Xpq/`: report SHA-256
25ef702d1cf1edac491d20c27abb1727b7f495fd0929f904673e05dbea8134c7;
checkere5c03536ecf897991290e03e57e1c66a6156813fc9bea6a47087f51db6b418c9;
receiptd43eab3d4bd6f9644f88e5f28cc2178dbe573d9fb5c859cae7834ace8f3ad890.
Parent full report/checker read, independent reconstruction of moving scalar,
lag nonidentity and sparse-pair estimate, unchanged replay exit0/empty stderr/
identical receipt. Saved at `/tmp/pi-m4-moving-linear-parent-replay.txt` and
`/tmp/pi-m4-moving-linear-parent-stderr.txt`. Counts:13724 initialized edge
pairs,54743 nondegenerate rational predictions,82344 same-carry seed tests,
13780 zero-carry scalar/pair tests including repeats,48 sparse lag checks
including3 resonant,79 simultaneous CRT suppression tests. Exact finite
identities/obstructions only, not an asymptotic verification or pi-word census.
The existing finite-field pole classification is reused rather than claimed
new. Its source is the linked transform owner. No new Lean export, audit,
dependency, pin or external source theorem.


## Exact signed annulus, completion cost, and primitive shadows

Paper investigation at baselinea907bf8f5b626902f42040d47fcde643e5d4851e.
Independent review and focused rechecks complete. No Lean change or new outside source estimate.
All universal asymptotics below are paper arguments, with no V/M4 acceptance.

Take A=16^i, T=T_i=u_i/Q_i in lowest terms, X=√T, x=Aπ, and e(v)=exp(2πiv). The supplied actual-head results give T=x²+f_i with f_i positive eventually and O(i^-2), Q_i odd, log Q_i=32i+o(i). Fix k≥1, B=16^k and terminal residue b. Take W smooth, nonnegative, nonzero, compactly supported in (ε,1−ε), with ε>0. All large-index constants may depend on W and B. The detector is D_i(b)=Σ_{z>0, z=b (B)} W((T−z²)/(2z)).

**The low-frequency control.** Positive kernel values imply z<X, and u=(T−z²)/(2z)=δ+δ²/(2z), δ=X−z. Thus 0<δ<1 and z=floor X. For large i, δ is bounded away from 0 and 1 whenever W(u)>0, and X−x=O(1/(Ai²)) then gives z=floor x as well. The smooth periodized W(X−z) test differs from D_i by O_W(1/A), since only this integer can contribute to either test (ignore bounded small indices). The change X→x costs O_W(1/(Ai²)), including at crossings.

For F_T(z)=W((T−z²)/(2z)) on positive reals extended by zero, Fourier transform with negative sign and Poisson give the exact formula
    D_i=(1/B)Σ_m e(mb/B) ∫ W(u)e(−(m/B)(√(T+u²)−u))(1−u/√(T+u²))du.
Here z(u)=√(T+u²)−u is decreasing. The absolute Jacobian is the displayed positive factor. The integral differs from e(−mX/B)hatW(−m/B) by O_W((1+|m|/B)/A). All F_T are supported within a bounded distance of X and have uniformly bounded L1 derivatives of every fixed order (z≍A, derivatives of the argument are bounded there). Hence the omitted tail after |m|≤H is O_{B,W,K}((1+H)^(1−K)) for K>1. For a fixed positive margin one can take fixed H and then large i. Summing the physical-space O(1/A) errors over i≥i0 costs O(16^(−i0)). The quantitative approximation and finite-frequency visitation consumer are already in the project.

**Small and alias-free quadratic periods.** Simply replacing the physical gap by its residue mod 8A loses the signed quotient. For A=16^n, n≥1, T=16A²+3A has floor root 4A. At z=4A+1, (T−z²)/(8A)=−5/8−1/(8A), but the normalized residue is 3/8−1/(8A) inside (0.30,0.45). Both z and 8A−z are inside (3A,5A), have equal squared residue, and can have different terminal words. This is a fixed-scale synthetic test, independent of π. It disproves the indicated free shell projection, not every short-modulus method with a further branch selector.

There is also an *exact* alias-free completion for the original denominator 2z. Choose a real smooth cutoff χ supported in (3,13/4), equal to one on [25/8,19/6] (π is interior). It can be taken nonnegative. Multiplying the original detector by χ(z/A) preserves it eventually. Let M=16A². For large i and every point of the cutoff, |T−z²|<M−2z (e.g. T/A² in (9,11), z/A in (3,13/4)). No nonzero translate by M can enter the support of W((T−z²−ℓM)/(2z)). Periodization *as a function of the real gap*, not reduction of T modulo M as a rational residue, gives
    D_i=Σ_{h∈Z} e(hT/M) C_h,
    C_h=Σ_{z=b (B)} χ(z/A)(2z/M)hatW(2zh/M)e(−h z²/M).
This holds also for nonintegral T. For each z the smooth periodic Fourier series converges absolutely. Uniformly |C_h|≤C_K(1+|h|/A)^(−K) by trivial summation over O(A) cutoff points; constants may depend on B. For any fixed σ>0 truncation at A^(1+σ) has tail O_K(A^(1+σ(1−K))). Frequencies large enough to see f_i with order-one phase (|h| comparable to M/f_i) are deep in the rapidly decreasing tail. Even retaining every h one has Σ_h |C_h| |e(hf_i/M)−1|=O(f_i), since Σ |h|(1+|h|/A)^(−K)=O(A²) for K>2. On physical intervals i≍p of O(p) indices the aggregate absolute replacement cost is O(1/p). This compares the two phases; it does not rule out using an arithmetic property of the exact rational to estimate their common observable.

**An unavoidable absolute cost in this expansion.** Set t=h/A in the positive closed interval given by y*=8/(Bt)∈[25/8,19/6]. Its length is positive for each fixed B. Poisson in z on its residue class and rescaling z=Ay give
    C_h=(1/(8B)) Σ_j e(jb/B) ∫ a_t(y)e(Aφ_j(y))dy,
    a_t(y)=χ(y)y hatW(ty/8),    φ_j(y)=−t y²/16−j y/B.
The derivatives of a_t are uniformly bounded to every fixed order. There is exactly one stationary dual index, j=−1. Indeed ty/8=(1/B)(y/y*) and y/y* lies between 1/2 and 3/2 throughout the cutoff. For all other j the derivative has size ≥c_B(1+|j|); integration by parts twice or more bounds their sum by O_{B,W}(A^(−2)). The stationary point y* lies where χ=1; 2z h/M=1/B there. In particular
    |hatW(1/B)|≥cos(π/B)∫ W>0
by rotating the phase arc for u∈(0,1) about its midpoint.

The exact quadratic phase gives the single stationary integral
    e(Aφ_{−1}(y*)−1/8) (8/(At))^(1/2) a_t(y*) + O_{B,W}(A^(−3/2)).
For instance translate y−y*, Fourier invert the translated smooth amplitude and integrate the quadratic using a Gaussian convergence factor. The correction multiplier is e(4ξ²/(At)), differing from 1 by O(ξ²/(At)). The weighted L1 norm of the transformed amplitude is uniformly bounded, and the unmodulated Fresnel integral has the displayed constant. This proves the uniform error on the closed t-band. Thus |C_h|≍_{B,W}A^(−1/2) for every lattice h in this band for large i. There are Θ_B(A) such h. Even after cancellation inside each h, the termwise absolute sum of these h terms alone is Ω_{B,W}(√A) at the *actual* rational T. D_i itself is O_W(1). This is a lower bound on the triangle-inequality cost in this chosen alias-free completion, not a lower bound on the signed h-sum and not an impossibility theorem for other representations.

The combined stationary phase including the source is hT/M+M/(4hB²), in addition to the fixed residue/Fresnel phases. Its derivative in real h vanishes at h_0=M/(2BX), inside the band eventually; the critical value is X/B. Curvature there has order 1/A. Accordingly this step also displays where the original root phase reenters. No second stationary-phase evaluation or new cancellation premise is needed to prove the absolute-cost lower bound. The conjugate sign in the low-frequency root formula depends on the harmonic selected; here j=−1 contributes e(−b/B) and the phase critical value has the matching positive sign.

**Odd completion and first unsupported estimate.** Let R=(u_i Q_i^{-1} mod M) be an integer and s=(u_i−Q_iR)/M. Exactly e(hT/M)=e(hR/M)e(hs/Q_i). The second character has full period Q_i since Ms≡u_i mod Q_i. Its frequency is fixed jointly with R by the same numerator. Dropping this factor changes the problem. Even the square-root scale √Q_i=exp(16i+o(i)) exceeds the entire h-band length Θ_B(A)=exp(i log16+O_B(1)); there is no free complete-period estimate. CRT factorization retains the complementary character when only some primes are used. Primitivity, source-only complete averages over finite fields, and the size of a denominator do not estimate a signed sum with C_h, the dyadic phase and the physical index all fixed. The coefficients have exponentially large absolute cost compared with length O(p) of a window i≍p, and multiplying the displayed triangle bound by any fixed inverse polynomial in p cannot restore a bounded per-index estimate. This observation concerns the specific triangle strategy.

A separating control reuses the earlier denominator-preserving lattice: choose an irrational α with integer part3, first fractional digit2 and all later hexadecimal digits2 or3. It lies inside the cutoff plateau, all its tails stay away from0 and1, and it omits1. Round (16^iα)²+f_i on the lattice T'_i=(u_i+M_0 rad(Q_i)j)/Q_i with M_0=256A². The step has logarithm(2log16−16)i+o(i)<0. The unchanged numerator class at each odd prime preserves exact Q_i and all leading pole digits; it also preserves the dyadic residue moduloM_0, hence moduloM. The rounded root floors equal floor(16^iα) eventually, so the B=16,b=1 detector vanishes. The complementary odd character still has full periodQ_i by primitivity. This retains neither the exact initialized forcing, its higher pole digits, nor the actual periodπ. It is a paper control against an inference from those marginal data, not a countermodel to the actual recurrence. A reopened Fourier route must use a lost exact source relation in a signed estimate at the required margin.

For a precise sufficient estimate fix the positive mean c=hatW(0)/B and truncate the low-frequency sum at a fixed H with uniform omitted tail <c/8. On arbitrarily late allowed windows J, a real part of the normalized signed nonzero terms larger than −c/2, using e(−mX_i/B)hatW(−m/B)e(mb/B)/B, is enough. The aggregate approximation errors are <c/8 per start eventually. Equivalently one could seek a positive averaged lower directly in the complete joint (i,h)-sum; neither the actual initialization nor the above arithmetic controls provide such a lower here. Under complete omission of the interior word its detector vanishes, so genuine joint cancellation/placement is essential. Fixed-H and the sufficient positive constant are choices for this consumer; V does not demand positive density. Suspend bare Poisson and termwise completion. No finite sampling, complete period or asymptotic marginal supplied an unconditional word.

**A different exact arithmetic question.** As a test of joint preperiod placement, choose q=3^r→∞, L=q/3. At a physical anchor i≥q with all shifts j=0,…,L−1 permitted, take the true linear BBP head S_{i+L}=N/D reduced with D>0 and positive tail t_n=16^nπ−S_n=O(n^(−2)). Ask whether cofinal such pairs have
    qN mod (3·16^L D) within strict distance D/4 of 16^L D or 2·16^L D.
This is an exact numerator-in-short-interval question modulo a *moving full denominator*, not a statement about a complete cycle at arbitrary seeds. It says |qS_{i+L}−16^L a|<1/4 for an integer a with 3∤a. Since q t_{i+L}=O(1/q), it would give |q16^iπ−a|<(1/2)16^(−L) for large q. The admissible shifts shadow 16^j a/q within 1/q. By the binomial formula v_3(16^(3^s)−1)=s+1 (induct by cubing a 1 mod 3 unit); 16 has order q/3 and these residues range through the whole coset a mod 3 modulo q. Its circle mesh is 3/q. For each desired interior target, a point in this mesh eventually has positive uniform room to both endpoints. Its allowed shift gives the ordinary orbit at n=i+j, and the decaying BBP error places bbpRecurrence(n+1) in the target for arbitrarily large anchors. If using physical prime windows, their permitted shifts must also include the full L positions, e.g. use p much larger than L with starts and endpoints in its physical interval. This criterion does not assume the natural BBP denominator is q. At the same scale, a successful primitive approximation directly at X_i would require shadowing precision O(16^(−L)/q) and root error amplified by 16^L; at i≥q that error is negligible. This big-O scale does not by itself give the strict D/4 predicate at the same anchor. Merely completing a q-cycle supplies none of the placement.

For the unrestricted converse, fix q and use arbitrarily late ordinary-orbit visits to the interval about1/q of radius16^(−L)/(8q). Choose i≥q sufficiently late that q t_(i+L)<1/8. Lifting by the integer part gives a primitive a with |q16^iπ−a|<16^(−L)/8, hence |qS_(i+L)−16^L a|<1/4 strictly. This does not supply prime-window-restricted anchors. Thus without a physical restriction beyond cofinal unrestricted anchors the criterion is another sufficient-and-necessary test for visitation. No mixed-radix invariant closure or density theorem is invoked. The genuinely new question to screen is the signed rational numerator predicate above for this exact source. Reduction modulo just 3 or 16^L forgets D, the real quotient, or both. Even if a large gcd allows cancellation in this one modulus, its remaining odd cofactor must be charged. The old denominator lower bound for the corresponding quadratic residual |q²u_i−a²Q_i|≥1 at nonzero values is too small: the permitted upper is O(q A Q_i 16^(−L)), usually enormous at i≥q. No mechanism for the actual primitive approximation is offered. The positive criterion is a change of research question, not a successful source estimate.


### Evidence and limits

Frozen author `/tmp/pi-exact-annulus-source.5fYNpeOq/`: report SHA-256
dd11e9e2018d18415a84dc7e0d26f00f5f583cd2a52f57df385a17cad4904b1f;
checker04dca0a9cbc877c0c62fddc7a4d4b8319810aa1b3aa8a5b5d5686d6d4af4a081;
receiptc53b50d0d5d73bde13a1283783f277f9e68ce80c85abf77db259e7e156d5f71e;
SHA256SUMSaabbe806a57e5280722bb6e0c1a0c3bdd52ace4669e873fc7ee9af6e38ab8ad2.
Parent read the complete packet and reconstructed the alias-free expansion,
stationary constants/cost, all-frequency error, complementary character and
primitive-shadow transfer. Unchanged replay exit0, empty stderr, identical
receipt, saved `/tmp/pi-m4-exact-annulus-parent-replay.txt` and
`/tmp/pi-m4-exact-annulus-parent-stderr.txt`. Exact fixtures:8712 shell
exclusions,3 small-modulus aliases,8733 reflected shells,156 stationary
geometry checks,2130 CRT splittings with1818 nontrivial odd factors,728
primitive cycles,132860 permitted shifts,180 rational endpoint predicates.
These check finite identities/inequalities, not stationary-phase asymptotics
or actual π-word frequencies. No numeric extrapolation, new Lean export,
source estimate, dependency/pin change or proof certification.

Strict-boundary fixture extension after review, preserving the frozen author
checker: `/tmp/pi-m4-annulus-strict-boundary-1x5gyaee/check.py`,
SHAad6a58e84d7393b41453e54792e8c960e59a9c9ab478bce791db6e45be243722;
receipt0d994f7b17acb454f8c0aaa687cdd34b1c3c8f8845a533398885539c82964d94.
Added d=±1/4 to the exact rational predicate fixtures, with equality rejected
for primitive a. Caller exit0, empty stderr;252 predicate fixtures instead
of180, every other count unchanged. No asymptotic or π-word claim.


## Primitive BBP towers, signed reservoirs, and predecessor complexity

Paper investigation at baseline1f6e85e90053ffe897a8bddc90bef114a9c4b35c.
Independent review and focused rechecks complete. All actual source identities below retain the
initialized linear head. Recoded/normal controls identify their changes. No
new Lean assertion, primitive hit, ordinary word count or V/M4 acceptance.

### Exact tower and dilation

Write S_n=Σ_{k=0}^n16^(n−k)A(k)=16^nπ−t_n=N/D in lowest terms, with t_n>0 and O(n^-2). The four odd-denominator row triples (a,b,c) contributing c/(ak+b) are (8,1,4), (2,1,−1/2), (8,5,−1), (4,3,−1/2). The two half coefficients combine to −(3k+2)/((2k+1)(4k+3)). D is odd. The assessed ordinary forward head has log D=6n+o(n), and D divides the odd part of lcm(1,…,8n+6). See docs/m4-prime-compression.md, “The evaluated denominator exponent”.

Set P=3^s, n=P−1, s≥1. The only odd multiple of 3P among these row denominators below 8P is 3P itself. It occurs exactly once, at 8k+1=3P when s is odd and at 4k+3=3P when s is even. The mod-8 classes and the bounds 2k+1<2P, 4k+3<4P give the assertion. Thus K_s=3P S_n is a 3-adic unit and K_s=1 mod3. For q=3^r,L=q/3 and i=n−L≥q, necessarily r≤s−1, leaving at least 9 in the reduced denominator of q S_n. The remaining prime-to-3 odd factor E=D/(3P) still has log E=6n+o(n). The experimental matched family below sets r=s−1, so n=9L−1, i=8L−1 and q=3L. No such localization follows from V.

The unit genuinely varies at the next digit. To get K_s mod9, only d=ak+b with P|d contribute. In the above row order the four values d/P are (1,1,5,3) for even s and (3,1,7,1) for odd s. The respective contributions mod9 are (3,3,3,7) and (1,3,6,3), by reducing (3P)c16^(P−1−k)/d. Thus K_s is 7 or 4 mod9 respectively.

For F_n=16^(-n)S_n there is an exact cancellation at every n≥0,

    9 F_(9n+8)−F_n ∈ 3 Z_(3).

Indeed denominator multiples of 9 in each enlarged row match d↦9d and k↦9k+8b/a bijectively. The offset 8b/a is 1,4,5,6 respectively. Nonmultiples have valuation at most 1 before division. The matched difference is c16^(-k)(16^(-(8/a)d)−1)/d and has valuation ≥1, since v3(16^m−1)=1+v3(m) for nonzero integral m, by cubing and removing a unit exponent. The same matching on K_(s+2)−K_s has exponent difference 8P−(8/a)d at corresponding terms. For e=v3(d)≤s, the matching difference has valuation ≥s+2 (also if the difference vanishes). At the unique d=3P, the exponent difference has valuation exactly s, giving valuation s+1 in that summand. New unmatched terms have valuation ≥s+2. Consequently v3(K_(s+2)−K_s)=s+1 exactly.

Define B_n=(9·16^(−8n−8) S_(9n+8)−S_n)/8. Then B_n∈3 Z_(3) and B_n=16^nπ+t_n/8−(9/8)16^(−8n−8)t_(9n+8). This retains the original period and is an upper approximant eventually since t_n≥A(n+1)/16 and A(k)~15/(64k²). The odd denominator of B_n has log between 48n+o(n) and 60n+o(n). For the lower bound express the enlarged head term as 8B_n+S_n and use submultiplicativity of odd denominators, charging at most the factor 9. The product bound in the other direction gives the upper. S_n mod2=1+n mod2, from the combined odd rows; for even n, v2(B_n)=−32n−35. These costs describe this specific formula. B_n has its own possibly even denominator, and its primitive test differs from that at S_n by O(q/n²) in the unnormalized real comparison.

### Cheap local recoding and its price if the dyadic class is retained

For any n put H=3^v3(D), E=D/H, K=H S_n. Take a power of two b between (n+1)^4 and 2(n+1)^4 and choose the unique integer −3H<c≤0 with c≡−bK mod3H in the 3-local integers. Y_n=S_n+c/(bH) is in 3 Z_(3), differs from S_n by less than 3/b, and has exactly E as odd denominator. Its correction is p-integral at every odd p≠3, preserving the full polar class in Q/Z_(p). Its dyadic denominator divides b. Its kick differs from A(n) by the explicitly known correction at n minus 16 times the preceding correction, of order O(n^-4). It has the same actual limiting period. The original recurrence is recoverable by undoing the correction. Its exact kicks and dyadic class need not be those of S_n. The threshold of a strict test can shift by q·3/b. This construction does not require the enlarged head used by the dilation.

Let M=16^L and require instead that Δ preserve the original dyadic class, v2(Δ)≥4L. Suppose it erases the 3-pole, retains all other odd polar classes except at a specified product R of whole prime powers of E, and introduces no denominator exponent above the corresponding original one. Then Δ∈(M/(H R))ℤ. At the matched tower H=9q, erasure makes Δ nonzero, so |Δ|<1/(8q) requires R>(8/9)M. Conversely set Δ=M j/(H R) with j≡−K R/M mod3H, which gives S_n+Δ∈3 Z_(3). The progression of allowed corrections has step 3M/R. To approximate the correction zero to <1/(8q), R>12qM suffices. To approximate a different real center, the same mesh applies about that center. This does not allow steering an arbitrary phase while simultaneously keeping the correction tiny. Denominators at released primes may drop. Each available prime power is ≤8n+6, and E has ample mass on this matched family. Thus taking whole prime powers up to this threshold costs log R=L log16+O(log n), matching the necessary leading weight for this specific recoding. In particular R=1 cannot do this. No necessity for an arbitrary visitation proof follows.

### The signed contribution of a conductor of this size

Take primes p=8k+1 or 8k+5 with i<k≤n at this matched tower. Each exceeds 4n+6 for large s, and occurs as a unique pole, with coefficient c_p=4 or −1. Any nonempty subset with product R has a first selected row k0. Put j0=k0−i. Its literal share of the normalized q S_n/16^L is

    V_R=q Σ_{p|R} c_p 16^(i−k)/p.

The first selected raw row has magnitude ≥1/(8k0+5), including when both primes occur. Every later raw selection has magnitude ≤4/(8k+1), and the relative geometric weight of all later rows is ≤1/15. Thus its sign is the first row's sign, and

    (11/15) q 16^(−j0)/(8k0+5) ≤ |V_R| ≤ (64/15) q 16^(−j0)/(8k0+1).

The established fixed-modulus PNT at modulus 4 suffices. These primes are exactly the 1 mod4 primes in the corresponding range up to bounded endpoint adjustments. The logarithmic mass in rows j,…,L is 4(L−j)+o(L) uniformly in j, by subtracting the two θ(x;4,1)=x/2+o(x) values at arguments comparable to n~9L. One whole boundary row costs O(log n). Taking descending primes until R exceeds 12qM gives j0=(1−(log16)/4+o(1))L. This explicit size of conductor can therefore be paid by late actual primes; their literal contribution is Θ(16^(-j0)), exponentially small on the circle yet exponentially larger than the shadow tolerance 16^(-L)/4. This leading exponent is also the latest possible first row for any selected product of at least this mass. Interpreting the individual terms modulo 1 without keeping the requisite rational lift can change the identified subset's polar character because of the normalization by 16^L. V_R here is specifically the original signed rational row sum.

Moreover the total normalized suffix k0,…,n has absolute size O(q16^(-j0)/n²), by A(k)=O(k^-2). Hence the actual remaining terms in those same rows sum to −V_R+O(|V_R|/n). They cancel the reservoir to relative order 1/n. This is a signed estimate for genuine complementary source terms. It gives no estimate for the older head. Neither freely varying the selected polar coordinates nor deleting this actual term at the required precision is justified.

### An actual suffix with dense values and a rational-approximation obstruction

Let a=s−2, L=3^a, J=floor(log_16 L), h=J+3, m=i−h−1. Write the full number as W_s+U_s, with

    W_s=q16^(h+1) S_m,
    U_s=q Σ_{j=−L}^h 16^j A(i−j).

For j<0 the total is O(1/L). For 0≤j≤h write the original four summands as c_b/(64L−d_b), with b=1,4,5,6, coefficients c_b=4,−2,−1,−1 and d_b=8(j+1)−b. The identities Σc_b=0 and Σc_b d_b=15 and expansion of 1/(64L−d_b) through its linear term give uniformly

    q16^j A(i−j)=(45/4096)16^j/L+O(16^j(j+1)²/L²).

Summing yields U_s=(3/256)16^h/L+O((log L)²/L)=V_s+O(s²/L), with V_s=48·16^J/L. Its expression 48·16^{−{a log_16 3}} has full accumulation interval [3,48], by irrationality of log_16 3 and density of the irrational rotation. Thus the actual suffix reaches every fixed open arc modulo 3 cofinally with an interior margin. This asserts neither density of the full sum nor shrinking-target visits.

For this scale question only, use Yann Bugeaud, *B′*, arXiv:2209.00275v1, Theorems 1.1 (1.2) and 1.2, printed pp.2–3, https://arxiv.org/pdf/2209.00275v1 . The supplied renders show the read theorem statements. No external proof audit or Lean theorem is claimed. We use the real logarithms of positive rationals. For fixed positive rational t, put

    Λ=J log16−a log3+log(48/t).

For Λ≠0, Theorem 1.1 (1.2) with degree one, three fixed positive rational arguments and integer coefficients bounded by max(3,J,a) gives |Λ|≥c_t s^(−C_t). All heights are fixed in this assertion. If 48/t=1 one can also omit its zero logarithm. Equality Λ=0 means t=V_s whose reduced denominator is L/3 for a≥1, which is eventually impossible at fixed t. Near equality |V_s−t| is comparable to |Λ|; away from equality a fixed lower suffices. The error O(s²3^(-a)) is smaller than this power bound. Hence the same type of lower bound holds for |U_s−t| at all sufficiently large s. This includes a fixed rational target modulo 3, by taking its finitely many relevant positive lifts near [3,48].

There is a uniform necessary condition on the old summand in any successful matched tower. Suppose the strict full primitive predicate holds, so |W_s+U_s−z|<16^(-L)/4 with 3∤z. Let x_s be W_s reduced in [0,3). If |x_s−u/v|≤C exp(−κs), for fixed κ>0,C>0 and positive integer v, then v≥exp(c_κ s) eventually, with the threshold also allowed to depend on C. Indeed after subtracting the same multiple of 3 from z, define t=z'−u/v; here z' is bounded because U_s is near [3,48] and x_s∈[0,3). Then t∈[2,49] eventually and |V_s−t|=O(s²/L+exp(−κs)+16^(-L)). For nonzero Λ as above, take fixed η∈(0,min(κ,log3,1)/2). Since t and V_s are bounded above and away from zero, |Λ|<exp(−ηB) for large s, with B=max(3,J,a)=a. Theorem 1.2 has three logarithms, field degree one, final coefficient 1 and fixed first two arguments 16,3; its implication gives B bounded by a constant depending only on the fixed data and η times h*(48/t). Here h*=max(1,h_Weil). Since the reduced denominator of t divides v and t∈[2,49], h*(48/t)≤log v+O(1). This proves the claim. If Λ=0, the reduced denominator L/3 of V_s divides v directly. A circular approximation to x_s can use a translated u/v without changing its denominator. The conclusion applies in particular to purported small rational predictors on a successful tower. It does not apply a fixed-target constant to the varying, large-height true old head. This lower bound supplies no full hit.

### Short rows at the 3-adic place and a sparse-anchor control

For P=3^s, h0=s+1 and 0≤e≤h0, the actual K(e)=3P S_(P−1+e) satisfies K(e)≡16^e K_s mod3^t, t=s+1−floor(log_3(8h0+5)), for all large s. Each added row has odd denominators aP+u with 0<u≤8h0+5<P, so v3(aP+u)=v3(u). Suppose a rational function U(e)/V(e) over Q with no sampled poles matches K(e) to this precision throughout. Normalize V(0)=1; let c bound max(0,−v3(V(e))) over samples. Then deg U+deg V+1+c≥t. To see this, let T be forward shift, m=deg U+1, k=deg V+1, N=m+k−1. If N>h0 the claim follows already. Otherwise U(e)≡K_s16^eV(e) mod3^(t−c). Expand 15^N=((T−1)−(T−16))^N on U at 0. Each term contains either (T−1)^m which kills U, or (T−16)^k which kills the congruent geometric polynomial. Only the known samples up to N enter. U(0) is a unit, so v3(15^N U(0))=N≥t−c. This bound allows the function to depend on s. It obstructs low-degree, small-loss fits of a specific local quantity and alone gives no restriction on real words.

Ordinary disjunctivity, even normality, cannot select the exact tower endpoints. In any normal hexadecimal digit string overwrite the next s fractional digits after position 3^s−1 by zeros. There are O((log N)^2) edits up to position N, so every fixed block frequency is unchanged. At each tower endpoint q{16^nα}≤q16^(−s)=o(1) for every allowed q≤3^(s−1). This remains o(1) after subtracting q times any O(n^-2) tail. The nearest integer is then q floor(16^nα), divisible by 3, whereas 16^L z is prime to 3 for primitive z. This model changes the period and omits the initialized BBP forcing. It excludes a general inference to those anchors; it does not refute their availability for π.

### First unsupported step and next test

The measured suffix and the necessary predecessor denominator bound leave the actual residue of W_s at the permitted anchor unknown. A cofinal success at arbitrarily growing q with all the permitted shifts, interior room, and transfer at recurrence index n+1 remains necessary for the prior shadow-to-V route. The matched tower in this report is only a proposed sufficient subfamily. No new ordinary or prime-window visit follows.

A different, weaker test on these towers is to ask whether, for a fixed κ>0, the actual centered predecessor x_s is within L^(−κ) of rationals of denominator exp(o(s)) at every sufficiently large s, or whether a cofinal set escapes all such rational approximations. More precisely, test cofinal escape of the union of arcs |x−u/v|≤L^(-κ), 1≤v≤exp(sqrt(s)). Equivalently the direct baseline is ||vW_s||>vL_s^(−κ) for EVERY integer1≤v≤exp(sqrt(s)), with ||·|| distance to the nearest integer; reducing W_s modulo3 changes no such norm. Theorem1.2 makes this necessary for matched successes, not sufficient. A pairwise certificate must allow different failed denominators v_s,v_t. Their product ℓ=v_s v_t obeys ||ℓ(W_s−W_t)||≤ℓ(L_s^(−κ)+L_t^(−κ)). Ruling out this inequality for every integer1≤ℓ≤exp(sqrt(s)+sqrt(t)) certifies escape at at least one endpoint. Both indices of cofinal certifying pairs must tend to infinity. This is a sufficient pair certificate for the direct screen, not a word or full-sum bound. To screen it arithmetically use the old rows k≤i with p=8k+1 or 8k+5 prime, p>4n+6 and k≤m. The established split-prime law c_p16^(i−k)≡4·16^i mod p is already in the prime compression work. The true rational share of W_s from such selected primes is therefore 4q16^i Σ 1/p modulo3: each summand difference is q times an integer and3 divides q. Its entire rational complement is still present. Test actual near-rational returns by small multipliers v on old-head differences at distinct towers, retaining both their signed residues and the matching remaining factors; a pure-prime mean or another complete period is insufficient. Establishing escape would pass only this weaker test. If the remaining factors cannot be controlled, the test is inconclusive. No claims here use an unreviewed Catalan result.


### Evidence and source scope

Frozen author `/tmp/pi-bbp-primitive-reservoir.GdsqPOtJ/`: report SHA-256
adc039b0b823d56ac8656fd947e32aa84584c116f43da72094341f9afa5c43a8;
checkerec68ef9936ea7d2743260cc7470e98851d3cdb42870cb8279234b799ef7e6b9a;
receipt6e822c67c02d53743a4ebd9ebefa8ea3a3394dff78f7c4a41beace0c1aa6d6f0;
SHA256SUMS8155b351f5f453b9cbec1eed2c48dc03f38374b00e219f61cd75b3341e410643.
Parent read the full report/checker and reconstructed tower valuations, exact
dilation, recoding grid/cost, signed reservoir estimates, suffix expansion,
logarithm/height application, local annihilator and sparse-anchor control.
Unchanged replay exit0, empty stderr, identical JSON, saved
`/tmp/pi-m4-primitive-source-parent-replay.json` and
`/tmp/pi-m4-primitive-source-parent-stderr.txt`. Counts:740 row/odd-head tests,
81 each exact9filters and dyadic recodings,6 tower units,4 sharp differences,
21 short-row samples,96 annihilator identities,15 signed reservoirs,5 mass
crossings of16^L (not the sufficient12q16^L threshold),25 transition-row
bounds,5 suffixes. Finite identities only; no
PNT/logarithm/density/asymptotic proof or actual π-word search is supplied by
them. Original linear denominator rate6n is distinct from quadratic32i.

Parent fixture extension `/tmp/pi-m4-primitive-dyadic-boundary-1bl9b8nh/`:
checker22b6d675cfbf974909046a266145db7e7b43ccbd700af64c867277cea679e5f6;
receipt0b860ccce6329d7fe91234e9931ce70ac84d7ee28571a91f3c6df22dc049ac39.
It makes the reported(n+1)^4≤b<2(n+1)^4 choice literal and adds81 size
boundary checks; every original count is unchanged. Caller exit0/empty
stderr; frozen original is preserved. Its prior recodings used a comparable
max(1,n)^4 scale, sufficient for the algebraic checks but not this literal
size assertion. No source theorem was modified.

Bugeaud source PDF SHA65ed4118369064c8eb534dba8968d4b35c40f5f4c64bcb84106c1b03662da1db;
definitions-page.png SHA9f1613c39d9f2531badc846fec54b943470d445869507d8c0719dda66fecb2c4;
theorem-page.png SHA2eb4bdfd6c773d5511b602ae797b2790ea838a130921f1d49b26696dd8e9e01d.
Parent visually inspected printed pp.2–3 and checked the primary HTML theorem
statements. Degree1, positive real logarithms, nonzero form, fixed first two
arguments and last coefficient1 are retained; the exact-zero case is separate.
This is a source-contract/application audit, not a full proof audit or Lean
formalization of Baker's theory. No dependency or pin change.

After review, the second extension
`/tmp/pi-m4-primitive-sufficient-mass-0bis_sab/` retains the81 dyadic size
checks and adds5 literal crossings of the sufficient12q16^L threshold:
checker SHAad32275be1ff55d954bc5c031a9c9d59762cae7846d2f4aead562610333f660d;
receipt00c1338f8c1b402887dc24d84e76cab0cd80828f9cf89388884c8d9422cf743e.
Caller exit0, empty stderr, every earlier count unchanged. These finite
fixtures distinguish leading-mass and sufficient recoding thresholds; the
asymptotic argument remains paper mathematics. Both prior frozen versions
are preserved.


## Consecutive-anchor escape and the initialized terminal quotient

Paper result at public baseline 6d8f8968c5552f432ada794ef78b56f06d32b91d. Scope is the original linear BBP head and Step 5 V. No Lean change, external source estimate, actual digit census or M4 acceptance. The matched-anchor hypothesis and the predecessor necessity involving Bugeaud in the preceding owner report retain their original scopes.

### Broad predecessor escape for all seeds

Let s grow through integers, L=3^(s−2), q=3L, M=16^L, V=floor(exp(sqrt(s))), ε=L^(−κ) for a fixed κ>0. Take h=floor(log_16 L)+3, d=h+1. Allow integer anchors 4L≤i≤12L. Write S_(n+1)=16 S_n+A(n+1), initially for an arbitrary real S_0. The actual seed is 47/15. The source coefficient is

    A(x)=(120x²+151x+47)/[(2x+1)(4x+3)(8x+1)(8x+5)].

For any depth d with 1≤d≤i put W_i=q16^d S_(i−d), U_i=q Σ_(j=−L)^(d−1) 16^j A(i−j). The exact sum is F_i=W_i+U_i=q M^(−1) S_(i+L). The word precursor in question is escape of the closed arcs about ALL rationals of denominator at most V, equivalently ||v W_i||>v ε for every 1≤v≤V. All lifts by integers are allowed. Reducing modulo 3 leaves this test unchanged.

For the proposed elementary prime-edge test set k=i−d+1. Exactly K_i=W_(i+1)−16W_i=q16^d A(k), of denominator dividing (2k+1)(4k+3)(8k+1)(8k+5)≤C L^4. A prime p=8k+1 or 8k+5, for large L and these k, is a pole of valuation −1. In the actual four rows its coefficient is 4 or −1, the other large denominator differs by 4, and the smaller denominators are below p. Neither q nor 16 is divisible by p. If both endpoints have close rational lifts r,r' with denominators ≤V, then r'−16r−K_i is nonzero (p>V eventually) with denominator at most C L^4 V², but has absolute value ≤17ε. This is contradictory eventually when κ>4 since V²=L^o(1). The assessed fixed-modulus PNT gives order L/log L qualifying rows in the interval, counting at most two primes per row. This is a statement about edges in a growing interval, with no control of an exact isolated matched endpoint.

In fact every real seed has only O_κ(L/log L) nonescaping anchors, for EVERY fixed κ>0. This uniform estimate does not require primes. For a lag r≥1 define

    B_r(i)=W_(i+r)−16^r W_i=Σ_(z=0)^(r−1)16^(r−1−z)K_(i+z).

Direct rational expansion gives A(x)=15/(64x²)+O(x^-3) and A'(x)=−15/(32x³)+O(x^-4). Differentiation here is justified by the rational function's convergent Laurent expansion near infinity. Since q16^d is comparable to L², uniformly on the indicated indices enlarged by O(log L), B_r(i) is positive, bounded by C16^r, and B_r(i)−B_r(i+1) is between c16^r/L and C16^r/L. This uses one application of the mean value theorem to each kick and the geometric sum, with absolute constants valid for 1≤r≤C_0 log L.

Two bad endpoints at distance r imply |B_r(i)−w|≤(16^r+1)ε for a rational lift w of denominator ≤V². Its magnitude is O(16^r), so there are O(16^r V^4) possible w. Monotonicity and spacing bound the number of i for each w by O(1+Lε). Choose R=floor(c_κ log_16 L) with 0<c_κ<min(κ,1). The total number of near pairs of these lags is at most C16^R V^4(1+Lε)≤L^(c_κ+max(1−κ,0)+o(1)). Sort bad indices. Consecutive gaps larger than R number at most 8L/R. Every shorter gap appears in the near-pair count. Adding one proves the stated bound. This says nothing about the prescribed i=8L−1 across s.

### The joint arithmetic and the seed

At the same two endpoints exactly

    F_(i+1)−16 F_i=Kfull_i=q M^(−1) A(i+L+1),
    U_(i+1)−16 U_i=−K_i+Kfull_i.

On the linear window Kfull_i is positive, O(1/(M L)). At even i the terminal row index i+L+1 is even, making the reduced row numerator and denominator odd and the exact 2-adic valuation of Kfull_i equal to −4L. In general its denominator divides M times the odd row product. A retained large terminal prime and two proxy denominators ≤V therefore give only the elementary guaranteed lower 1/(C M L^4 V²), below the O(1/M) tolerance. Indeed choose an altered rational initial shift δ=(a−F_i)/(q16^i) for any fixed primitive integer a, starting from the true rational head. Then the two full values are a and 16a+Kfull_i. Both satisfy the strict primitive 1/(4M) inequality eventually, at that chosen edge. This finite fit can depend on the edge. Subtracting the observed suffix cancels the entire large local forcing used in the predecessor proof.

For an actual-kicks, changed-seed separation choose α from the uncountable set with integer part 3, first hex digit 2, remaining digits 2 or 3, outside ℚ and π+ℚ. Set S'_0=47/15+α−π. Then S'_n=16^nα−t_n with exactly the same t_n=16^nπ−S_n>0, O(n^-2), and the same increments for n≥1. This loses the rational initialized head and period π. Every fractional orbit point of α is between 2/15 and 1/5. Its changed recurrence eventually avoids (1/16,1/8), while the universal broad escape estimate holds for it. There is no counterexample to V here.

There is also a precise rational-seed distinction. For j=0,2,3,4 the seeds 47/15+j/5 all have reduced denominator 15. Their heads differ from the true head by j16^n/5, with unchanged positive tails relative to π+j/5. At odd p≠5 the entire polar class of that difference vanishes in ℚ/ℤ_(p). At 2 it vanishes modulo 16^n. At n=P−1, P=3^s, the normalized 3P S_n changes by a multiple of 3^(s+1) in ℤ_(3). Their four F_i differ by j q16^i/5 modulo 1, mutually separated by at least 1/5. At most one can hit at the SAME anchor. This does not exclude cofinal hits at different anchors. For any fixed rational shift δ the exact eventual invisible subgroup of shifts (q16^i δ∈3ℤ for all sufficiently large s, i≥4L) is ℤ[1/6]. Powers of 2 and 3 are absorbed, and every other denominator prime survives. Retaining every prime-to-6 polar class of the rational head is equivalent to restricting such fixed perturbations to this subgroup.

In fact fixed fifths need not be disambiguated for an appropriate consumer. For q=3L and 3∤a the L residues 16^j a modulo 5q, 0≤j<L, all equal a mod 15. They are distinct already modulo q because 16 has order L there, so they exhaust that coset, of mesh 3/q. This includes 5|a. A strict hit |5F_i−a|<1/(4M) for the actual head gives a shadow by the orbit of a/(5q), with error at j<L bounded by (1/(20q)+t_(i+L))16^j/M. The full shifts must be permitted, i must grow, and an interior subinterval must leave positive distance from the original endpoints. The mesh and tail bound then transfer a required late visit at n=i+j to bbpRecurrence(n+1). A finite-union success at ordinary tolerance in a shifted j/5 model only implies |5F_i−a|<5/(4M) with 3∤a. This constant ALSO transfers with error (1/(4q)+t_(i+L))16^j/M. No hits are supplied by the enlargement.

### Which anchor scale to test

For uniform period α mod 1 with changed seed 47/15+α−π, F_i=q16^iα−q t_(i+L)/M is uniform modulo 3 because q16^i is an integer multiple of 3. Exact single-anchor mass of the strict primitive 1/(4M) test is 1/(3M), independent of i. The sum over s of O(L/M) for all 4L≤i≤12L converges. Thus almost every seed has only finitely many successes in these windows, by the union bound and the first Borel–Cantelli lemma. The same holds for a fixed finite union of rational seed shifts. In particular the cofinal linear-window requirement is a null condition among periods, whereas normality holds almost everywhere. Normality therefore does not imply that requirement; no reverse implication is asserted. There is no use of independence across s, and no metric assertion decides π.

A different test takes H=L² M, all permitted anchors H≤i≤2H−L and all shifts up to L−1. For uniform α let β=(q/3)α mod 1, also uniform. Set b=L+2. The b-digit cylinder containing 1/3 has width 16^(-b). If it occurs at i then |q16^iα−(3u+1)|≤3·16^(-b) for some integer u. Subtracting q t_(i+L)/M retains the strict primitive margin for large s. Disjoint b-digit blocks in [H,2H] are independent at fixed s (all finite base-16 prefixes have their equal Lebesgue lengths). There are floor(H/b) such blocks, all with full allowed shifts. Hence the miss probability is at most exp(−floor(H/b)16^(-b))≤exp(−cL). The sum over s is finite. Almost every period succeeds for every sufficiently large s on this enlarged scale. This is a scale calibration, neither a sharp threshold nor a result about π.

At the enlarged scale the old matched Bugeaud-based necessity is inapplicable. For depths d=O(L), i∈[H,2H], expansion of the actual row uniformly gives

    U_i=q(16^d−M^(-1))/(64i²) · (1+O((d+L+1)/i)).

Indeed A(i−j)=15/(64 i²)(1+O((d+L+1)/i)) on the whole summation range and all geometric weights are positive. At the old d=h+1 the size is O(L²/H²)=o(M^-1). A full primitive hit forces this predecessor within (1/4+o(1))/M of denominator ONE. It fails every old polynomial-scale escape test eventually. More generally d=L leaves U_i=O(1/(M L³)). At d=L+3 log_16 L+O(1) (integer rounding understood) it becomes comparable to 1/M, identifying the drop budget for a literal uncorrected suffix. With m=i−L and the actual reduced S_m=N_m/D_m, a sufficient new strict predicate is

    |q M N_m−a D_m| < D_m/(8M),    3∤a.

This keeps the full moving odd denominator. Satisfying it on cofinally many enlarged windows would imply the previous primitive transfer for q, with all allowed shifts, arbitrary late thresholds and interior room. The previously analyzed linear-denominator exponent 6m and quadratic exponent 32m concern different rational heads. Neither supplies this predicate.

### An initialized terminal quotient experiment in principle

There is a single-terminal-integer formulation of a sufficient enlarged-window test. Put T=2H, write S_T=N/D in lowest terms, D odd, and take the least nonnegative ρ=(L N mod D). The actual Z=floor(L S_T) then satisfies

    Z ≡ (L N−ρ) D^(-1) mod 16^H.

The term L N D^(-1) mod 16^H can be computed from the last H literal kicks alone since 16^H S_(T−H) vanishes modulo 16^H as an odd-denominator rational. The correction ρ D^(-1) uses the least *real* Euclidean remainder and cannot simply be discarded. Choosing one of the preceding nonzero fifth shifts at n=0 preserves the first dyadic term for arbitrarily large T while changing the normalized real remainder.

Among the low H digits of Z, take floor(H/b) disjoint aligned slots of length b=L+2, from the least significant end. A slot equal to floor(16^b/3) (all 5s) is enough. Its preceding position is i=T−(j+1)b for j=0,…,floor(H/b)−1. Thus H≤i≤T−b and |3 Z/16^(T−i)−(3u+1)|≤3·16^(-b) with the proper integer lift u. Since L16^Tπ=Z+ρ/D+L t_T, the true |q16^iπ−(3u+1)| is at most 3(2+L t_T)16^(-b). Subtract q t_(i+L)/M to obtain a strict bound <1/(4M) eventually. All L shifts of this anchor are allowed. The bad set of residues modulo 16^H that miss that one aligned word in every slot has exact cardinality 16^H(1−16^(-b))^floor(H/b)≤16^H exp(−cL). This cardinality concerns all residues. No averaging over residues is licensed at the actual initialized numerator. At this SAME anchor the terminal slot gives M|F_i−(3u+1)|≤6/256+o(1), while the depth-L suffix has M|U_i|=O(L^(−3)). Their sum is eventually below1/8. Thus the slot also implies the displayed moving-denominator predicate for a=3u+1 at that anchor. The enlarged-window tests remain sufficient conditions only, not a restriction on V; no converse from V is claimed.

The known reduced denominator places a stringent limit on a real approximation to the remainder. Write g=gcd(L,D), D'=D/g, r=ρ/g. Then 0≤r<D', gcd(r,D')=1 and r/D'=ρ/D. At T=2H the [previously assessed linear denominator rate](m4-prime-compression.md#the-evaluated-denominator-exponent), a PNT-dependent paper input rather than a Lean theorem, gives log D'=12H+o(H) since g≤L. Put B=16^H. For ANY residue x mod B and any real subinterval I of [0,D'), elementary inclusion–exclusion gives

    #{r∈I : r≡x mod B, gcd(r,D')=1} = |I| φ(D')/(B D') + O(2^ω(D')).

For each squarefree divisor e of D', gcd(e,B)=1. The conditions r≡x mod B and e|r select one class mod Be with interval count |I|/(Be)+O(1). Also ω(D')=o(H), since the product of k distinct primes is ≥k! and log D'=O(H). Therefore φ(D')≥D'/2^ω(D')=exp(12H+o(H)). Even a normalized Archimedean interval of width exp(−(12−log16−η)H), for ANY fixed 0<η<12−log16, together with this exact gcd leaves EVERY r mod B possible for large H. The main term grows at least exp(ηH+o(H)), while the discrepancy is exp(o(H)). Since g D^(-1) is a unit modulo B, translating by any fixed dyadic term leaves every possible low-digit output. This is a bound on the information furnished by the size, gcd and interval of the remainder. It does not vary r after imposing r≡(L/g)N mod D', which fixes the actual value. For a single synthetic terminal head one can even keep D and N mod B. Given a candidate r choose N'≡r (L/g)^(-1) mod D', N'≡N mod B. If 3|D but 3∤D', also impose N'≡1 mod3. CRT gives gcd(N',D)=1 and the prescribed r=g^(-1)(L N' mod D). This control does not preserve the exact initialized BBP drive, the actual real head, or the original period.

The first unsupported source estimate is that the single correlated residue (L N−ρ)D^(-1) escapes that explicit exceptional set on cofinally many of these windows, or that the less restrictive moving-denominator primitive predicate holds there by another argument. A next discriminating arithmetic test is to examine how much the initialized remainder ρ mod 16^H can be constrained jointly with the suffix term L N D^(-1). A bound that treats it as a free or uniformly distributed phase cannot test this membership. Terminal cutoffs from overlapping words do not provide independent samples of the initialized source. This changes both the scale and the relevant arithmetic datum. It does not infer that a compact-window test fails for π or that the larger-window sufficient condition follows from V. Matched escape, actual primitive supply and unconditional V remain open.

### Evidence boundary

The companion checker uses rational arithmetic at finite test indices for the exact kick and pair identities, altered seeds, 5q orbit cosets, short suffix drop, toy comb cardinalities, implanted synthetic terminal words, incomplete unit-class counts and synthetic terminal CRT lifts. It does not search π words or test an actual primitive hit. The asymptotic counting, metric arguments and transfer above are paper arguments. No external theorem was newly sourced. Fixed-modulus PNT and the original BBP tail facts are used only within their previously assessed scope. This author's same-session criticism used pi-argument-critic and the checked recurrence offset. Separate independent review and focused rechecks are recorded in the continuation review.

### Caller reconstruction and evidence

Frozen packet `/tmp/pi-coarse-joint-B1bsvk/`: report SHA-256
23a73b62e6eef661d2475451fdb2a473c41ce701c6cb11975ee00babf7f236b5;
checker94b1b1f63dbf282e01d200e5889ccef2bd0208c22fc968618e428170565107f6;
receipt0a82a95a50cb00bfeea5dfda245e0a33712ff586f7e6b879658b53cec4c86559;
SHA256SUMSaed304b6e2a0e66e624b1c7cc32c2419c8cb9573b91b09d6b448f50d7f92550e.
Parent read the full report/checker and reconstructed monotone lag packing,
full-suffix cancellation, changed-seed limits, fifth-orbit transfer, metric
scale comparison, suffix drop, terminal quotient and unit-class count.
Unchanged replay exit0, empty stderr, byte-identical receipt, saved in
`/tmp/pi-m4-coarse-source-integration-w42ktz_z/parent-replay.txt` and
`parent-stderr.txt`. The receipt has960 each row/split/kick/pairfit checks,
2880 each lag and monotonicity checks,476 prime poles,480 dyadic valuations,
24 orbit cosets,36 each implanted terminal-word/quotient/margin checks,
2720 incomplete unit-class counts and976 synthetic CRT lifts. These finite
fixtures do not prove the asymptotic estimates or test actual π hits.
Separate independent review and focused rechecks completed; no new Lean declaration or V acceptance.

A simple synthetic control also makes the Euclidean correction indispensable.
For B=16^H, D=3L, N=3LB−1, with L a power of3, the positive reduced head
has L N/D=LB−1/3. Its integer quotient moduloB is B−1 (all Fs), while
L N D^(-1) moduloB is (B−1)/3 (all5s). The remainder is2L; subtracting
its dyadic image restores the quotient. This is exact algebra for a synthetic
head, not a counterexample to the initialized BBP source.


## Short-period uncertainty in an initialized primitive shadow

Paper argument at public baseline c15a81de9f48e9038a05732677a7e2ed78c286b6. The starting terminal formula Z=(LN−ρ)/D with ρ the least nonnegative remainder retains the actual Euclidean representative. Knowing LN modulo a selection of factors of D just fixes the corresponding congruences of ρ. Even if most of log D is paid for, the missing step in that approach is still the signed placement of the completed real phase. This report uses a different consumer. It tests a quotient of the exact initialized head by certain rational shifts over the permitted forward orbit. No conclusion about the specific terminal aligned all-5 test follows.

### Primitive shadows tolerate a varying periodic phase

Let L=3^(s−2) tend to infinity, q=3L, M=16^L. For each s let a be ANY integer prime to 3 and let b_j be ANY real phase modulo 1 periodic in j with positive integer period r=o(L). These choices can all depend on s. Then the points

    a16^j/q + b_j (mod 1),  0≤j<L,

have asymptotically uniform averages against each fixed continuous function on the circle, uniformly in the phases and primitive a at the given L,r. In particular every fixed open subinterval of positive length eventually contains a point in its interior, with any fixed smaller interior subinterval available. This concerns a rational model on exactly L consecutive permitted shifts.

Write e(x)=exp(2πix), fix any nonzero integer m and put f(j)=e(ma16^j/q), b(j)=e(m b_j). The powers 16^j exhaust the classes 1 mod 3 modulo q for 0≤j<L, since v_3(16^t−1)=1+v_3(t) for t≥1 (binomial expansion for t prime to 3, then cubing raises the valuation by exactly one). Thus f is L-periodic. For 0≤h<k<K the mean over j mod L of f(j+hr) conjugate(f(j+kr)) vanishes whenever L does not divide m(16^((k−h)r)−1). Indeed this is the complete additive character sum over the classes 1 mod 3, times a unit in the coefficient from a and 16^hr. It vanishes if 0<(k−h)r<L/(3·3^v_3(m)), by the valuation identity. Here the absolute value of m is used when taking its valuation.

Replacing the mean of b(j)f(j) by the mean of b(j) times the average of f(j+hr), 0≤h<K, costs at most 2Kr/L by translating the finite interval and using b(j+hr)=b(j). This boundary loss matters when r does not divide L. Cauchy–Schwarz and the orthogonality above bound the new mean in modulus by K^(-1/2). Taking K=floor((L/r)^(2/3)) gives O_m((r/L)^(1/3)) eventually, since Kr/L→0. Approximating a continuous function uniformly by trigonometric polynomials gives the claimed averages, or one may minorize an interior interval by a nonnegative continuous bump of positive integral. No correlation estimate for π is used.

### Application to the actual rational BBP input

Use the actual initialization S_0=47/15=A(0) and S_(n+1)=16S_n+A(n+1), with the four-factor A in the owner record. Let t_n=16^nπ−S_n>0 with t_n=O((n+1)^−2). At any anchor i≥0 set

    J_i=Σ_(h=1)^L 16^(−h) A(i+h),   S_i+J_i=M^(−1)S_(i+L).

Take a rational representative C_i such that S_i−C_i modulo 1 belongs to (1/E)ℤ/ℤ, with odd positive E and 16^r=1 mod E for some r=o(L) (E=1 is allowed). C_i and E may vary with the anchor and scale. A sufficient estimate is the existence on cofinally many scales of i→∞ and a primitive a such that

    |q(C_i+J_i)−a|<1/(4M).

All L shifts at those anchors must be allowed. Integer changes of C_i are harmless under the corresponding change of a by a multiple of q. One can either specify a representative or ask for existence among all the rational-shift lifts, retaining the actual complementary phase. For E coprime to 3, the existence-among-lifts test is exactly |qE(S_i+J_i)−z|<E/(4M) for some 3∤z: z=Ea+qk with integer k, and Bezout gives that representation since gcd(q,E)=1. In particular the broader criterion still needs a small signed error with the primitive tag. No such estimate is established here.

Write S_i−C_i=k/E for an integer k, including all integer lifts. At j<L the actual pure orbit 16^(i+j)π differs modulo 1 from a16^j/q +16^j k/E by circular distance at most

    (1/(4q)+t_(i+L))16^j/M.

This follows before shifting from 16^iπ=S_i+J_i+t_(i+L)/M. The added phase has period dividing r. Given 0≤u<v≤1 and late threshold N, take a subinterval with positive margin inside (u,v), and take a sufficiently late successful scale with i≥N. The model hits that interior by the preceding lemma, the displayed error tends uniformly to zero, and subtracting t_(i+j) also costs o(1) uniformly. The result is bbpRecurrence(i+j+1)=fract(S_(i+j)) in (u,v), including targets touching 0 or 1. This implication does not restrict V to these anchors, require the H window, or prove a cofinal primitive supply. The checked B4/P3 premises concerning late/open visits retain their scopes.

### Which pieces of the initialized source may actually be removed?

For a reduced rational x=N/(17^e d) with 17∤d choose the canonical b in [0,17^e) with b≡Nd^(−1) mod 17^e (b=0 when e=0). Then x−b/17^e has denominator prime to 17 and carries the exact complementary real lift. Fix ν≥1 and E=17^ν. For each actual A(k) use this decomposition. Retain the whole complementary lift. In its 17 component retain zero if e≤ν, and otherwise retain (b mod 17^(e−ν))/17^e. The deleted part lies in (1/E)ℤ in both cases. Taking the same weighted sum over 0≤k≤i as for the actual S_i defines one explicit C_i with E(S_i−C_i) an integer. All subsequent kicks in J_i are retained literally. Multiplying the retained congruence by integer powers of 16 and summing introduces no uncontrolled nonperiodic phase.

The reduced denominator of A(k) divides (2k+1)(4k+3)(8k+1)(8k+5). These four linear factors have distinct roots 8,12,2,10 modulo 17, respectively. Consequently e>ν can occur only in their four distinct root classes modulo 17^(ν+1), one lift for each invertible slope. At most 4(floor(i/17^(ν+1))+1) indices through i require any retained 17 correction. This is a sparsification solely of the 17 part of the input over all earlier rows, valid also when i is on the enlarged H scale. Higher 17-poles keep their unit numerator modulo 17^(e−ν) and therefore their full denominator 17^e; every other prime component remains. This provides no uniform total-conductor saving. The upper bound alone makes no claim of global cancellation or hit placement.

A growing full incoming prime power can also genuinely occur. For large L use ν=floor((log_17 L)/2), E=17^ν, m_0=(E−1)/8. The first term 4/(8m_0+1)=4/E is the only original row summand through m_0 with denominator divisible by E after reduction: the earlier largest reduced odd factors are below E, the other odd factor at that row is E+4, and 2m_0+1,4m_0+3 are below E. The even powers of two in the original denominators do not affect v_17. Hence v_17(S_(m_0))=−ν. Its canonical full incoming 17-component is b/E with gcd(b,E)=1. The order of 16 mod E is 2·17^(ν−1), since 16≡−1 mod17 and 16²−1=15·17 (binomial expansion, then taking seventeenth powers). Thus this period is O(√L)=o(L). At any i≥m_0 one may remove just the full 17-component of S_(m_0), scaled by 16^(i−m_0), and retain its complete complement and all later kicks. This distinct construction removes the full component at m_0 only. Higher 17 poles that enter later remain. Neither construction supplies the signed bound on the resulting initialized complement.

### A boundary and the next test

A period of length L itself can invalidate the proposed uniform consumer, even for a single rational phase with denominator coprime to q. Set E=(16^L−1)/q, an integer prime to 3 by the valuation formula. Choose a with aE≡1 mod q and k=(1−aE)/q. Exactly a/q+k/E=1/(16^L−1). Its first L iterates lie at most 16^(L−1)/(16^L−1)<1/8, so they miss (1/8,1/4). For sufficiently large L the order of 16 mod E equals L: it divides the power of three L, but a proper divisor would be at most L/3 and E>16^(L/3)−1. This is a model boundary, not an altered BBP orbit or an example against V. It does not classify every intermediate period ratio. Any discarded modulus from the short-period argument divides 16^r−1, so log E≤r log16=o(L); the erased conductor cannot pay a positive leading multiple of L or of H=L²16^L. Whether its prime support is extensive is a different issue.

The short-period enlargement does not by itself fix the short-window metric obstruction. More precisely let R_s=o(L), and let A_s be any deterministic finite anchor set of cardinality N_s with log(max(1,N_s))=o(L). For a uniform changed period α, put x_i=16^i α−t_(i+L)/M. Even allow the modulus E and lift to be chosen after observing α, among ALL E with 16^r≡1 modE for some1≤r≤R_s. A lifted shadow necessarily gives ||qE x_i||<E/(4M), after multiplying byE and dropping the primitive restriction. Since qE16^i is an integer and the tail shift is deterministic, this has measure E/(2M), eventually with E<M. Also Σ_(E|n) E=n Σ_(d|n)1/d≤n(1+log n). Summing over all r≤R_s and their divisors E|16^r−1, then over A_s, bounds the full success event by C N_s R_s16^(R_s−L). Its sum over s converges. Thus almost every period has only finitely many successes in such anchor sets, even with adaptive selection among all these short-period moduli/lifts. No independence across s is used. This is a metric calibration, not a statement about π, and gives no converse from V. Larger anchor sets or a genuinely initialized estimate remain necessary for this proposed route; no specified window is imposed on V.

The genuinely missing estimate is primitive smallness for the retained initialized complement plus the exact forward kicks, possibly allowing all of the above lifts. A discriminating next test is to use E=17^ν and compute the resolution needed jointly for the remaining high-pole numerators and prime-to-17 part at candidate anchors. For a FIXED chosen C_i the displayed sufficient bound is |qE(C_i+J_i)−Ea|<E/(4M), 3∤a; in terms of z=Ea it retains E|z. If all rational-shift lifts are allowed instead, the union test is |qE(C_i+J_i)−z|<E/(4M), 3∤z, with no E-divisibility restriction. Indeed qE(S_i−C_i) is an integer multiple of q, so translating z by it leaves the primitive tag unchanged. A cofinal joint estimate at unbounded anchors with all L shifts would reach this consumer. These strict thresholds are sufficient, not asserted necessary for V or every possible transfer. Source sparseness of the 17 component, unchanged local signed-phase identities, or ordinary π word counts do not give that bound. V remains open. No Lean changes, digit census or new external theorem application. The checker tests finite exact identities and synthetic boundaries; asymptotic estimates and transfer are paper arguments that passed separate independent review and focused recheck.

Finite replay uses no decimal or hexadecimal digits of π. It verifies 2,340 complete additive correlations via integer cyclotomic remainders, including 804 short-lag orthogonalities, 15,614 literal row projection/class checks, 300 accumulated projections, 874 forward splits, 39 incoming propagation checks, 363 model points in the period-L counterexample, 126 signed primitive-margin fixtures and 756 synthetic error identities. These are finite fixtures, not estimates on the sign or frequency of the actual retained phase.

### Caller reconstruction and frozen evidence

Packet `/tmp/pi-shortphase-fGk6h2/`: report15ac8fabb19a3f6ada82fa05da1095982e6046ea9f5d87150305a3b80e534b25;
checkerd4bd133026d6f5cc99cfeb8f26822eee14fba7a5350bf408867b3df9d5de240b;
receipt304428645357100355e4c9b7b54bd87c51064cba54250ecb95b29a9eb6bebe76;
SHA256SUMS888600f5f34507867db05d2afefe7c770dd40b8ede80a1cb85f747c9485ad902.
Parent read the entire report/checker and reconstructed complete correlations,
nondividing-period boundary losses, model-to-actual margins, union of lifts,
17-primary projection/classes, incoming full pole and period-L counterexample.
Unchanged parent replay exit0, empty stderr, byte-identical receipt, saved at
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-initialized-remainder-integration-g_euqlz5/parent-replay.txt`
and `parent-stderr.txt`. Counts do not prove asymptotic equidistribution or
actual retained-phase placements. Independent review and focused recheck completed. No Lean change.


## Polynomial 17-primary uncertainty in an initialized primitive shadow

Paper result relative to public baseline bddab469e60e4fc5d1755aae4c51b1e0ab00b7f0. For every fixed real C>0, put L=3^n, q=3L and let n tend to infinity. For all integers a,k and ν≥0 with 3∤a and E=17^ν≤L^C, the model points

    16^j(a/q+k/E) mod 1,    0≤j<L,

are equidistributed, uniformly in a,k,ν. Explicitly, the supremum of the absolute difference of their average of each fixed continuous circle function from its circle integral tends to zero. Consequently every fixed open interval of positive length is hit on the permitted shifts for every sufficiently large n, uniformly over these choices. The old period condition ord_E(16)=o(L) is unnecessary here. This is a result about a rational model and a conditional application to the fixed BBP recurrence.

### Differencing without wrapping the time interval

Fix a nonzero integer frequency m, and write e(x)=exp(2πix). Choose a fixed positive integer d>C. Set B=2·17^ceil(ν/d); hence B≤34L^(C/d) and 3∤B. Choose 0<γ<min(1−C/d,1/d) and K=floor(L^γ), eventually at least 2. In particular C=1 allows d=2. For any 1≤u<K, the factor 16^(Bu)−1 is divisible by 17^ceil(ν/d): 16²=1+15·17, and raising a unit 1 mod 17^h to the 17th power gains at least one power of 17. Thus the product U=∏(16^(Bu_i)−1) from any d such lags annihilates the denominator E. For p=3 we have the exact identity v₃(16^h−1)=1+v₃(h) for positive h: raising 16 to an exponent prime to 3 preserves its single factor of 3 after subtracting 1; successive cubings gain exactly one by binomial expansion. Therefore

    v₃(maU) = v₃(m)+d+Σ v₃(u_i) ≤ v₃(m)+d+d log₃ K < n

for all large n uniformly in the allowed parameters. The last inequality uses dγ<1.

For clarity, let A_t be the supremum of the absolute mean over j=0,…,L−1 of
e(m(a/q+k/E)16^(j+b) U_t), where b is any nonnegative integer, U_t is the product for t lags, and the empty product is 1. Take this supremum for fixed a,k,E and the above K,B. A multiplicative difference f(j+h) times the conjugate of f(j) multiplies the current coefficient in the exponent by 16^h−1.

For any such level-t sequence f, replace its mean by the mean of K translates f(j+Bv), 0≤v<K. The absolute change is at most B(K−1)/L by counting at most 2Bv lost or gained terms and averaging. Cauchy–Schwarz in j bounds the modulus of the new mean by the square root of the mean squared modulus of the average of translates. Expand this square. Each of the K diagonals equals 1 before dividing by K². Each off-diagonal mean, up to conjugation, is exactly a level-(t+1) mean, with u the positive difference of two indices below K and its starting offset advanced by the smaller translate. It is bounded by A_(t+1). It follows that

    A_t ≤ B(K−1)/L + (1/K + A_(t+1))^(1/2),    0≤t<d.

At t=d the E term is integral, and the mean equals the complete sum of e(maU16^b x/q) over x≡1 mod 3 modulo q, divided by L. Indeed 16 has order L modulo q by the exact 3-valuation identity, and those L classes comprise its whole orbit. Writing x=1+3v for 0≤v<L gives a geometric series that vanishes because L∤maU16^b. This is the only step using a complete period, after the 17-phase has disappeared; all preceding means use the specified length L and retain the finite-interval boundary. Thus A_d=0, and backward application of the inequality a fixed d times gives A_0=o(1) since BK/L→0 and K→∞, uniformly in the model parameters. Trigonometric polynomial approximation gives the continuous-function assertion. A nonnegative continuous bump of positive integral supported strictly inside an interval gives the hit.

The same argument handles a fixed finite set P of odd primes excluding 3. For E=∏p^νp≤L^C supported on P, replace B by the product over νp>0 of (p−1)p^(ceil(νp/d)−1), with empty product 1. Fermat's little theorem and successive p-th powering give p^ceil(νp/d) dividing 16^B−1. Now B≤(∏_{p∈P}(p−1)) E^(1/d), and v₃(B)≤Σ_{p∈P}v₃(p−1) is bounded independently of the exponents. The displayed 3-valuation gains only the additional constant d·v₃(B). All other steps apply. The constants depend on P and C. Inclusion of arbitrary 3-primary phases would permit E=q and k=−a, giving constant zero.

### Actual initialized source and its clock

Let A(k)=4/(8k+1)−2/(8k+4)−1/(8k+5)−1/(8k+6) and use S_0=A(0)=47/15, S_(i+1)=16S_i+A(i+1). Let D_i be the reduced positive denominator of S_i. Each row through i has denominator dividing lcm(1,…,8i+6), hence so does the integer-weighted sum S_i. Consequently its entire 17-primary conductor E_i=17^v₁₇(D_i) is ≤8i+6. In particular, if i≤L^A for any fixed A>0 then E_i≤L^(A+1) eventually. Write S_i=N/(E_i d₀) in lowest terms; choose 0≤k<E_i with kd₀≡N mod E_i (k=0 when E_i=1). The actual lift C_i=S_i−k/E_i has denominator prime to 17. This removes the full 17-primary component at the anchor, including higher valuations insofar as they actually occur in S_i. For unrestricted anchors the theorem applies to this full component only under a polynomial bound on its actual conductor. If only a smaller polynomial factor is elided, every remaining higher 17-part must be kept. All other prime components and all L forward kicks are retained in the single-prime construction.

There are polynomial anchors with full 17-primary period longer than the entire shift interval. Take E to be the least power of 17 ≥34L and i=(E−1)/8, an integer since 17≡1 mod 8. Then 34L≤E<578L, i>q for large L. The term 4/(8i+1)=4/E is the first and only summand through i having 17-denominator valuation ν=log₁₇ E. Earlier original denominators are <E. At i the other denominators are E+3,E+4,E+5, all prime to 17. The unit coefficient at this first pole cannot cancel, so v₁₇(D_i)=ν. Since 16≡−1 mod 17, v₁₇(16²−1)=1, and raising to the 17th power gains exactly one by binomial expansion (raising to a 17-unit exponent preserves the valuation), ord_E(16)=2E/17≥4L. The canonical k is a 17-unit and hence its phase has this full period. These actual anchors meet the new conductor bound. Their signed placement is unproved.

Put M=16^L and J_i=Σ_(h=1)^L 16^(−h)A(i+h), so S_i+J_i=S_(i+L)/M. Suppose on cofinally many scales there are anchors i→∞, all L shifts permitted, E=17^ν≤L^C for one fixed C, C_i=S_i−k/E, and 3∤a with

    |q(C_i+J_i)−a| < 1/(4M).

For t_n=16^nπ−S_n>0, t_n=O((n+1)^−2), the circle distance of 16^(i+j)π from the model at j<L is ≤(1/(4q)+t_(i+L))16^j/M. Subtracting t_(i+j) costs uniformly o(1). A fixed smaller interval strictly inside a requested interval, leaving positive margin, is eventually hit by the model, so bbpRecurrence(i+j+1)=fract S_(i+j) hits the requested interval at arbitrarily late i+j. This includes intervals with endpoint 0 or 1. For a fixed lift k the terminal test is |qE S_(i+L)−zM|<E/4 with 3∤z and z≡qk mod E, since z=Ea+qk. In the complementary coordinates |qE(C_i+J_i)−z′|<E/(4M), its numerator z′=Ea satisfies E|z′ and 3∤z′. For existence among all k the congruence modulo E drops by coprimality with q; the primitive tag remains. Neither signed test has been established for the actual recurrence. No anchor family is necessary for V.

### Calibration and exponential boundary

In the changed-period metric model x_i=16^iα−t_(i+L)/M with uniform α mod 1, the union-lift condition is |qE x_i−z|<E/(4M) for some 3∤z. Over powers of 17≤L^C these events are nested under divisibility by multiplying z and the inequality by 17. For the largest admissible E, qE x_i reduced modulo 3 is uniform because qE16^i/3 is a positive integer. For large L the two admissible neighborhoods modulo 3 are disjoint; their total normalized length is E/(3M). Thus even adaptive choice of the 17-power and lift yields measure ≤N_L L^C/(3M) over a deterministic collection of N_L anchors. If log(max(1,N_L))=o(L), the resulting bounds are summable along L=3^n. Almost every changed period has only finitely many such successes. This gives no assertion about π.

There is an exponential counterexample even within the 17-powers. Fix 0<η≤1, take r=floor(ηL) and E the least 17-power ≥16^r. Choose aE≡1 mod q and k=(1−aE)/q. Then a is primitive and a/q+k/E=1/(qE). For j<r the model lies in [0,1/(16q)], so at least η+o(1) of its mass approaches 0. A continuous bump equal to 1 near 0 with integral <η disproves equidistribution. At η=1 every permitted shift misses (1/8,1/4). Here E<17·16^r. This counterfamily concerns arbitrary model numerators, while the actual source fixes its phase. In particular a bound i≤L²16^L gives only a potentially exponential bound 8i+6 on E_i. The polynomial theorem does not transfer full 17-elision to all such anchors. Neither rare-event calibration nor the exponential counterexample rules out an actual signed hit.

The first unsupported implication for an M4 proof is a cofinal signed primitive placement of the complementary initialized head with every forward kick included. An explicit next test at the displayed first-pole anchors is the terminal congruence and strict integer inequality |qE P−zMD|<ED/4 for reduced S_(i+L)=P/D, preserving the fixed-lift residue z≡qk mod E (or stating an actual union-lift argument), 3∤z and the allowed shift window. No external exponential-sum theorem, source digit census or Lean changes were used. Exact finite fixtures test derivative phases, complete cancellation and its boundary, source valuations, congruences and model counterexamples. They do not establish the asymptotic proof or any cofinal actual hit. V remains open.

### Caller reconstruction and frozen evidence

Packet `/tmp/pi-poly17-vj3Qus/`: report0b5551368aee3abc5b7968f5b57971f728179976253ae129a614a89b24f9623f;
checker022cf774d416e56bc8fd7714f3f06b714d401b4cdd750be7de8caa0624b6b222;
receipt0589b91a3ae665b757b4a721e569873e708cf31f51f55af9e6087183ec276c93;
SHA256SUMS944b9274530e4d5678bc154407aa69c44337d9b37cf1f4e19c3cfcf75d48feb1.
Parent read the full report/checker and reconstructed the finite-interval
supremum recurrence, annihilation/strict3valuation, finite-support variant,
full incoming pole and conductor bound, fixed/union terminal congruences,
metric nesting and exponential17 counterfamily. Unchanged parent replay
exit0, empty stderr, byte-identical receipt, saved under
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-primepower-phase-integration-_05jy09w/`.
Counts:57 annihilations,165 zero histograms,6 nonzero boundary cases,
240 cube expansions,512 fixed-support annihilations,615 source reductions,
3 incoming poles,72 signed coordinate tests,452 exponential boundary shifts.
These finite fixtures do not prove the asymptotic result or test an actual
π hit. Separate independent review and focused recheck completed; no Lean change.


## A uniform mixed-modulus interval estimate and the exact 17-part of the initialized denominator

Paper mathematics at baseline 7f3e9c8dfa75fc09e90c1da192b931940f14f8ee. Let L=3^n, q=3L and n→∞. Fix ε>0. For all integers a,k and 17-powers E≥1 with 3∤a and log E≤(log L)^(3/2−ε), the average of any fixed continuous circle function on

    16^j(a/q+k/E) mod 1,       0≤j<L,

converges uniformly in a,k,E to its circle integral. The range extends every fixed polynomial bound when 0<ε<1/2. Only the reduced denominator of k/E needs to satisfy the bound. Every fixed open interval of positive length is therefore hit at a permitted shift for all sufficiently large scales.

### Assessed source contract

Kerr, Mérai and Shparlinski, *On digits of Mersenne numbers*, Rev. Mat. Iberoam. 38 (2022), 1901–1925. [Publisher PDF](https://ems.press/content/serial-article-files/39096), DOI 10.4171/RMI/1316. Personally inspected pp. 1904–05, 1907, 1919–20. Corollary 2.12 and its referenced notation specialize as follows. Fix p=17, g=16, A=1, ord_p(g)=2 and G=v_p(g²−1)=1. For γ>16 an integer, integer z prime to 17, integers K₀≥0 and 1≤N≤17^γ, write ρ=log N/log(17^γ). The absolute sum of exp(2πi z16^r/17^γ) for K₀<r≤K₀+N is bounded by a constant times N^(1−cρ²)log N+17^8 N^(1−c), with fixed c>0. The exponent constant depends on A, the implied constant may depend on p,A. This is the finite unweighted interval corollary. Inspected PDF SHA-256 2b21d7f63e84123f6556aa54430c263038c6fa654c2750804594ccd57593762f. This extraction does not audit the full source proof or produce a Lean theorem.

### Mixed sums

Reduce k/E to k₀/F in lowest terms, taking F=1 if k=0. For F≤L² use the reviewed polynomial theorem (C=2) in the baseline's “Polynomial 17-primary uncertainty in an initialized primitive shadow.” Its hypothesis 3∤a remains essential. Otherwise F>L². Fix a nonzero Fourier frequency m∈ℤ. Put B=3^ceil((n+1)/2) and K=floor(log L), eventually K≥2. Then BK/L→0. For t=0,1,2 let U_t be the product of t factors 16^(Bu)−1 with 1≤u<K, with U_0=1. Let D_t be the supremum over these lags and b≥0 integral of the modulus of the mean for j=0,…,L−1 of

    exp(2πi m (a/q+k₀/F) 16^(j+b) U_t).

The whole-interval translate inequality is D_t≤B(K−1)/L+sqrt(1/K+D_(t+1)) for t<2. Indeed averaging over shifts Bv, 0≤v<K, costs at most the average of 2Bv/L. Cauchy–Schwarz in j and expansion of the translated square give K diagonal terms. Each off-diagonal is a derivative with positive lag B|v−w|, offset b+B min(v,w), up to conjugation. All derivative means still have length L.

For h=Bu, elementary lifting of the exponent gives v₃(16^h−1)=1+v₃(h). Thus q|U₂. Since B is odd and prime to 17, v₁₇(16^h−1)=0 for u odd, and =1+v₁₇(u) for u even, by lifting 16²=1+15·17. Therefore 17^v₁₇(U₂)≤17² K². Set d=gcd(F,|mk₀U₂|), E′=F/d. We have

    L < L²/(17^(v₁₇(m)+2) K²) < E′ ≤ F

eventually, uniformly in every lag and input for this fixed m. In particular E′=17^γ with γ>16 eventually. The 3-part of the phase is now integral. Set z≡(mk₀U₂/d)16^(b−1) mod E′, using the modular inverse of 16 when b=0. Then z is a unit and the remaining exponents equal z16^(j+1)/E′ modulo integers. Apply the source with K₀=0, N=L, A=1, g=16. The stride B affects the coefficient only. All constants are uniform. Writing X=log L gives

    D₂ ≪ X exp(−c X³/(log F)²) + 17^8 exp(−c X)
       ≤ X exp(−c X^(2ε)) + 17^8 exp(−c X) → 0.

This bound uses E′≤F and natural logarithms. The two translate inequalities imply D₀→0. Uniform approximation by trigonometric polynomials proves the continuous-function assertion, and a nonnegative bump with positive integral supported inside a requested interval proves the hit. These are pointwise-in-test-function limits with uniformity over phases, including k of high 17-valuation. No uniformity in arbitrary Fourier frequencies is assumed.

### Exact source denominator on every anchor

Let S_i=Σ_(j=0)^i 16^(i−j) A(j) for A(j)=Σ_(r=1,4,5,6) c_r/(8j+r), where (c₁,c₄,c₅,c₆)=(4,−2,−1,−1). Thus S₀=47/15 and the next row is always included. If D_i is the reduced positive denominator of S_i, its full 17-primary part is exactly

    E_i = 17^v₁₇(D_i) = P,     P=17^floor(log₁₇(8i+6)).

To prove it, write P=17^ν and T=floor((8i+6)/P), so 1≤T≤16. All denominators have 17-valuation at most ν. Work modulo 17 in rationals with denominator a 17-unit. In P S_i all terms whose denominator has valuation less than ν vanish. The others have denominator tP with 1≤t≤T, t mod 8=r in {1,4,5,6}, and j=(tP−r)/8. This is exactly the row range 0≤j≤i since the next row starts at 8i+9. Because P≡1 mod 16, j≡(t−r)/8 mod 2. Hence (−1)^i P S_i mod 17 is the sum of (−1)^((t−r)/8) c_r/t over those t. Its 16 successive partial values in order T=1,…,16 are

    4, 4, 4, 12, 5, 2, 2, 2, 11, 11, 11, 14, 1, 12, 12, 12.

No top-stratum cancellation occurs. This proves the exact denominator and gives the actual canonical numerator modulo 17 when ν≥1. In particular E_i≤8i+6<17E_i. Thus the consumer's log-conductor hypothesis covers all anchors with log(8i+6)≤(log L)^(3/2−ε), and its exact full-component condition differs from this sufficient condition by less than log 17 in the logarithm. For example, choose E the least 17-power at least exp((log L)^(5/4)), and i=(E−1)/8. This actual family has E_i=E, grows faster than every power of L, and satisfies the bound for ε=1/8 eventually. At i on the order of L²16^L the actual full conductor has log E_i on the order of L.

### Signed placement and remaining obstruction

Take S_i=N/(E_i d₀) in lowest terms, k d₀≡N mod E_i and C_i=S_i−k/E_i, using k=0 for E_i=1. This elides the full 17-component at the anchor. Every other prime component and every forward kick remain. With M=16^L and J_i=Σ_(h=1)^L 16^(−h)A(i+h), the sufficient source condition at cofinally many scales and anchors i→∞, with all L shifts permitted and E_i in the proved range, is

    |q(C_i+J_i)−a|<1/(4M),       a∈ℤ, 3∤a.

Indeed S_i+J_i=S_(i+L)/M. For reduced S_(i+L)=P₁/D₁ its fixed-lift terminal test is |qE_i P₁−zMD₁|<E_i D₁/4, z≡qk mod E_i and 3∤z. Here z=E_i a+qk. If the test holds, the distance on the circle of 16^(i+j)π from the model at 0≤j<L is bounded by (1/(4q)+t_(i+L))16^j/M, where t_n=16^nπ−S_n→0. Subtract t_(i+j) to recover the initialized prefix and use the model hit in a smaller interval with positive margin. The resulting index is bbpRecurrence(i+j+1) for orbit exponent i+j. This works for every open subinterval of [0,1] and every late threshold if the cofinal signed hypothesis is supplied. The checked local interface is PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_iff_pi in PiDisjunctivity/BBP/RationalEntry.lean. Neither it nor the source inequality supplies that signed premise. The first unsupported implication for V is actual cofinal complementary placement.

The metric calibration extends directly. In the changed-period model x_i=16^iα−t_(i+L)/M with uniform α modulo one, the relaxed event is |qE x_i−z|<E/(4M) for some 3∤z. The event is nested along powers of 17 by multiplication. At the largest allowed E it has measure E/(3M) for large L, since qE x_i modulo 3 is uniform and the two admissible neighborhoods are disjoint. A deterministic collection of N_L anchors with log(max(1,N_L))=o(L) therefore has summable success bounds along L=3^n, even allowing adaptive lifts and conductors in this range. This concerns almost every changed period.

At exponential conductors the known countermodel even survives the actual first-pole numerator modulo 17. Choose E the least 17-power ≥16^L and i=(E−1)/8, where the actual canonical numerator is 4 modulo 17. Choose 1≤c≤34 with c≡4q mod 17 and 3∤c (one of two consecutive representatives works). Solve aE≡c mod q and k=(c−aE)/q. Then 3∤a, k≡4 mod 17, and the model at every permitted shift is positive and at most 34/(16q)<1/8 eventually. This construction prescribes one canonical digit only. More generally the baseline counterfamily at E≈16^(ηL), 0<η≤1, disproves uniform equidistribution by concentrating η+o(1) mass near 0. Neither family determines the specific initialized phase.

A discriminating next test at first-pole anchors is to bound the least absolute integer representative of qk_i modulo E_i compatible with 3∤a in qk_i+aE_i. The actual k_i modulo 17^s can be computed from just the tP terms whose denominator valuation is at least ν−s+1, with P here equal to 17^(ν−s+1) for that truncation. Can the higher strata rule out the bounded-numerator exponential countermodel for this actual family? This tests a necessary feature of that particular obstruction. Even its exclusion would leave the signed complement condition open.

No Lean files or production records were changed. The companion checker tests exact derivatives, the offset conversion, the residue table, initialized denominators and a prescribed-tag counterfamily. Its fixtures do not certify the asymptotic estimate, the literature theorem, the signed condition, or V.

### Caller reconstruction and primary-source evidence

Frozen `/tmp/pi-subexp17-QSAmK2/`: report8060182fdb75e52027538511602b96090d1df990d586cf3a57996d23d25c43f6;
checkercf07e325f3a70d0e85f31a4194b5428d01f057284d92c1e64fe1e761fee062d9;
receiptb715c3811d97c883f8cbcdb59951037bbaccd5d23542d4366573dc94e3a19bb5;
SHA256SUMS08d5e13bc69c55f856c8cb3ea302d08231e4f3aeca692196345796b4ab66b928.
Parent read the entire report/checker, reconstructed the effective-conductor
split, two-difference bridge, fixed source hypotheses/offset conversion,
exact all-anchor top-stratum table, actual conductor window, fixed terminal
congruence, metric calibration and prescribed-unit countermodel. Unchanged
replay exit0/empty stderr/identical receipt in
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-subexponential-phase-integration-i9ekm2y0/`.
Finite counts:641 initialized denominator/residue anchors,486 derivative
fixtures at three times each,64 prescribed-unit countermodels. These do not
verify the source theorem, asymptotic estimate or cofinal actual placement.

Parent visually inspected printed1904–05,1907,1919–20 of the publisherPDF.
PDFSHA2b21d7f63e84123f6556aa54430c263038c6fa654c2750804594ccd57593762f;
1905image44e1dab5134cea3660d60ea3844d5b529ceb2f41bc4496eb7c7a88a0cc7f4af7;
1919image0a0b0133257deb08803c0897650702274e95a36a592e6d7711b50a3a273fe29c;
1920imagef4e8074871e26600711ea4608cc6d43eeafb5952e6c7563fab454b7c353d55e6;
1904image8c9aa1d994a31f96b695712cbd7b5f9ccc3a2ae6a74bd0ccdb1384473e301145;
1907imagec37e46043b7228c72480ce81709ee4e22a6fa4344c0cb23620b47216b157e285.
Cor2.12 is an unweighted interval estimate at fixedg16, not prime-weighted
Theorem1.1 or a mixed-modulus theorem without the stated bridge. Source
contract/application audit only; full proof not audited or ported to Lean.
Separate independent paper/source review completed. No new Lean declaration or V/M4 acceptance.


## Coherent initialized 17-primary residues and separation of small primitive numerators

Paper result at d429fa51fc0e918a16dc8b911dddea93b40640a1. On the actual first-pole family, all canonical 17-primary numerators are truncations of one 17-adic unit. At word scales L_n=3^n this excludes a subexponential primitive numerator on a density-one set of scales, for each prescribed subexponential threshold. It does not establish a word hit.

### Exact recurrence on first-pole anchors

Let E=17^ν, ν≥1, i=(E−1)/8, and use the actual S_i=Σ_(j=0)^i 16^(i−j)Σ_r c_r/(8j+r), with (r,c_r)=(1,4),(4,−2),(5,−1),(6,−1). This gives S_0=47/15. Write K_ν=E S_i. The reviewed all-anchor denominator theorem gives the full 17-part E and the canonical k_ν=K_ν mod E. Congruences of these rationals are in the localization at 17.

At the next pole i′=17i+2, consider the new terms whose denominators are multiples of 17. Division by 17 gives exactly the old denominators d≤E: residues r mod 8 are preserved and the cutoff divides down to floor((17E+5)/17)=E. Conversely d=8j+r maps to 17d in row j′=17j+2r. Only d=E+3,E+4,E+5 from the old last row are unpaired. Every new denominator prime to 17 has normalized numerator divisible by 17E, hence disappears modulo 17E.

After normalizing by 17E in the new sum, the paired weight ratio is 16^(2(E−d)). For d=E it is 1. Otherwise e=v₁₇(d) gives 17^e|E−d, so (16²)^(E−d)≡1 mod 17^(e+1) by the binomial theorem or LTE at 16²=1+15·17. The factor E/d has valuation ν−e, giving congruent normalized terms modulo 17E. The three unpaired old terms total E[−2/(E+3)−1/(E+4)−1/(E+5)]≡2E mod 17E, using inverses 6,13,7 mod 17. Subtracting gives

    K_(ν+1) − K_ν ≡ −2·17^ν mod 17^(ν+1).

In particular v₁₇(K_(ν+1)−K_ν)=ν, and k_(ν+1)≡k_ν mod 17^ν. The unique inverse-limit unit K∞ has K∞≡K_ν−2·17^ν mod 17^(ν+1). Direct rational evaluation at i=2 gives K₁≡242 mod 289, hence K₂≡208 mod 289, and so k_ν≡208 mod 289 for every ν≥2. These are source-specific conclusions. No identification of K∞ as an algebraic value, logarithm, or value of known irrationality measure is used.

### Quantitative obstruction for primitive balanced lifts

At n≥0 put L_n=3^n, q_n=3L_n, E_n=17^(ν_n) the least 17-power ≥16^(L_n), and take the actual i_n=(E_n−1)/8. Define

    B_n=min{|c| : c∈ℤ, c≡q_n k_(ν_n) mod E_n, 3∤c}.

The congruence class has primitive representatives because 3∤E_n. These are exactly c=q_n k_(ν_n)+aE_n with 3∤a, as required for the mixed model. For h≥1 any two such representatives c_n,c_(n+h) satisfy E_n|c_(n+h)−3^h c_n by coherence and q_(n+h)=3^h q_n. This difference is nonzero modulo 3. Its absolute value is at least E_n. Minimizers therefore obey

    B_(n+h)+3^h B_n ≥ E_n.

For deterministic T_n≥1 with log T_n=o(L_n), the scales with B_n≤T_n have gaps tending to infinity if infinite: for each fixed H, uniformly for 1≤h≤H, T_(n+h)+3^h T_n<16^(L_n) eventually. Thus their upper natural density is zero. With h=1 the pair inequality forces B_n≥E_n/4 or B_(n+1)≥E_n/4, so limsup_n log B_n/(L_n log 16)≥1/3. These are lower bounds for primitive lifts only. A least unrestricted residue may be divisible by 3. The formerly available freely chosen bounded primitive counterphase cannot persist on consecutive large scales for this actual family.

### Limits of the inference

The exponent 1/3 is optimal under coherence alone. To match any prescribed finite actual unit jet modulo17^s while making the constructed unit literally different from the actual K∞, choose a lift u′ modulo17^(s+1) agreeing with that jet and disagreeing with the actual next digit. Start at n₀ with17^(s+1)|E_(n₀), and choose positive c_(n₀) congruent to q_(n₀)u′ modulo17^(s+1) and prime to3. Adding that modulus if needed gives the primitive tag; the unit jet ensures17∤c_(n₀). Recursively set c_(n+1)=3c_n+E_n. All representatives remain primitive 17-units, and c_n/q_n specify a compatible system modulo E_n. Its limit K* is a 17-adic unit. As E_(n+1)/E_n→∞, c_n/E_n→0 (the recursion for this ratio is (3c_n/E_n+1)E_n/E_(n+1), eventually a contraction tending to zero); consequently c_(n+1)/E_n→1. Eventually c_n<E_n/2 gives B_n=c_n for this model. Since 16^(L_n)≤E_n<17·16^(L_n), the normalized logarithms tend to 1/3.

Small primitive lifts can also recur on a cofinal sparse subsequence for a changed unit. Use the same initial choice c and n₀. Given n_j, take n_(j+1)=n_j+ord_(E_(n_j))(3). Then q_(n_(j+1))≡q_(n_j) mod E_(n_j), so c/q_(n_j) modulo E_(n_j) defines a compatible unit K*. The fixed c is admissible at every selected scale. The phase c/(q_n E_n) stays within c/(16q_n) of zero throughout 0≤j<L_n after multiplication by 16^j on these scales. Both countermodels change the initialized BBP source. If the sharp normalized-rational recurrence is imposed too, use artificial rational values Ṽ_ν=(K* mod 17^(ν+1))+2·17^ν, taking least nonnegative residues. They have canonical truncations K* mod 17^ν and successive differences −2·17^ν modulo 17^(ν+1), without satisfying the BBP row formula.

A single-scale large primitive numerator also need not give covering, even with any prescribed finite actual jet u moduloR=17^s. For E≥16^L with17^s|E choose an integer c within2R+1 of qE/5, with c≡qu modR and3∤c; rounding to the residue class and adding one R if needed gives this choice. Put k≡c q^(-1) modE canonically and a=(c−qk)/E. Then3∤a and k≡u modR. Since5∤q, every absolute lift of c moduloE is at least E/5−O(R), so B≥E/6 eventually. Yet all model points stay within(2R+1)/(16q) of1/5, because multiplication by16 fixes1/5 modulo1. They eventually miss(1/2,3/4) for the ENTIRE permitted L-shift block. These single-scale countermodels impose the finite jet but not the full across-scale coherence or initialized BBP drive. They refute a covering implication from B growth and fixed jets alone, not a source-specific implication using all the actual structure.

Omission of a fixed target by a family of mixed models carrying the initialized k_n at all relevant scales has not been shown to force small primitive numerators B_n. This is the first unsupported implication in using the new bound to infer coverage. Even a covering theorem would require actual signed complementary placement at suitable arbitrarily large anchors: with C_i=S_i−k_ν/E_n and J_i=Σ_(h=1)^L16^(−h)A(i+h), the earlier sufficient condition is |q(C_i+J_i)−a|<1/(4·16^L), 3∤a. It retains all other prime components, all forward kicks and every permitted shift 0≤j<L. Its previously proved uniform covering range in log E is smaller than this exponential family. No actual complementary hit or model interval hit was obtained here. Actual recurrence indices remain i+j+1 for orbit indices i+j. V and M4 remain open.

The companion checker uses three direct exact rational prefixes, modular row sums at four adjacent pole pairs, and six scales of the synthetic sharpness construction. Finite arithmetic only; no digit census, new Lean declaration, inferred closed form, or Diophantine exponent. A next question is whether one can control rational approximations to the actual shifted phases associated with other omitted-word configurations, beyond proximity to zero measured by B_n.

### Caller reconstruction and frozen evidence

Frozen `/tmp/pi-higher17-uMWPA3/`: reported96cfc72fc73565576a787447edd90c4ea7394d078f0683c32643eb914e9f3c;
checker28aa2ad29389baa28f5fd98ab1d1f8320d6f3f73367fbe73f8194f8592b766d7;
receipt1463ee97f2c1e79c4601f6008e5b813fa8a78831954250535c45a31b3da1e200;
SHA256SUMS81df62ac8fcac3835ce178392bf0c9ecab70751445da652ff6635dc27032f641.
Parent read the entire report/checker and reconstructed exact17-dilation,
last companions/sharp valuation, inverse-limit consistency, primitive-tag
separation, density-zero bad scales, sharp exponent and sparse cofinal-small
changed-unit model. Unchanged replay exit0, empty stderr, byte-identical
receipt, saved under
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-higher17-integration-lz9jpby5/`.
Three direct rational prefixes, four adjacent modular pairs and six synthetic
scales/15 pairs do not prove asymptotic separation or any word occurrence.
No actual π digit census, source identification ofK∞ or Lean declaration.
Separate independent review and focused rechecks completed. Earlier sourced-phase reviewI1's unrun
208mod289 suggestion is proved/tested in this distinct cycle, with
this cycle's independent review completed, without changing its earlier disposition.

Parent frozen fixture extension
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-largeB-counter-ls5fjo9b/`:
checker9a56e3f2455677e7691628f94d9b7d0a2b038d921eee7cbad799a2b2e6e4aed1;
receiptf267f9d4edb67ae93fa3b8d74fd52c8afddb5f8a595306484f79e208176bedc2.
Caller exit0/empty stderr, every original receipt line unchanged. Adds exact
next-digit disagreement for the existing sharpness model (actualthirdjet786
mod4913) and4 large-B, finite-jet fixed-point countermodels with every shift
bounded by an exact integer inequality. No actual π digits or target hits.
The original frozen packet remains unchanged; asymptotic construction is paper
mathematics that passed this cycle's focused independent recheck.


## The required shadow precision excludes sublinear anchors

Paper calibration at baseline ff1c39ad04ea95405fbeac77e8c03bfc397aab6b. This is a necessary condition for the specified primitive-shadow route, not a restriction on arbitrary visits or on V itself. It gives no successful anchor and does not strengthen a covering theorem.

### Source contract

Zeilberger–Zudilin, The Irrationality Measure of Pi is at most 7.103205334137..., arXiv1912.06345v2 (8Jan2020), [pinned primary PDF](https://arxiv.org/pdf/1912.06345v2), printedp1. Parent visually read the definition and stated bound, already cited in the canonical-gap assessment. In particular μ(π)<8. The stated definition gives |π−p/Q|>Q^(−μ) for every integerp and every sufficiently large positive integerQ whenever μ exceeds the irrationality measure. We use μ=8 only for a coarse explicit corollary. This is a source-statement/application audit, not an audit of the full published proof or a Lean theorem.

### Necessary anchor lower bound

Let L→∞ through powers of3, q=3L, M=16^L. Let i≥0 be an integer anchor and E≥1 an integer modulus, both allowed to vary withL. Suppose the actual inclusive BBP head satisfies the relaxed union-lift predicate

    |qE S_(i+L)/M−z|<E/(4M),   z∈ℤ.

We do not need the primitive tag for this necessary condition. The original full shadow is the caseE=1. The actual identity is S_(i+L)/M=16^iπ−t_(i+L)/M, with t_n>0 and t_n=O((n+1)^(-2)). Since i≥0, q t_(i+L)=O(1/L) uniformly in i. With Q=qE16^i a positive integer, the displayed predicate gives, for all sufficiently largeL,

    |π−z/Q| < (1/4+q t_(i+L))/(q16^i M) < 1/(q16^i M).

Fix μ>1 such that all large-Q rational approximations satisfy |π−p/Q|>Q^(−μ). Because Q≥q→∞ the source lower bound applies, with no reduction assumption on z/Q. Comparing and taking logarithms gives

    (μ−1)(i log16+log q)+μ log E > L log16.

If log E=o(L), every successful family therefore has

    liminf i/L ≥ 1/(μ−1).

With the primary-source choice μ=8, this is at least1/7. The same proof works for a fixed larger tolerance factor: its logarithm contributes only O(1). It does not apply to an auxiliary early prefix cutoff m whose component is merely propagated to a later actual anchor i; the lower bound concerns that successful i.

### What remains after a small elision

Let S_(i+L)=P/D in lowest terms, D>0 odd. For any integerk, let d be the odd part of the reduced denominator of x=S_(i+L)/M−k/E. Since x+k/E=S_(i+L)/M and M is a power of2, D divides lcm(d,E), hence D≤dE. Thus log d≥log D−log E. This does not assume E divides D or that the subtraction removes a complete primary component.

Use the [previously assessed actual denominator rate](m4-prime-compression.md#the-evaluated-denominator-exponent) log D=6(i+L)+o(i+L), a PNT-dependent paper input, not a Lean fact. For each δ>0 and all sufficiently large i+L, log d≥(6−δ)(i+L)−log E. On the successful families above, log E=o(L), so

    liminf (log d)/L ≥ 6(1+1/(μ−1)).

For μ=8 this is48/7. Thus removing a subexponential conductor does not leave only a polynomial-size odd denominator at the normalized terminal phase. This is a denominator lower bound, not an impossibility theorem for other arithmetic methods. Individual rational spacing does not supply the signed placement required by the consumer.

No actual hit, finite π-digit test, new analytic estimate, Lean declaration or V/M4 acceptance follows. The proof uses the exact checked orbit/tail identities and two explicit paper inputs: the stated irrationality-exponent bound and the actual denominator asymptotic. The omitted-word/model-coverage bridge and cofinal signed placement remain open. The next source test must control the retained joint numerator rather than trying to obtain the required precision at o(L) anchors.

Parent proof/source packet `/tmp/pi-m4-anchor-height-source-20261129/`,
report hashf026ad1d091c2cc3acd981f27033cab51d07cca63297b3586b21c85bb1c9d6b5;
PDF hashb922ee68a427ad5b74617bd2ac6b6a549824eb2d5a8c97eed0d34b2de984155f;
page1 imagebf0395dc152d4c078c6324969d0a73b21f6e816ab8c5167d47f1b3cee8161894.
No fixture or new build is claimed for this analytic paper argument. Independent
review and focused recheck completed; exact source page and quantified hypotheses are retained.


## Across-scale 17-adic coherence: rational shadows, rational units, and all-scales equidistribution failure

Paper result from M4-P1 Cycle 1 at baseline `515e6d4`. Let $L_n=3^n$, $q_n=3L_n=3^{n+1}$, and $E_n=17^{\nu_n}$ be the least power of 17 with $E_n\ge 16^{L_n}$ (so $16^{L_n}\le E_n<17\cdot 16^{L_n}$). For any fixed 17-adic unit $K\in\mathbb{Z}_{17}^\times$ with canonical truncations $k_{\nu_n}\equiv K\pmod{E_n}$ and any sequence of primitive $a_n\in\mathbb{Z}$ ($3\nmid a_n$), write the mixed-model phase as

    θ_n = (a_n/q_n + k_(ν_n)/E_n) mod 1 = (c_n/(q_n E_n)) mod 1,    c_n = q_n k_(ν_n) + a_n E_n.

Here $3\nmid c_n$ and $c_n\equiv q_n K\pmod{E_n}$. This tests what full across-scale 17-adic coherence alone implies at exponential 17-conductors, before invoking any further property of the BBP row formula or Obligation 2 (signed complementary placement).

### Exclusion of fixed and moving rational shadows

For each $n$, let $r_n/s_n\in\mathbb{Q}$ be written in lowest terms with $s_n=3^{v_n}s'_n\ge 1$, $3\nmid s'_n$, and assume $v_n\le n$. Write $c_n/(q_n E_n) - r_n/s_n = m_n + \varepsilon_n$ with $m_n\in\mathbb{Z}$ and $|\varepsilon_n| = \delta_n = \|\theta_n - r_n/s_n\|_{\mathbb{T}}\le 1/2$ (valid because $c_n/(q_n E_n)\equiv \theta_n\pmod{1}$). Since $v_n\le n$, $q_n/3^{v_n} = 3^{n+1-v_n}$ is an integer divisible by 3, so

    d_n := s'_n c_n − r_n · 3^(n+1−v_n) E_n − m_n s'_n q_n E_n = s'_n q_n E_n ε_n ∈ ℤ.

It satisfies $|d_n| = s'_n q_n E_n \delta_n$, $d_n \equiv s'_n c_n \equiv s'_n q_n K \pmod{E_n}$, and $d_n \equiv s'_n a_n E_n \not\equiv 0 \pmod{3}$ (in particular $d_n\neq 0$, so $\theta_n$ never equals $r_n/s_n$). For every $h\ge 1$ and $n$ with $v_n\le n$ and $v_{n+h}\le n+h$, coherence and $q_{n+h}=3^h q_n$ give

    s'_n d_(n+h) − 3^h s'_(n+h) d_n ≡ 0 (mod E_n),
    s'_n d_(n+h) − 3^h s'_(n+h) d_n ≡ s'_n d_(n+h) ≢ 0 (mod 3).

Hence this integer combination is nonzero and divisible by $E_n$, yielding

    s'_n |d_(n+h)| + 3^h s'_(n+h) |d_n| ≥ E_n ≥ 16^(L_n).

Consequences for every coherent $K\in\mathbb{Z}_{17}^\times$ (in particular the actual initialized $K_\infty$):

1. **Fixed rational shadows (including $1/5$, $1/3$, $1/15$, and every periodic point of $\times 16$):** For any fixed $r/s\in\mathbb{Q}$ ($s\ge 1$) and any threshold $T_n\ge 1$ with $\log T_n=o(L_n)$ (in particular $\delta_n\le \eta/16^{L_n}$ for fixed $\eta>0$, which gives $|d_n|<17\eta s' q_n$), the scales with $|d_n|\le T_n$ have gaps tending to infinity and therefore upper natural density zero. The same holds for any fixed finite union of rational periodic orbits. Thus the single-scale $1/5$ countermodel cannot persist on consecutive or positive-density scales under full across-scale coherence.
2. **Moving subexponential rational shadows:** If $v_3(s_n)\le n$, $\log s'_n=o(L_n)$, and $|d_n|\le T_n$ with $\log T_n=o(L_n)$, then for every fixed $H\ge 1$ and $1\le h\le H$, $s'_n T_{n+h}+3^h s'_{n+h} T_n = \exp(o(L_n)) < 16^{L_n}$ eventually; the bad scales again have upper natural density zero. On consecutive scales ($h=1$), for any fixed $\eta>0$, shadowing to accuracy $\delta_n\le \eta/16^{L_n}$ requires $102\eta q_n s'_n s'_{n+1} \ge 16^{L_n}$, excluding all moving rationals with $v_3(s_n)\le n$ and $s'_n\le 16^{\beta L_n}$ for any fixed $\beta<1/4$.
3. **Scope note on $v_3(s_n)>n$:**
   - When $v_3(s_n)=n+1$ (e.g. $s_n=q_n$, $3\nmid r_n$), the $16^j$-orbit of $r_n/s_n$ over $0\le j<L_n$ equidistributes whenever its odd prime-to-3 part lies in the reviewed covering range and $v_2(s'_n)=o(L_n)$.
   - When $v_3(s_n)\ge n+2$, the moving shadow lies explicitly outside the proved exclusion above: neither the reviewed $q_n$-orbit covering theorems nor consecutive-scale exclusion apply uniformly (indeed, for $s_n=3^{v_n}\ge 16^{L_n}$ all $L_n$ shifts of $16^j/3^{v_n}$ stay in $(0,1/16)$, and consecutive-scale coherent shadowing of a common rational $1/3^8$ can occur at $n=4,5$).

### Rational 17-adic units equidistribute uniformly at exponential conductors

Suppose $K^*=p/r\in\mathbb{Q}\cap\mathbb{Z}_{17}^\times$ with integers $p,r$, $r\ge 1$, $17\nmid pr$. For every $\nu\ge 1$ and $E=17^\nu$, the canonical residue $0\le k^*_\nu<E$ with $r k^*_\nu\equiv p\pmod{E}$ writes $r k^*_\nu - p = m_\nu E$ ($m_\nu\in\mathbb{Z}$), hence

    k^*_ν / E = m_ν / r + p / (r E).

Factor $r = 3^v 2^u r''$ with $\gcd(r'',6)=1$. For $n\ge v$, decomposing $m_{\nu_n}/r \equiv b_n/3^v + c_n/(2^u r'') \pmod{1}$ absorbs the 3-primary part into $a'_n := a_n + b_n\cdot 3^{n+1-v}\equiv a_n\not\equiv 0\pmod{3}$. For $j\ge u$, choosing $c'_n\equiv (2^u)^{-1} c_n\pmod{r''}$ satisfies $16^j(c_n/(2^u r''))\equiv 16^j(c'_n/r'')\pmod{1}$ because $2^u\mid 16^j$. Meanwhile, for any continuous $f\in C(\mathbb{T})$ and $\varepsilon>0$, choose $\delta>0$ by uniform continuity so $\|x-y\|_{\mathbb{T}}<\delta\Rightarrow |f(x)-f(y)|<\varepsilon/2$, and fix an integer $C\ge 0$ with $|p|/(r\cdot 16^C)<\delta$. On $u\le j<L_n-C$, $|16^j p/(r E_n)|\le |p|/(r\cdot 16^{L_n-j})<\delta$. The at most $u+C$ boundary shifts alter the average over $0\le j<L_n$ by at most $2(u+C)\|f\|_\infty/L_n\to 0$. Applying the reviewed finite-support polynomial theorem (with fixed odd prime support $\operatorname{supp}(r'')$ excluding 3 and constant conductor $r''$) shows that $16^j(a_n/q_n + k^*_{\nu_n}/E_n)\bmod 1$ ($0\le j<L_n$) equidistributes uniformly over all $3\nmid a_n$. Whether the actual $K_\infty$ is rational is unknown; even if it were, Obligation 2 (actual signed complementary placement) would remain open.

### All-scales failure of equidistribution under full coherence

Full across-scale 17-adic coherence—even matching an arbitrary prescribed finite actual jet $u\bmod 17^s$ of $K_\infty$ and admitting artificial rational lifts $\tilde{V}_\nu=(K^*\bmod 17^{\nu+1})+2\cdot 17^\nu$ with $\tilde{V}_{\nu+1}-\tilde{V}_\nu\equiv -2\cdot 17^\nu\pmod{17^{\nu+1}}$—does **not** imply equidistribution at exponential conductors along any subsequence of scales (for a fixed nonnegative bump $\psi$, the error $|\operatorname{avg}_n(\psi)-\int_{\mathbb{T}}\psi|$ stays uniformly bounded below on every sufficiently large scale $n$).

Take the sharpness unit $K^*\in\mathbb{Z}_{17}^\times$ constructed above by $c_{n+1}=3c_n+E_n$ ($n\ge n_0$, with $17^{s+1}\mid E_{n_0}$, $c_{n_0}>0$, $3\nmid c_{n_0}$, and next-digit disagreement from $K_\infty$), with primitive witnesses $a_n=(c_n-q_n k^*_{\nu_n})/E_n\in\mathbb{Z}$ ($3\nmid a_n$ via $a_n E_n\equiv c_n\not\equiv 0\pmod{3}$). Since $c_n/E_n\to 0$, for all sufficiently large $n$ we have $0<c_n<2E_{n-1}$, hence

    0 < θ_n = c_n/(q_n E_n) < 2 E_(n−1)/(q_n E_n) < 34/(q_n · 16^(2 L_n/3)).

Therefore, for every $0\le j\le \frac{2}{3}L_n-2$ (a block of $\frac{2}{3}L_n-1$ permitted shifts),

    0 < 16^j θ_n < 34/(256 q_n) < 1/(7 q_n) → 0.

Any nonnegative continuous $\psi\in C(\mathbb{T})$ with $\psi(0)=1$ and $\int_{\mathbb{T}}\psi < 2/3$ has orbital average $\ge \frac{2}{3}-o(1)>\int_{\mathbb{T}}\psi$ on **every** sufficiently large scale $n$ (and $\ge \frac{2}{3}-1/L_n$ whenever $\psi\equiv 1$ on an open neighborhood of $0$). More generally, for any fixed integer $d\ge 1$, defining $c_{n_0+(m+1)d}=3^d c_{n_0+md}+E_{n_0+md}$ yields a coherent unit $K^*\in\mathbb{Z}_{17}^\times$ whose primitive witnesses $a_n=(c_n-q_n k^*_{\nu_n})/E_n$ ($3\nmid a_n$) concentrate at least $(1-3^{-d})L_n-1$ shifts in $(0,1/(7q_n))$ on the density-$1/d$ progression $n=n_0+md$. Thus no Weyl-criterion / exponential-sum equidistribution argument can succeed at exponential conductors $E_n\ge 16^{L_n}$ from coherence, finite jets, and the normalized difference congruence alone.

### Cantor-set interval avoidance boundary and finite fixtures

For complete omission of a fixed open interval (rather than equidistribution failure), every inductive coherent extension $c_n=3c_{n-1}+t_n E_{n-1}$ ($3\nmid t_n$) supplies $\log_{16}(E_n/E_{n-1})\approx \frac{2}{3}L_n$ hex digits of freedom, leaving an invariant $\frac{1}{3}L_n$-digit deficit against forcing all $L_n$ shifts near a single point (matching the rational-shadow exclusion above). By contrast, avoiding a fixed open interval such as $(15/16,1)$ costs only $L_n\log_{16}(16/15)\approx 0.0233 L_n$ hex digits of entropy. Starting from the actual initialized 3-digit jet $k_3=786\bmod 4913$ ($k_1=4$, $k_2=208$), the explicit coherent steps $a_1=1$, $t_2=1$, $t_3=8$, $t_4=2$ yield primitive phases avoiding $[15/16,1)$ across all permitted shifts at $n=1,2,3,4$ ($L=3,9,27,81$). A rigorous all-scales proof of Cantor-set intersection for the rigid 17-power grids $\{\alpha+t/17^\Delta\}$ is not claimed here: the naive missing-digit $L^1$ Fourier sum fails to vanish uniformly over arbitrary coprime moduli $R\asymp 16^{2m/3}$—specifically, for the base-16-sparse modulus $R=16^s-1$ ($s=\lceil 2m/3\rceil$), the first-period sum $\sum_{1\le k<16^m/R}|\widehat{\mu_m}(k R)|$ (equivalently $\sum_{k\ge 1}$ for the continuous level-$m$ Cantor probability measure) grows linearly in $m$ via $k=d\cdot 16^j$ ($0\le j<m-s$, $1\le d<16$), so proving vanishing for the deterministic sequence $R=17^\Delta$ cannot rely on size and $\gcd(R,16)=1$ alone. Because the all-scales equidistribution obstruction above already refutes the entire exponential-sum covering route from coherence alone, building a 17-power Maynard-type bound solely to upgrade the countermodel from equidistribution failure to strict interval omission is not justified on the critical path to V.

Frozen packet `/tmp/pi-m4-p1-cycle1-20261222/`: `checker.py` SHA-256 `d76b16c2bb742cdfc9fa58077aae2f1692bd426f4c3c2430ec4ec0fe74ffd96d`, `receipt.txt` SHA-256 `9649019c194a63cde17f67c8f42a64a56a0683a79252cc9283dc01ee23def2d9` (exit 0). Verifies actual $k_1=4,k_2=208,k_3=786$, 90 exact cross-scale rational-shadow inequalities (including $1/5,1/3,2/15$, boundary $v_3(s_n)=n$, and moving denominators), 35 exact rational 17-adic decompositions (including $2\mid r$ and $3\mid r$), exact shift counts for $d=1$ ($n=2..5$: $6/9,18/27,54/81,161/243$) and $d=2$ ($n=3,5$: $24/27,215/243$), the coherent avoiding prefix at $n=1..4$, and linear growth of the $R=16^s-1$ Fourier subsum. Finite arithmetic only; no new Lean declaration, no $\pi$-word hit, and V/M4 remain open.


## Exact 17-adic identity for $K_\infty$ and fixed-lift rarity on first-pole anchors

Paper result from M4-P1 Cycle 2 at baseline `4423888`. Keep $(r,c_r)\in\{(1,4),(4,-2),(5,-1),(6,-1)\}$, $E=17^\nu$, $i_\nu=(E-1)/8$, and $K_\nu=17^\nu S_{i_\nu}\in\mathbb{Z}_{17}^\times$, whose unique 17-adic limit is $K_\infty=\lim_{\nu\to\infty}K_\nu$.

### Exact 17-adic shell series and finite-pole discrepancy

Split $K_\nu = E\sum_{j=0}^{i_\nu} 16^{i_\nu-j}\sum_r c_r/(8j+r)$ into three pieces:
1. The last-row boundary terms $d\in\{E+3,E+4,E+5\}$ ($j=i_\nu$, $r\in\{4,5,6\}$, weight $16^0=1$) give
   $$B_\nu := E\left(-\frac{2}{E+3}-\frac{1}{E+4}-\frac{1}{E+5}\right) \equiv (-2\cdot 6 - 13 - 7)\cdot 17^\nu \equiv 2\cdot 17^\nu \pmod{17^{\nu+1}}.$$
2. The top pole $d=E$ ($j=i_\nu, r=1$) contributes $4$.
3. Every remaining denominator $1\le d<E$ with $d\equiv r\pmod{8}$ writes uniquely as $d=17^{\nu-m} u$ with $1\le m\le \nu$, $1\le u<17^m$, $17\nmid u$, and $u\equiv r\pmod{8}$ (since $17\equiv 1\pmod{8}$). Its row offset is
   $$i_\nu - j = \frac{(E-1)-(d-r)}{8} = \frac{17^{\nu-m}(17^m-u)+(r-1)}{8}.$$
   Write $16=-(1-17)$ in $\mathbb{Z}_{17}^\times$. Modulo $16$, $8(i_\nu-j)\equiv (1-u)+(r-1)=r-u$, so $(-1)^{i_\nu-j}=(-1)^{(u-r)/8}$ independently of $\nu$. For the principal unit $1-17\in 1+17\mathbb{Z}_{17}$, the binomial power $(1-17)^z=\sum_{k=0}^\infty \binom{z}{k}(-17)^k$ converges on all of $\mathbb{Z}_{17}$, obeys $(1-17)^{z_1+z_2}=(1-17)^{z_1}(1-17)^{z_2}$, and satisfies $(1-17)^w\equiv 1\pmod{17^{t+1}}$ whenever $w\in 17^t\mathbb{Z}_{17}$ ($t\ge 0$): for $k=1$, $v_{17}(w(-17))\ge t+1$; for $k\ge 2$, $\binom{w-1}{k-1}\in\mathbb{Z}_{17}$ gives $v_{17}(\binom{w}{k}(-17)^k)\ge t+k-v_{17}(k)\ge t+2$. Since $8\in\mathbb{Z}_{17}^\times$ and $v_{17}(17^{\nu-m}(17^m-u)/8)\ge \nu-m$, we obtain
   $$(1-17)^{i_\nu-j} \equiv (1-17)^{(r-1)/8} \pmod{17^{\nu-m+1}}.$$
   Multiplying by $E/d = 17^m/u$ ($u\in\mathbb{Z}_{17}^\times$) gives exact congruence modulo $17^{\nu+1}$.

Define, for $m\ge 1$ and $a\in\{0,\dots,15\}$,
$$H_a(m) := \sum_{\substack{1\le u<17^m\\ 17\nmid u,\, u\equiv a\pmod{16}}} \frac{1}{u}, \qquad A_r(m) := H_r(m)-H_{r+8}(m) = \sum_{\substack{1\le u<17^m\\ 17\nmid u,\, u\equiv r\pmod{8}}} \frac{(-1)^{(u-r)/8}}{u}.$$
Summing over $1\le m\le \nu$ yields, for every $\nu\ge 1$,
$$K_\nu \equiv 4 + 2\cdot 17^\nu + \sum_{r\in\{1,4,5,6\}} c_r (1-17)^{(r-1)/8} \sum_{m=1}^{\nu} 17^m A_r(m) \pmod{17^{\nu+1}}.$$
Since $A_r(m)\in\mathbb{Z}_{17}$, the infinite series converges in $\mathbb{Z}_{17}$ to
$$K_\infty = 4 + \sum_{r\in\{1,4,5,6\}} c_r (1-17)^{(r-1)/8} \sum_{m=1}^{\infty} 17^m A_r(m),$$
and $K_\nu - K_\infty \equiv 2\cdot 17^\nu \pmod{17^{\nu+1}}$ for every $\nu\ge 1$ (giving a unified proof of $K_{\nu+1}-K_\nu\equiv -2\cdot 17^\nu\pmod{17^{\nu+1}}$).

### Telescoping, Morita 17-adic digamma structure, and $O(M^3)$ evaluation

For $1\le a\le 15$, put $N_m=(17^m-1)/16\in\mathbb{Z}_{\ge 0}$ and $U_a(m)=\sum_{k=0}^{N_m-1} 1/(16k+a)$ ($U_a(0)=0$). Separating multiples of 17 ($16k+a=17v\iff v\equiv a\pmod{16}$ and $1\le v<17^{m-1}$) gives the exact rational identity $H_a(m)=U_a(m)-\frac{1}{17}U_a(m-1)$, which telescopes cleanly:
$$\sum_{m=1}^{M} 17^m A_r(m) = 17^M (U_r(M)-U_{r+8}(M)) = 17^M \sum_{j=0}^{\frac{17^M-1}{8}-1} \frac{(-1)^j}{8j+r} \qquad (M\ge 1).$$

In terms of Morita's 17-adic Gamma function $\Gamma_{17}$ on $\mathbb{Z}_{17}$ and its logarithmic derivative $\psi_{17}=\Gamma'_{17}/\Gamma_{17}$, the functional equation $\psi_{17}(x+1)-\psi_{17}(x)=\mathbf{1}_{17\nmid x}/x$ gives, for every $1\le a\le 15$ and $m\ge 1$,
$$H_a(m) = \frac{1}{16}\left(\psi_{17}\left(\frac{a-1}{16}+\frac{17^m}{16}\right)-\psi_{17}\left(\frac{a}{16}\right)\right),$$
while $16 H_0(m)=\psi_{17}(15/16+17^m/16)-\psi_{17}(1)$. Letting $m\to\infty$ gives $H_a(\infty)=\frac{1}{16}(\psi_{17}((a-1)/16)-\psi_{17}(a/16))$. The reflection law $\psi_{17}(1-x)=\psi_{17}(x)$ implies:
- $H_{(17-a)\bmod 16}(\infty)=-H_a(\infty)$ for all $a\in\{1,\dots,15\}$, and in particular $A_4(\infty)=A_5(\infty)$;
- $A_1(m)$ is an even power series in $h_m=17^m/16$ (since $\psi_{17}(h)=\psi_{17}(1-h)=\psi_{17}(-h)$ for $h\in 17\mathbb{Z}_{17}$ and $\psi_{17}(1/2+h)=\psi_{17}(1/2-h)$), and the Taylor coefficient differences $f_s(x)-f_s(y)=(\psi_{17}^{(s)}(x)-\psi_{17}^{(s)}(y))/s!$ lie in $\mathbb{Z}_{17}$ for all $s\ge 1$ (from $f_s(x+1)-f_s(x)=(-1)^s\mathbf{1}_{17\nmid x}/x^{s+1}\in\mathbb{Z}_{17}$ by density of $\mathbb{Z}_{\ge 0}$), so $v_{17}(A_1(m+1)-A_1(m))\ge 2m$;
- $A_5(m)-A_5(\infty)$ is an odd power series in $h_m$ (via $\psi_{17}(1/4+h)-\psi_{17}(3/4+h)=\psi_{17}(1/4+h)-\psi_{17}(1/4-h)$).

Since $\psi_{17}$ is analytic on each disk $x_0+17\mathbb{Z}_{17}$ (radius $\ge 17^{-1/16}>1/17$), expanding $\psi_{17}(x_a+17^m/16)=\sum_{s\ge 0}\frac{\psi_{17}^{(s)}(x_a)}{s!\,16^s}17^{sm}$ and interchanging the unconditionally convergent non-archimedean double series identifies $K_\infty$ as an infinite 17-adic Lambert series in higher Morita polygamma derivatives $\psi_{17}^{(s)}(a/16)$:
$$K_\infty = 4 + \frac{1}{16}\sum_{r\in\{1,4,5,6\}} c_r(1-17)^{(r-1)/8}\left[-\frac{17}{16}\cdot 16 A_r(\infty) + \sum_{s=1}^{\infty}\frac{17^{s+1}}{1-17^{s+1}}\cdot\frac{\psi_{17}^{(s)}(\frac{r-1}{16})-\psi_{17}^{(s)}(\frac{r+7}{16})}{s!\,16^s}\right].$$
*(This Morita/Barsky local-analyticity step is a standard paper-level input, not a Lean proof.)*

Independently of Morita's function, expanding $(u_0+17^m b)^{-k}=\sum_{t\ge 0}\binom{-k}{t}(17^m b)^t u_0^{-(k+t)}$ yields an exact $O(M^3)$ linear recurrence on the 16-residue power sums $S_a^{(k)}(m)=\sum_{1\le u<17^m,\,17\nmid u,\,u\equiv a\pmod{16}} u^{-k}$ ($0\le a\le 15$, $1\le k\le M$), computing $K_\infty\bmod 17^{40}$ ($\approx 1.67\times 10^{49}$):
- First 16 base-17 digits of $K_\infty$: `[4, 12, 2, 10, 16, 11, 2, 12, 5, 9, 6, 9, 4, 6, 0, 12]`.
- Exact 2D LLL ($\delta=3/4$) on $(1,K_\infty)\bmod 17^{40}$ finds a reduced vector $b_1$ with $\|b_1\|_\infty=3.14\times 10^{24}$ ($\|b_1\|_\infty\le\|b_1\|_2\le\sqrt{2}\,\lambda_1\le 2\max(|p|,|q|)$), rigorously excluding every rational $K_\infty=p/q$ with $\max(|p|,|q|)\le 10^{24}$ (since $\|b_1\|_\infty/2\approx 1.57\times 10^{24}>10^{24}$).
- Degree 2–6 LLL screens mod $17^{40}$ hit the Minkowski bounds ($\max|c|\approx 9.06\times 10^{15},\,8.50\times 10^{11},\,4.44\times 10^9,\,7.55\times 10^7,\,6.13\times 10^6$), and linear LLL against $\{1,\log_{17}(2)/17,\log_{17}(3)/17,\log_{17}(5)/17,\log_{17}(1+\sqrt{2})/17\}$ hits $\max|c|=8.19\times 10^7$: no small-height rational, algebraic, or $\log_{17}$-linear collapse occurs. *(Finite precision rules out small-height relations; it does not prove transcendence or irrationality of $K_\infty$.)*

### Fixed-lift metric rarity on the first-pole family and route suspension

Even if Obligation 1 (exponential-conductor covering for $K_\infty$) were supplied by a new 17-adic transcendence theorem—note that even a finite 17-adic irrationality measure $\mu_{17}(K_\infty)=\mu$ only yields $B_n\ge E_n^{1/(\mu+o(1))}$ (for the primitive numerator $B_n$ defined in [Quantitative obstruction for primitive balanced lifts](#quantitative-obstruction-for-primitive-balanced-lifts)), and every irrational $K_\infty\in\mathbb{Z}_{17}$ has $\mu_{17}(K_\infty)\ge 2$ by Minkowski so $1/\mu\le 1/2$ cannot block near-zero mass concentration or large-$B$ avoidance—Obligation 2 faces an immediate metric barrier on the first-pole family $i_n=(E_n-1)/8$ (one anchor per scale $L_n=3^n$).

In the changed-period model $x_{i_n}(\alpha)=16^{i_n}\alpha - t_{i_n+L_n}/M_n$ with uniform $\alpha\in\mathbb{T}$ ($q_n=3^{n+1}$, $M_n=16^{L_n}$, fixed canonical lift $k_n=K_\infty\bmod E_n$), the fixed-lift complementary placement condition is
$$\exists\, a\in\mathbb{Z},\ 3\nmid a,\qquad \left|q_n\left(x_{i_n}(\alpha)-\frac{k_n}{E_n}\right)-a\right| < \frac{1}{4M_n}.$$
Because $q_n 16^{i_n}/3 = 3^n 16^{i_n}\in\mathbb{Z}_{\ge 1}$, the map $\alpha\mapsto q_n(x_{i_n}(\alpha)-k_n/E_n)\bmod 3$ pushes normalized Haar measure on $\mathbb{T}$ to uniform measure on $\mathbb{R}/3\mathbb{Z}$. For every $n\ge 1$, $M_n=16^{3^n}\ge 4096>1$, so the two admissible intervals $(1\pm \frac{1}{4M_n})$ and $(2\pm \frac{1}{4M_n})$ are disjoint modulo 3 with combined length $1/M_n$. Hence the exact Lebesgue measure of the fixed-lift event at $i_n$ is
$$\mu(\mathcal{E}_n^{\mathrm{fixed}}) = \frac{1}{3 M_n} = \frac{1}{3\cdot 16^{3^n}}.$$
Since $\sum_{n=1}^\infty \frac{1}{3\cdot 16^{3^n}}<\infty$, Borel–Cantelli shows that almost every changed period $\alpha$ succeeds at the fixed-lift first-pole anchors only finitely many times. *(In contrast, the union-lift event has measure $\Theta(1)$ at $E_n\ge M_n$, but subtracting (eliding) the single fixed canonical lift $k_n/E_n$ restores the $1/E_n$ factor. Metric rarity for generic $\alpha$ makes no direct assertion about $\pi$, nor does it apply to searching $\gg 16^{L_n}$ anchors per scale, where $k_i$ is no longer the single constant $K_\infty\bmod E_n$.)* Together, Cycle 1 and Cycle 2 justify suspending the 17-primary first-pole exponential-shadow route and pivoting Cycle 3 to a genuinely non-shadow mechanism for V.

Frozen packet `/tmp/pi-m4-p1-cycle2-20261222/`: `checker.py` SHA-256 `145ec2caa22fd504e82a2d06d7788cecd18da03e310c4060e837292a9d3db120`, `receipt.txt` SHA-256 `2d0c11802b48c6fb6e908aee58ced35fc96d3e959f39a18179757ffc704e34bf` (exit 0). Verifies raw BBP $K_\nu$ vs shell formula for $\nu=1..4$ (exact $K_\nu-K_\infty\equiv 2\cdot 17^\nu\pmod{17^{\nu+1}}$), exact rational telescoping for $M=1,2,3$ and $r\in\{1,4,5,6\}$, fast recurrence match at $M=5$ ($1386252$), Morita symmetries $H_{(17-a)\bmod 16}(\infty)=-H_a(\infty)$ ($a=1..15$) and $A_4(\infty)=A_5(\infty)$ mod $17^{40}$, exact $17^m$-series parities for $A_1,A_5$, and LLL screens mod $17^{40}$. Finite arithmetic only; no Lean change, no $\pi$-word hit, and V/M4 remain open.
