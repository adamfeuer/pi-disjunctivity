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
