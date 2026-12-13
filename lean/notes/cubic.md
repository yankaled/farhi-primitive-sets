# A cubic logarithmic cutoff for negative shifts

**Proposition.** Fix $C\ge 0$. If $A$ is primitive and $\log n\ge 49(C+20)^3$ for every $n\in A$, then
$$
\sum_{n\in A}\frac{1}{n(\log n-C)}<1.
$$


## A common upper bound for finite primitive sets

We give the finite argument behind [`general_flow`](../Farhi/GeneralFlow.lean). Its use of a finite set of odd primes lets us change the distribution at $2$ without constructing an infinite random chain.

Use functions $B_e$ on $[0,\infty)$ with $B_0=1$, $B_e(0)=1$, $0\le B_e\le1$, $B_{e+1}\le2B_e$ and $\lim_{t\to\infty}B_e(t)=0$ for $e>0$. For this bound and the [cutoff at 993](kronecker.md), the functions are smooth with nonnegative integrable $D_e=-B_e'$. The full hypotheses are in [`TailDefs.lean`](../Farhi/TailDefs.lean).

Write $n=2^e m$ with $m$ odd and $\ell=\log m$. For a finite initial segment $Q$ of the odd primes and $t>0$, put

$$
 q_p=p^{-1-t},\qquad Z_Q(t)=\prod_{p\in Q}(1-q_p),\qquad
 H_Q(n,t)=Z_Q(t)e^{-\ell t}/n.
$$

Give $n$ mass $M_Q(n,t)=H_Q(n,t)(B_e(t)-B_{e+1}(t)/2)$. The outgoing edge densities at $n$ are

$$
 f_Q(n,2,t)=\tfrac12 H_Q(n,t)D_{e+1}(t),\qquad
 f_Q(n,p,t)=M_Q(n,t)\frac{(\nu_p(n)+1)(\log p)q_p}{1-q_p}
$$

for odd primes $p$, with $\nu_p(n)$ their exponent in $n$. The edge indexed by $p$ ends at $np$. Define $A_Q(n)$ by integrating the incoming densities over $t>0$, summing over **all** distinct prime divisors of $n$. Every density is integrable since $D_e$ is integrable and $q_p/(1-q_p)$ decays exponentially for each fixed $p$.

When $Q$ contains every odd prime factor of $n$, [differentiation](../Farhi/TailFlux.lean) gives

$$
 \partial_t M_Q(n,t)=
 \sum_{p\in Q\cup\{2\}} f_Q(n,p,t)-
 \sum_{p\mid n} f_Q(n/p,p,t).
$$

At infinity the mass is one at the root and zero elsewhere. At zero it is nonnegative. Thus the total integrated outgoing mass in the selected directions is at most $A_Q(n)+\mathbf{1}_{\{n=1\}}$. For a finite primitive set $S$, include the root and all divisors of members of $S$. Take $Q$ large enough to contain all their odd prime factors. Sum the outgoing bounds over these vertices except $S$. Every incoming edge to any vertex in the closure starts at one of the vertices being summed over, by primitivity. Cancelling the internal terms gives $\sum_{n\in S} A_Q(n)\le1$. See [`TailCut.lean`](../Farhi/TailCut.lean).

Now set $v(n)=\inf_Q A_Q(n)$. Every finite primitive set has $\sum_{n\in S}v(n)\le1$. For the lower bound on $v$, the odd incoming densities sum to at least $\ell M_Q(n,t)$ and the incoming density along the factor $2$ equals $H_Q(n,t)D_e(t)$, interpreted as zero when $e=0$. These formulas hold for every $Q$. [`TailEstimate.lean`](../Farhi/TailEstimate.lean) uses

$$
 Z_Q(t)\ge\left(\sum_{m\ge1,\ m\text{ odd}}m^{-1-t}\right)^{-1}
 \ge V(e^{-t}),\qquad V(x)=1-x^2-\tfrac3{10}x(1+x)(1-x)^2.
$$

This gives the same lower bound on $n A_Q(n)$ for every $Q$, namely the integral below. It therefore also bounds $n v(n)$ from below.

## Capped exponential tails

Put $u=C+20$, $c=2u$, $k=\lceil 3u\rceil$ and $b=\log 2$. In the general flow bound use
$$
a_e=c\min(e,k),\qquad B_e(t)=\exp(-a_e t),\qquad D_e(t)=a_eB_e(t).
$$
These tails satisfy the hypotheses above. In particular, $B_0=1$, $D_0=0$, $B_{e+1}\le B_e$ for $t\ge0$, and $D_e=-B_e'$ is integrable. For $e>0$, $B_e$ decreases from one to zero.

Write $n=2^e m$ with $m$ odd, $L=\log n$, $\ell=\log m$, $a=a_e$ and $s=\ell+a$. For $n\ge2$ we have $s>0$. Define
$$
\begin{aligned}
V(x)&=1-x^2-\tfrac3{10}x(1+x)(1-x)^2,\\
B(s)&=\int_0^\infty e^{-st}V(e^{-t})\,dt\\
&=\frac1s-\frac3{10(s+1)}-\frac7{10(s+2)}
+\frac3{10(s+3)}-\frac3{10(s+4)}.
\end{aligned}
$$
Substituting the tails gives
$$
n v(n)\ \ge\ \int_0^\infty e^{-\ell t}V(e^{-t})
\big[D_e(t)+\ell(B_e(t)-B_{e+1}(t)/2)\big]\,dt
=sB(s)-\frac{\ell}{2}B(\ell+a_{e+1}).
$$

For $s>0$,
$$
\frac{2}{s(s+5)}\le B(s)\le \frac{2}{s^2}.
$$
Indeed, put $P(s)=10s(s+1)(s+2)(s+3)(s+4)$. Multiplying the lower and upper differences by $(s+5)P(s)$ and $sP(s)$, respectively, gives
$$
720+990s+390s^2+48s^3,\qquad
480+760s+350s^2+52s^3.
$$

Assume $L\ge49u^3$. Since $a+c\le 6u^2+4u<7u^2$, we have
$$
4(a+c)\le L,\qquad (a+c)^2<uL,\qquad a^2<u(L-C).
$$
The last inequality follows from $c^2\ge uC$.

**Before the cap**, $e<k$, so $a_{e+1}=a+c$ and $s\ge L$ because $c\ge b$. Thus
$$
\begin{aligned}
n v(n)&\ge \frac{2}{s+5}-\frac{s-a}{(s+c)^2}\\
&\ge \frac1s+\frac{a+c-10}{s^2}.
\end{aligned}
$$
For the second line use $2/(s+5)\ge2/s-10/s^2$ and
$$
\frac{s-a}{(s+c)^2}\le\frac1s-\frac{a+c}{s^2}.
$$
The latter reduces to $s^2-(2a+c)s-c(a+c)\ge0$, which follows from $s\ge4(a+c)$. Also
$$
(a+C)(a+c-10)\le(a+c)^2<uL\le(c-C-10)s.
$$
As $s-a-C>0$, this gives $n v(n)>1/(s-a-C)\ge1/(L-C)$.

**At and beyond the cap**, $e\ge k$, so $a_{e+1}=a=ck\ge u$. Now
$$
n v(n)\ge \frac{s+a}{s(s+5)}.
$$
Set $M=L-C$ and $R=eb-C$. Then $M=s-a+R$ and $R\ge2u-C\ge u+5$, using $b>2/3$. Hence
$$
\begin{aligned}
(s+a)M-s(s+5)
&=R(s+a)-5s-a^2\\
&\ge uR+(u+5)(s+a-u)-5s-a^2\\
&=uM-a^2+(2u+5)a-u(u+5)>0.
\end{aligned}
$$
This proves $n v(n)>1/(L-C)$ in both cases.

Every finite subsum on $A$ is at most one. If $A$ is nonempty, retain the positive difference between $v(n)$ and the claimed summand at one fixed member when taking the supremum of finite subsums. The resulting bound is strict. The empty set has sum zero. $\square$


## Supremum and nonattainment

Fix a positive integer $X$ with $\log X\ge 49(C+20)^3$. For $h\ge-C$ and $n\ge X$, the summands are positive and at most the summands at $-C$. The strict upper bound follows. Conversely, for every $d<1$ the [high-layer argument](proof.md) gives a finite primitive set supported in $[X,\infty)$ whose sum at $\max(h,0)$ exceeds $d$. Its sum at $h$ is at least as large. Thus the least upper bound is one, and no set attains it.

The Lean proof combines [`ExponentialTails.lean`](../Farhi/ExponentialTails.lean), [`ArbitraryBounds.lean`](../Farhi/ArbitraryBounds.lean) and [`Cubic.lean`](../Farhi/Cubic.lean). The public statement is [`Farhi.cubic_tail`](../Farhi/TranslatedTail.lean).
