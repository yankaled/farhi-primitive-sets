# How the proof works

The main proof has two independent inequalities. A flow on divisibility bounds every primitive set from above. Weighted sums over layers force every upper bound to be at least one. [`RootFlow.lean`](../Farhi/RootFlow.lean) combines them. [`Statement.lean`](../Farhi/Statement.lean) gives the full theorem using standard Lean and mathlib notation.

## 1. Locate the crossing

Write $w_h(n)=1/[n(\log n+h)]$ and $\pi_h=\sum_p w_h(p)$. On a dyadic block $2^j\le p<2^{j+1}$, a bound on the primorial gives $\sum\log p\le 2^{j+1}\log 4$. The sum of the weights on that block is therefore $O(1/j^2)$ uniformly for $h\ge0$. This yields convergence and continuity. Termwise comparison gives strict decrease.

[`Crossing.lean`](../Farhi/Crossing.lean) proves $\pi_{0.78}>1>\pi_{0.90}$. Its estimates use the logarithm of the odd Euler product, a correction for prime powers, and the series

$$J(h)=\sum_{n\ge1}\frac{1}{n(2n+h)}.$$

The proof isolates eight terms of $J$ and five small odd primes. It bounds the tails analytically. [`Taylor.lean`](../Farhi/Taylor.lean) certifies exponential inequalities with an exact finite coefficient test and a bound on every higher coefficient. It follows that a unique nonnegative $t$ satisfies $\pi_t=1$.

## 2. Send mass along divisibility edges

For a finite set of primes $D$, take $\lambda_2=1$ and $\lambda_p=\log p$ for odd primes. Write $\nu_p(n)$ for the exponent of $p$ in $n$. For $u>0$, set

$$
 q_p=\frac{e^{-\lambda_p u}}p,\qquad
 m_D(n,u)=\prod_{p\in D}(1-q_p)\,
 \frac{\exp(-u\sum_p\nu_p(n)\lambda_p)}n.
$$

For $p\in D$, assign the edge from $n$ to $np$ the density

$$
 m_D(n,u)\frac{(\nu_p(n)+1)\lambda_p q_p}{1-q_p}.
$$

When every prime divisor of $n$ lies in $D$, differentiating $m_D$ gives the sum of outgoing densities minus the sum of incoming densities. Integrating gives a bound on outgoing mass. Only the root $1$ supplies extra mass, at most one. [`FlowCalculus.lean`](../Farhi/FlowCalculus.lean) and [`ProductFlow.lean`](../Farhi/ProductFlow.lean) pass to the limit over prime cutoffs. Only finite collections of outgoing edges need a bound.

Let $r(p)$ be the initial mass at prime $p$, and $E(m,n)$ the integrated edge mass for $m\ge2$. The starting weights must match $w_t(p)$. For each odd prime $p$, add $w_t(p)-r(p)$ to $E(p,2p)$ and subtract the same amount from $E(2,2p)$. The incoming mass at each composite stays fixed. [`PrimeLocal.lean`](../Farhi/PrimeLocal.lean) proves both adjusted edges are nonnegative. [`Transfer.lean`](../Farhi/Transfer.lean) uses $\pi_t=1$ to bound the adjusted outgoing mass at $2$.

After the change, set $W(p)=w_t(p)$ at primes and let $W(n)$ be the incoming mass at composites. The key local estimate in [`Composite.lean`](../Farhi/Composite.lean) is

$$W(n)>w_{0.78}(n)>w_t(n)\qquad(n\text{ composite}).$$

## 3. Bound an arbitrary primitive set

For a finite primitive set $S$, take the divisors of its members that are at least two. No member of $S$ can be a proper divisor of another. Cancel internal edges, allowing each vertex a nonnegative factor $R(n)$ that cannot increase along an edge. [`Cancellation.lean`](../Farhi/Cancellation.lean) gives

$$
 \sum_{n\in S}R(n)W(n)\le
 \sum_{p\mid \prod_{n\in S} n} R(p) w_t(p),
$$

where the right side counts distinct primes. For $0\le h\le t$, use $R(n)=(\log n+t)/(\log n+h)$. This function decreases weakly with $n$ and $R(n)w_t(n)=w_h(n)$. The right side is at most $\pi_h$.

[`Upper.lean`](../Farhi/Upper.lean) first sums the nonnegative majorant over the whole set. Thus a strict gain at any single composite survives passage to infinite sets. A proper subset of the primes omits a positive term. This proves uniqueness up to and including $t$. For $h>t$, each nonempty set has strictly smaller sum than at $t$. The empty set has sum zero.

## 4. Prove sharpness without a layer asymptotic

Let $\Omega(n)$ count prime factors with multiplicity. A layer $\{n:\Omega(n)=k\}$ is primitive for $k\ge1$. Suppose $M$ bounds all finite subsums in all such layers. For $0<z<1$ and $u>0$, [`Dirichlet.lean`](../Farhi/Dirichlet.lean) compares Euler factors to obtain

$$
 \sum_{n\ge1}\frac{z^{\Omega(n)}}{n^{1+u}}
 \ge e^{-(1-z)E}u^{-z},
 \qquad E=2\sum_{n\ge1}n^{-2}.
$$

On the grid $u_j=\delta z^j$, weight each value of this series minus its $n=1$ term by $e^{-\delta h}(u_j-u_{j+1})$. Summing first by layer bounds this expression by $Mz/(1-z)$. Telescoping on the grid gives the opposite estimate. [`Lower.lean`](../Farhi/Lower.lean) obtains

$$
 e^{-\delta h}\big(e^{-(1-z)E}z\delta^{1-z}-(1-z)\delta\big)\le Mz.
$$

Send $z$ up to one, then $\delta$ down to zero. This gives $M\ge1$. Since the primes themselves are admissible, the desired least upper bound follows. For any fixed finite list of layers their sums tend to zero as the shift grows. Applying the lower bound at a larger shift forces arbitrarily high layers to beat any given level below one at the original shift. See [`HighLayers.lean`](../Farhi/HighLayers.lean).

## 5. Recover the sharp stability constant

Let $K(h)$ be the infimum of $(\pi_h-F_h(A))/F_h(A\triangle\mathcal P)$ over primitive $A\ne\mathcal P$. The denominator equals the sum of the weights of the omitted primes and the included composites. [`Distance.lean`](../Farhi/Distance.lean) justifies this decomposition and proves positivity.

The proof bounds the loss from omitting a small prime and groups edges into semiprimes by their smaller prime factor. For sufficiently large primes $p$, the sum of these grouped masses is at most $0.99w_t(p)$. [`ChebyshevTail.lean`](../Farhi/ChebyshevTail.lean) and [`SemiprimeTail.lean`](../Farhi/SemiprimeTail.lean) get the needed margin from $\log 4\cdot\log 2<1$.

These estimates give $K(h)>0$ for $0\le h<t$. Near the crossing, [`Stability.lean`](../Farhi/Stability.lean) proves $\pi_h F_h(A\setminus\mathcal P)<F_h(\mathcal P\setminus A)$ for every competitor distinct from the primes. Rearranging gives a strict lower bound on each ratio. A subsequence of high layers approaches that bound, so $K(h)=(\pi_h-1)/(\pi_h+1)$ on some interval $[h_0,t]$ with $0.78<h_0<t$. No individual competitor attains the infimum.

For an extremizing sequence, membership at each fixed integer eventually agrees with the primes below the crossing and with the empty set above it. At the crossing either set can be a pointwise limit. These are the only possibilities, even along subsequences. See [`Pointwise.lean`](../Farhi/Pointwise.lean).
