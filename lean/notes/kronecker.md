# Verifying polynomial signs by Kronecker substitution in Lean 4

For every integer $X\ge993$ and every shift $h\ge-0.01$, the supremum of $F_h$ over primitive sets contained in $[X,\infty)$ is one. No set attains this value. [`Farhi.exact_tail`](../Farhi/Cutoff.lean) proves both assertions.

## From distributions to integer residues

In the [flow inequality](cubic.md), use the finite sums

$$
 B_e(t)=\frac{1}{50000}\sum_{j=0}^{35}c_{ej}e^{-6jt}.
$$

The integers $c_{ej}$ appear in [`BernsteinData.lean`](../Farhi/BernsteinData.lean). The first row gives $B_0=1$. Row ten is used for all $e\ge10$. [`Bernstein.lean`](../Farhi/Bernstein.lean) verifies the signs of $-B'_e$ and $2B_e-B_{e+1}$ via the Bernstein basis and proves all the remaining hypotheses of the flow inequality. The same integer coefficients enter the sign test below.

Write $n=2^e m$ with $m$ odd and $\ell=\log m$. Since $10V(x)=10-3x-7x^2+3x^3-3x^4$, let $(v_0,\ldots,v_4)=(10,-3,-7,3,-3)$. After integration, [`CutoffIntegral.lean`](../Farhi/CutoffIntegral.lean) obtains a lower bound for $n v(n)$ of

$$
 \frac1{10^6}\sum_{(r,u)\in L}\frac{u}{\ell+r},
 \qquad r=6j+i,\qquad u=v_i\big(r c_{e+1,j}-2i c_{ej}\big).
$$

Take all pairs $0\le j\le35$, $0\le i\le4$ except $(0,0)$, which has zero residue. The constant terms that arise in partial fractions cancel because $\sum_i v_i=0$. Hence $L$ has 179 entries.

The bound $\log 993>6.9$ and $0.693<\log 2<0.694$ reduce the problem to eleven rows. For row $e\le10$ we have $\ell\ge\max(0,6.9-0.694e)$. It suffices to beat $1/(\ell+0.693e-0.01)$ on this entire half-line. For $e>10$ the same row as at ten applies and the target weight only decreases.

## The recurrence

For row $e$, let $m_e=\max(6900-694e,0)$ and $x=1000\ell-m_e$.
The hypotheses on $\ell$ give $x\ge 0$. Each pair $(r,u)$ in the list
$L$ has $r>0$ and a signed integer residue $u$.

Start with $(P,N,G)=(0,10^6,1)$. For each pair set
$a=m_e+1000r$, $b=m_e+693e-10$, $u_+=\max(u,0)$ and $u_-=\max(-u,0)$.
Update the three polynomials simultaneously.

$$
\begin{aligned}
P'&=(x+a)P+u_+(x+b)G,\\
N'&=(x+a)N+u_-(x+b)G,\\
G'&=(x+a)G.
\end{aligned}
$$

Here $a>0$ and $b\ge 0$. The denominator stays positive. Each step adds
$u(x+b)/(x+a)$ to $(P-N)/G$. Hence the final quotient equals
$$
(\ell+0.693e-0.01)\sum_{(r,u)\in L}\frac{u}{\ell+r}-10^6.
$$

## Recovering the coefficients

In `CutoffPoly.lean`, `eval_update` proves the coefficient recurrence
under Horner evaluation over any commutative semiring. Specializing to
natural numbers gives `pack_eq`. It allows the checker to run the
recurrence directly at $1$ and $R=2^{3072}$.

The checker verifies $P(1)<R$ and $N(1)<R$. Each coefficient is
nonnegative, so its polynomial's value at one bounds it. No digit carries
occur in $P(R)$ or $N(R)$. The lemma `digits_sound` uses remainder and
division by $R$ to compare the coefficients in ascending degree. It checks
all $|L|+1$ positions, including the possible degree-179 term. The constant
comparison is strict. The other comparisons are weak, allowing a zero
leading difference. Thus $P(x)-N(x)>0$ for every real $x\ge0$.

`CutoffRows.lean` uses `decide +kernel` on `passes` for each row.
`passes_sound` then proves `Farhi.Cutoff.row_bound`. The radix bound is
part of the check, so a radix too small for a new input fails the test.

## Development timings

| Single-module check | Seconds |
| --- | ---: |
| Row 5, signed coefficient lists | 140.5 |
| Row 5, separate natural coefficient lists | 8.4 |
| Row 5, packed natural numbers | 4.8 |
| All eleven rows, packed, with the final theorem | 12.4 |

These are separate development runs with Lean 4.29.0, `lean -j 2`, a two-CPU limit and
a 4 GiB memory cap. The proof queue ran one module at a time. Timings
include source transfer, imports, compilation and response, and exclude
waiting behind other jobs. Dependencies were already built. The reusable
`CutoffPoly.lean` proof compiled separately in 6.0 seconds. The largest
improvement came from separating the signs. Packing then reduced the row-5
wall time by a further 43%. The observations include startup costs and
differing imports.
