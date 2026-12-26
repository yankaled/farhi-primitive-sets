# Lean verification of *Sharp Erdős sums on primitive sets*

**Lean proves Theorems 1, 2, 14 and 15 without extra mathematical hypotheses.** Proposition 4 now uses the independent uniform variables and the reordering in Section 2. The two directions at the next threshold include the failure at equality.

The [manuscript](../../primitive-sets.pdf) and [LaTeX source](../../primitive-sets.tex) contain the same numbered results as the copy used for verification. The copies differ in the abstract, byline and AI disclosure.

## What the checks establish

The [statement audit](statements.log) prints the definitions, theorem types and axiom reports. The [combined theorem](../DirectProof.lean#L155) is `Farhi.Paper.Direct.manuscript`. It includes the weighted assertion in Corollary 3. Each proposition below is proved for the actual sums over primitive sets or layers.

| Result | Verified statement | Final Lean declaration |
|---|---|---|
| Theorem 1 | For every $h\ge0$, the supremum is $\max\{F_h(\mathcal P),1\}$. The primes uniquely attain it through $h_*$. Above $h_*$ it is unattained. | [`ViaLayers.theorem1`](../LayerLimits.lean#L113) |
| Theorem 2 | At $C_*$ the inequality is strict on every sufficiently high tail, including for infinite primitive sets. For each $C>C_*$ arbitrarily high layers have sum greater than 1. | [`Direct.theorem2`](../DirectProof.lean#L107) |
| Theorem 14 | Both layer expansions hold, including the term containing $P'(2)/P_2$, the squared logarithms and both stated error bounds. | [`Final.theorem14`](../LayerAsymptotics.lean#L226) |
| Theorem 15 | A cutoff with strict inequality for every primitive set exists exactly when $D<4\log 2$. | [`Direct.theorem15`](../DirectProof.lean#L138) |

The [definitions](../Paper/Claims.lean) fix the quantifiers. The older lemmas `claim2`, `claim14` and `claim15` still expose their inputs for reuse. The direct proofs establish the required estimates and use a separate argument for the lower bound in Corollary 3. The [weights](../Paper/Weights.lean) use $L=\log n$, $Y=\log L$ and the [constants of the draft](../Paper/Constants.lean). For $\omega_C$, Lean takes $D=0$. For $\omega^{[D]}$, it takes $C=C_*$. The index $k$ counts prime factors with multiplicity. Cutoffs are natural numbers, which suffices for subsets of the integers by taking ceilings. Only high layers or tails use the iterated logarithms.

## How the proofs match the draft

**[Proposition 4](../UniformJumps.lean#L1208) and Theorem 1.** [UniformJumps.lean](../UniformJumps.lean) defines a product of uniform laws. It uses one coordinate per prime for all its exponent levels. Other integer coordinates are unused. It checks the expected count above any positive time, local finiteness, absence of ties across primes, infinitely many jumps and their order. It identifies the exponent product $N(t)$, its law and the density of an entrance. The odd composite estimate applies Jensen’s inequality to the prime factors with their multiplicities. An independent uniform draw reorders the first pair at $2p$. The proof verifies the exact first-prime law, positive probability of every ordered prime pair and the strict composite bound at 0.78.

The proof of the upper bound sums over disjoint visits and uses the ratio at the first prime. The [lower bound](../LayerLimits.lean) uses the paper’s layer argument. It derives $F_0(\mathcal P_k)\to1$ from Theorem 14 and uses $n\ge2^k$ to pass to fixed $h\ge0$. This supplies the limit cited from the literature within the formalization. For every fixed $h>h_*$, all sufficiently high layers have sums strictly between $F_h(\mathcal P)$ and 1. [`avoid_early`](../ManuscriptResults.lean) proves the consequence after deleting the initial layers.

**Theorem 2.** The strict upper bound uses the integrated exit inequality, the modified binary tails, the odd-prime corrections and the scalar Laplace estimate. The [endpoint calculation](../SharpUpper.lean) keeps the positive term needed for strictness. The converse follows the separate Abel argument of Section 8. It uses the [holomorphic continuation](../DiskHolomorphic.lean), the [series on the disk](../SharpConstant.lean) and the [real-axis pole estimate](../RealPole.lean). The proof does not need Theorem 14 to get arbitrarily high violations.

**Theorem 14.** Lean constructs the [generating functions for the layer sums](../LayerContinuation.lean), expands the [Euler factors](../ComplexEuler.lean), bounds the [sector remainders](../SectorErrors.lean), and proves the [beta continuation](../BetaContinuation.lean). The [contour calculation](../CauchyTransfer.lean) uses the rays at angles $\pm3\pi/4$, the small arc and the outer circle. It identifies the coefficient before estimating the error. The [principal parts](../PrincipalParts.lean) use parameter derivatives of binomial coefficients. The [last expansion](../LayerAsymptotics.lean) gives errors $O(\log k\log\log k)$ for the weighted expression and $O(\log k)$ for the ordinary expression.

**Theorem 15.** The sufficient direction uses $0<\alpha<2$ in the modified binary correction. At equality the [added term](../EqualityTerms.lean) cancels the leading squared logarithm. The [next expansion](../JTerms.lean) and [boundary calculation](../NextThreshold.lean) retain the positive $R\log R$ term, where $R=\log(1/(2-z))$. This rules out equality and every larger $D$.

[LayerConsequences.lean](../LayerConsequences.lean) also proves that all sufficiently high layers violate the inequality for $C>C_*$, that the normalized endpoint deficit tends to $2\log 2$ after division by $(\log k)^2$, and that each excluded parameter admits a **finite** violating primitive set beyond any prescribed cutoff.

## Other numbered results

| Result | Where to check it | What Lean proves |
|---|---|---|
| Corollary 3 | [Ordinary sum](../LayerConsequences.lean#L81), [weighted sum](../DirectProof.lean#L115), [Appendix C](../Farhi/Cutoff.lean#L81) | The supremum is 1 and is unattained. The ordinary bound applies at $X=1000$, even for $h=-0.01$. The cutoff certificate actually works from 993. The weighted assertion holds for each $C\le C_*$ on all sufficiently high tails. |
| Lemma 5 | [Odd zeta bounds](../Farhi/OddEnvelope.lean#L13) | The functions $V$ and $U$ bound the reciprocal odd zeta factor for every $t>0$. |
| Lemma 6 | [Rational inequalities](../Farhi/Rational.lean#L121) | The four inequalities are §2’s even, odd, possible and forced bounds, with their stated ranges. |
| Theorem 7 | [Visits](../StabilityVisits.lean#L311), [stability](../StabilityArgument.lean#L265) | The two cases of the hitting probability $J$, the 0.8 and 0.9 bounds, positivity below the crossing, the optimal ratio near it, nonattainment and both inequalities at the crossing. |
| Corollary 8 | [Pointwise limits](../StabilityArgument.lean#L442) | The two regimes away from the crossing, the restriction on subsequential limits at the crossing and examples realizing both limits. |
| Lemma 9 | [Product inequality](../ManuscriptResults.lean#L51), [applied laws](../Paper/RealFlux.lean) | Finite prime truncations, separate convergence of the product and rate sum, and the integrated exit bound for arbitrary primitive sets. The general bound only needs the limits. Positivity holds for the laws used here. |
| Lemma 10 | [Binary cells](../BinaryCells.lean), [three inequalities](../BinaryEstimate.lean#L509) | The binary law and all three estimates, including exponent zero. The term $R$ is §5’s allowance divided by four. The same module handles the modification in §10. |
| Lemma 11 | [Truncation](../Paper/Odd.lean#L61), [regularity](../Paper/OddRegular.lean), [recurrence](../Paper/Recurrence.lean#L85) | Vanishing beyond the cutoff, admissibility of the odd laws and the local inequality with the truncated exponent. |
| Lemma 12 | [Odd estimates](../SharpUpper.lean#L184) | The uniform size, product and rate estimates for sufficiently small $t>0$ and $\log n\le t^{-2}$. |
| Lemma 13 | [Common cutoff](../ManuscriptResults.lean#L71) | For every real $\beta$ and every sufficiently small positive cutoff, the series converges on the open disk of radius 2 and the stated real pole limit holds for that same cutoff. |
| Lemma 16 | [Appendix B calculation](../PrimeCrossing.lean#L669), [independent bound](../Farhi/Crossing.lean) | The crossing lies strictly between 0.78 and 0.90. See the distinction below. |

## What still requires judgment

Lean checks the formal statements and their proofs. Matching each definition, quantifier and argument to the prose is a separate review. The formalization follows the principal arguments. Some supporting calculations use different bounds.

- **Section 3.** [Partial summation](../StabilityTail.lean#L231) gives the upper bound $\log 2+5/\log p$ for finite subsets of the prime tail. This suffices for the 0.8 estimate. [The two-sided calculation](../ReciprocalTail.lean) also follows from the reciprocal-prime estimate cited in the paper. With $p\ge286$ prime, the ratio sum over $q\ge p$ differs from $\log 2+1/(2p)$ by at most $5/(12\log^2p)$. The term $1/(2p)$ accounts for $q=p$. [The limit](reciprocal-tail.log) follows as $p$ tends to infinity through primes.
- **Sections 6 and 7.** The [prime divisor sum](../PrimeBounds.lean) uses a split at $\exp(2H)$. The [Laplace calculation](../LaplaceProof.lean) bounds the retained integral directly. These choices give the errors required by the draft.
- **Section 9.** The complex estimates use the smaller disk of radius $5/2$ where the draft allows radii below 3. Some integrals split at $|\lambda|$ in place of $|\lambda|/2$. The coefficient formulas and final error terms agree.
- **Appendix B.** The proof from the cited Rosser–Schoenfeld bound takes that estimate as an explicit hypothesis. Lean checks the partial summation, the tail error below 0.004, the list of 62 primes through 300, the 12-term logarithm estimates and the finite bounds. The project separately proves the enclosure by Euler estimates. The main results therefore use no additional axiom or unproved input for the crossing. The finer approximation $0.803\ldots$ in the abstract lies outside this certificate.
- The report covers the numbered results. It does not certify historical attributions, each citation, or every alternate proof in the prose, such as the short illustrative argument in §4.

## Verification record

[ProofRoutes.lean](../ProofRoutes.lean) inspects the transitive dependencies in the Lean environment. The [record](routes.log) names the checked steps for nine declarations. It checks the steps in the uniform jump construction. All nine declarations exclude the earlier interval construction. For the combined theorem it also rejects the previous extremal theorem, its root proof, the separate Dirichlet lower bound and the older high-layer challenger. The stability and pointwise-limit proofs still use `Farhi.lower_one` through earlier helpers. They also use the uniform construction and the actual layer limit. The dependency checks complement the statement comparison.

The [check summary](checks.txt) covers 166 Lean files. The 125 earlier sources are unchanged. The 41 new files include two audits and 961 additional theorem or lemma reports. The new modules were compiled incrementally with warnings treated as errors. [DraftAudit.lean](../DraftAudit.lean) prints the [definitions and final statements](statements.log). The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The source scan rejects `sorry`, `admit`, `native_decide` and new axioms. The [rational calculations](../rational.log) and [cutoff checks](../cutoff-audit.log) also reproduced their saved output.

## Reproduce the checks

From the repository root, use Python 3.11 or newer and Lean 4.29.0 with Lake.

```sh
python3 verify.py
python3 check_cutoff.py
cd lean
lake exe cache get
lake env python3 check_draft.py
```

The [checker](../check_draft.py) compiles the 166 files in a temporary directory. From `lean`, run `python3 check_draft.py --logs-only` to inspect the recorded checks without compiling.
