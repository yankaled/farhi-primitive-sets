# Sharp Erdős sums on primitive sets

[Manuscript](primitive-sets.pdf) · [LaTeX](primitive-sets.tex) · [Lean proofs](lean/DirectProof.lean) · [Report a correction](https://github.com/yankaled/farhi-primitive-sets/issues/new)

Which sets of integers maximize a translated Erdős sum? A set $A$ of integers at least two is *primitive* if no two distinct members divide one another. Write $\mathcal P$ for the primes. For a real shift $h\geq 0$, the proposed answer is

$$
F_h(A)=\sum_{a\in A}\frac{1}{a(\log a+h)},\qquad
\sup_{A\ \mathrm{primitive}} F_h(A)=\max\{F_h(\mathcal P),1\}.
$$

There is a unique $t$ with $F_t(\mathcal P)=1$. Through $t$, the primes are the unique maximizer. Above $t$, the supremum is one and no set attains it. This last case rules out the maximizing layers proposed in [Farhi's Conjecture 3.6](https://arxiv.org/pdf/1709.08708v2#page=10). [Lichtman](https://arxiv.org/abs/2110.10146v2) identified the limiting crossing for layers. The issue here is to bound sets that mix different numbers of prime factors.

## Lean formalization

The [combined theorem](lean/DirectProof.lean#L155) proves Theorems 1, 2, 14 and 15 and the weighted assertion in Corollary 3. It covers the translated sum, the sharp correction, both layer asymptotics and the next threshold, including failure at equality.

The [random divisibility chain](lean/UniformJumps.lean#L1208) uses the independent uniform variables and reordering in the paper. The [verification report](lean/exact/REPORT.md) maps all 16 numbered results to Lean and describes where supporting estimates differ. The [deterministic proof](lean/Farhi/Statement.lean) of the translated extremum remains available.

## Reproduction

The two Python programs check rational estimates and the cutoff table. Run the [Lean checks](lean/README.md) separately from the lean directory.

Run from the repository root with Python 3.11 or later and assertions enabled.

```sh
python3 verify.py
python3 check_cutoff.py
```

Build with a current TeX Live installation and latexmk.

```sh
latexmk -pdf -halt-on-error primitive-sets.tex
```

## Related research

[The critical exponents of k-primitive sets](https://github.com/yankaled/k-primitive-sets) proves that the ordinary and strong critical exponents both equal $1/k$ for every integer $k \ge 2$.

## Acknowledgment and citation

This work was developed with assistance from OpenAI Codex (GPT-6.3 Astra).

[*Sharp Erdős sums on primitive sets*](https://github.com/yankaled/farhi-primitive-sets/tree/v1.0.0). Research manuscript, version 1.0.0, 13 December 2026.
