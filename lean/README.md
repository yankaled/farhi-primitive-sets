# Sharp Erdős sums on primitive sets

## Manuscript proofs

[Combined theorem](DirectProof.lean#L155) · [Proof guide](exact/REPORT.md) · [Statements](exact/statements.log) · [Dependencies](exact/routes.log)

The declaration `Farhi.Paper.Direct.manuscript` combines Theorems 1, 2, 14 and 15 with the weighted part of Corollary 3. See [Proposition 4](UniformJumps.lean#L1208) for the random chain and [the definitions](Paper/Claims.lean) for the precise quantifiers and error terms.

Run the full check from this directory with Lean 4.29.0, Lake, Git and Python 3.10 or newer.

```sh
lake exe cache get
lake env python3 check_draft.py
```

The checker builds 166 Lean files in dependency order, treats warnings as errors and checks the axiom reports. To read the saved results without rebuilding, use `python3 check_draft.py --logs-only`. The [verification report](exact/REPORT.md) explains the use of the Rosser–Schoenfeld estimate and the independent proofs of the bounds required by the main theorems.

## Original deterministic proof

[Read the main theorem](Farhi/Statement.lean) · [Five-page supplement](notes/formalization.pdf) · [Follow the proof](notes/proof.md) · [Inspect the verification log](verification.log)

A set $A\subseteq\{2,3,\ldots\}$ is primitive if no two distinct members divide one another. Write $\mathcal P$ for the primes. Use natural logarithms and set

$$
 F_h(A)=\sum_{n\in A}\frac{1}{n(\log n+h)},\qquad \pi_h=F_h(\mathcal P).
$$

**For every real $h\ge 0$, the supremum over all primitive sets is $\max(\pi_h,1)$.** There is a unique nonnegative $t$ with $\pi_t=1$, and $0.78<t<0.90$. The primes are the unique maximizer for $0\le h\le t$, including the endpoint. For $h>t$, every primitive set has a strictly better competitor.

The statement [`Farhi.translated_erdos`](Farhi/Statement.lean) spells out the divisibility condition, the domain and both sums. It proves convergence even for infinite primitive sets. `IsLUB` asserts both that the proposed value is an upper bound and that every upper bound is at least that large. The proof treats $\varnothing$ as a primitive set of sum zero.

## Deterministic proof and related results

| Result | Lean entry point |
| --- | --- |
| Supremum, equality cases, crossing and open interval of shifts beating the primes | [`sharp_erdos_sums` and `farhi_interval`](Farhi/Main.lean) |
| Failure of attainment above the crossing, including every layer with a fixed positive number of prime factors | [`no_maximizer`](Farhi/Main.lean) and [`farhi_conjecture_fails`](Farhi/Consequences.lean) |
| Arbitrarily high layers beat the primes above the crossing | [`layers_beat_primes`](Farhi/Consequences.lean) |
| Best stability constant near the crossing, its nonattainment, and a uniform deficit at the crossing | [`sharp_stability`](Farhi/Stability.lean) |
| Pointwise limits of sequences approaching the supremum | [`pointwise_classification`](Farhi/Pointwise.lean) |
| Unattained supremum $1$ for sets in $[X,\infty)$, for all integers $X\ge 993$ and all shifts $h\ge -0.01$ | [`exact_tail`](Farhi/Cutoff.lean) |
| The same tail result for all $h\ge-C$ if $C\ge0$ and $\log X\ge49(C+20)^3$ | [`cubic_tail`](Farhi/TranslatedTail.lean) and [proof note](notes/cubic.md) |

The two cutoff conditions are sufficient. The first improves the round cutoff of 1,000 in the manuscript. The second gives an explicit bound for arbitrary fixed negative shifts. The project does not address optimal cutoffs or further decimal digits of the crossing.

## Reproduce the deterministic proof

Use Python 3.10 or later, Git, and Lean with Lake. The `lean-toolchain` file selects Lean 4.29.0. The manifest pins mathlib to `8a178386ffc0f5fef0b77738bb5449d50efeea95` and records the transitive dependencies. With the Lean toolchain available through elan, run these commands at the root of the extracted project.

```sh
lake exe cache get
lake env python3 verify.py
```

The first command fetches dependencies and precompiled mathlib files. The second command uses the toolchain's `lean` and `leanchecker`. The recorded run used a prepared dependency cache. The archive contains the project sources and excludes the toolchain and dependency cache.

- For the main theorem alone, use `lake env python3 verify.py --core`. This selects 40 files including the core audit.
- To use one Lean thread, append `--jobs 1`. The default is two threads. The script compiles one file at a time.
- For development, `lake build Farhi` builds the library and `lake env lean Audit.lean` prints statements, definitions and axiom reports.
- On systems with GNU coreutils, `sha256sum -c SHA256SUMS` checks the archive contents. On macOS use `shasum -a 256 -c SHA256SUMS`.

## What verify.py checks

[`verify.py`](verify.py) builds the project in dependency order into a new temporary directory. It treats warnings as errors and rejects unexpected or missing axiom reports. [`Audit.lean`](Audit.lean) covers 24 declarations. The [core audit](Farhi/AuditCore.lean) repeats five of them. The allowed axioms are Lean's `propext`, `Classical.choice` and `Quot.sound`. The proof uses exact arithmetic, including [kernel evaluation of the cutoff inequalities](notes/kronecker.md).

The script records a SHA-256 digest of the Lean sources in build order. For each source, the digest includes its relative UTF-8 path, a zero byte, the file bytes, and another zero byte. The default run then asks Lean's bundled `leanchecker` to replay all 82 modules under `Farhi/` against their imports. The two remaining files are the library entry point and the top-level audit. The replay uses the same Lean kernel and cached dependencies. It does not rebuild mathlib or provide a second implementation of Lean.

## Context

The translation question and Conjecture 3.6 appear in [Farhi, version 2, p. 10](https://arxiv.org/pdf/1709.08708v2#page=10). [Lichtman](https://arxiv.org/abs/2110.10146v2) studied the limiting crossing for high layers. The flow construction builds on [Alexeev et al.](https://arxiv.org/abs/2605.00301), who credit GPT-5.4 Pro with the initial von Mangoldt chain method. This project formalizes results from the manuscript *Sharp Erdős sums on primitive sets* using a deterministic proof. This work was developed with assistance from OpenAI Codex (GPT-6.3 Astra).
