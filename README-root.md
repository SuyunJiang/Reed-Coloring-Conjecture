# An additive bound for Reed's coloring conjecture

Yangyang Cheng, Laihao Ding, and Suyun Jiang

**Keywords** · Reed's conjecture, graph coloring, list coloring, chromatic number, list chromatic number, clique number, maximum degree, recoloring, extremal graph theory

## Manuscript

[Read the preliminary manuscript (PDF)](./Reed-Coloring-Conjecture-v1.pdf) · Version 1.0 · December 14, 2026

## Abstract

We use recoloring paths to prove that every finite, nonempty simple graph $G$ on $n$ vertices satisfies

$$
\mathrm{ch}(G) \leq \frac{\Delta(G)+\omega(G)}{2}+O(n^{2/3}).
$$

The error term is uniform over all graphs of order $n$. Starting from a partial list coloring of maximum cardinality, we count directed paths with distinct vertex labels. The key step bounds the number of possible predecessor labels for a fixed endpoint and a fixed sequence of colors. Two nonadjacent predecessors with distinct labels would allow us to recolor along two paths up to their first meeting and gain one colored vertex. Counting paths in both directions yields explicit bounds for ordinary and list coloring.

## Formal Verification

The [Lean 4 formalization](./lean/) verifies the main results of the paper. We use the notation of Theorem 1.

- [Theorem 1](./lean/Reed/Equivalence.lean#L121) gives explicit bounds for ordinary and list coloring.
- [Proposition 2](./lean/Reed/Equivalence.lean#L133) shows that lists of size at least $r+4p^2$ admit a partial coloring leaving fewer than $2p^2$ vertices uncolored.
- [The uniform asymptotic bound](./lean/Reed/Equivalence.lean#L147) uses the same $O(n^{2/3})$ error term for all graphs of order $n$.

The project uses Lean 4.24.0 and Mathlib v4.24.0. The Lean kernel rechecked all 273 declarations across 15 project modules. The proofs contain no `sorry` placeholders and introduce no new axioms.

See the [Lean README](./lean/README.md#check-the-results) for instructions on reproducing the checks.

## AI Disclosure and Draft Status

ChatGPT, an AI model developed by OpenAI, generated the preliminary manuscript. We are reviewing and revising the text, including the correspondence between the written arguments and the formal proofs. The Lean verification covers the formal statements linked above. The manuscript remains a preliminary draft.

We plan to submit a revised version to arXiv.

## Feedback

We welcome comments, corrections, and independent checks of the proofs. Please contact the authors by email or open a [GitHub issue](https://github.com/SuyunJiang/Reed-Coloring-Conjecture/issues).
