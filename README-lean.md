# An additive bound for Reed's coloring conjecture

This directory contains a Lean 4 formalization of the main results of the [paper by Yangyang Cheng, Laihao Ding, and Suyun Jiang](../Reed-Coloring-Conjecture-v1.pdf). The numbering follows version 1.0, dated December 14, 2026.

For a finite, nonempty simple graph $G$ on $n$ vertices, let $\Delta$ be the maximum degree and $\omega$ the clique number. Set

$$
p=\lceil n^{1/3}\rceil,\qquad r=\lceil(\Delta+\omega)/2\rceil.
$$

**Theorem 1** gives the additive bounds

$$
\chi(G)\le r+6p^2,\qquad \mathrm{ch}(G)\le r+8p^2.
$$

Reed's exact conjecture remains outside the scope of this formalization.

## Check the results

Start with the [three main statements](./Reed/Equivalence.lean#L121) or the [numerical bounds](./Reed/Statement.lean#L33).

The project uses Lean 4.24.0 and Mathlib v4.24.0. The [toolchain file](./lean-toolchain) selects Lean, and the [Lake manifest](./lake-manifest.json) pins the dependencies. You will need Git, elan, and Bash. The first run requires network access to fetch missing dependencies and cached builds.

From the root of the cloned paper repository, enter the Lean project directory.

```sh
cd lean
```

Run the following commands from this directory, which contains `lakefile.toml` and `verify.sh`.

```sh
lake exe cache get \
  Mathlib.Combinatorics.SimpleGraph.Coloring \
  Mathlib.Combinatorics.SimpleGraph.Clique \
  Mathlib.Analysis.Complex.ExponentialBounds \
  Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Analysis.Asymptotics.Defs \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp
bash verify.sh
```

The [verification script](./verify.sh) runs three checks.

1. Lake builds the project with warnings treated as errors.
2. [Audit.lean](./Audit.lean) prints the theorem statements and their axiom dependencies.
3. [Replay.lean](./Replay.lean) loads the external dependencies into a fresh Lean environment and submits the local declarations to the Lean kernel again. It rejects new axioms and allows only `propext`, `Quot.sound`, and `Classical.choice` as axiom dependencies.

A successful run for this version includes the following line.

```text
Kernel replay passed. Modules = 15, declarations = 273
```

To run the three stages separately, use these commands from the same directory after fetching the dependencies.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

## From the paper to Lean

| Paper | Formal statements | What to check |
| --- | --- | --- |
| Theorem 1 | [`Reed.theorem1_real`](./Reed/Statement.lean#L33), [`Reed.theorem1_finite`](./Reed/Equivalence.lean#L121) | Both numerical bounds, properness, and membership in arbitrary finite lists. |
| Proposition 2 | [`Reed.proposition2_finite`](./Reed/Equivalence.lean#L133) | Lists of size at least $r+4p^2$ admit a proper partial coloring leaving strictly fewer than $2p^2$ vertices uncolored. |
| Uniform error term | [`Reed.corollary_finite`](./Reed/Equivalence.lean#L147) | One function $E(n)$ satisfies both $O(n^{2/3})$ and $o(n)$ bounds uniformly over all graphs of order $n$. |
| Lemma 3 | [`Reed.lemma3_path`](./Reed/PathChecks.lean#L71) | The rainbow path avoids the prescribed labels and has at most $p$ arcs. |
| Equation (4) and Lemma 4 | [`Reed.equation4`](./Reed/PathChecks.lean#L183), [`Reed.lemma4`](./Reed/Core.lean#L89) | The outdegree estimate and the nonempty set with large internal outdegree. |
| Lemma 5 | [`Reed.collision`](./Reed/Merge.lean#L37), [`Reed.lemma5_adj`](./Reed/Merge.lean#L84), [`Reed.lemma5`](./Reed/Merge.lean#L120) | The first meeting of two paths, adjacency of predecessors with distinct labels, and the bound on their labels. |
| Section 5, path counts | [`Reed.path_counts`](./Reed/PathChecks.lean#L227) | Both bounds on the same set of paths before cancellation. |
| Section 5, reservation of colors | [`Reed.Reserve.split_lists`](./Reed/Reserve.lean#L65), [`Reed.Reserve.paper_probability`](./Reed/Probability.lean#L107) | Existence of a common reserve set and the stated probability bound. |

## Proof organization

[Reed.lean](./Reed.lean) exports the core proof. Three supplementary modules relate the formal definitions and proof steps to the paper.

- [Equivalence](./Reed/Equivalence.lean) gives statements for finite nonempty graphs, with arbitrary color types and partial colorings of induced subgraphs.
- [PathChecks](./Reed/PathChecks.lean) identifies the inductive paths with vertex sequences. The core proof counts records from one starting vertex. The supplementary argument recovers the paper's two counts over all starting vertices.
- [Probability](./Reed/Probability.lean) proves the paper's specific probability bound by summing over subsets of the union of the lists. The main proof selects a reserve by conditional expectations. The general Chernoff theorem is outside the scope of the project.

After building the project, use the following Lean snippet to display the main statements and two supplementary results.

```lean
import Reed.Equivalence
import Reed.PathChecks
import Reed.Probability

set_option pp.funBinderTypes true
#check Reed.theorem1_finite
#check Reed.proposition2_finite
#check Reed.corollary_finite
#check Reed.path_counts
#check Reed.Reserve.paper_probability
```
