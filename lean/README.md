# An additive bound for Reed's coloring conjecture

This repository contains a Lean 4 formalization of the main results of *An additive bound for Reed's coloring conjecture* by Yangyang Cheng, Laihao Ding and Suyun Jiang. The theorem numbers refer to the research draft dated 14 December 2026.

For a finite, nonempty simple graph $G$ on $n$ vertices, let $\Delta$ be the maximum degree, $\omega$ the clique number, $p=\lceil n^{1/3}\rceil$, and $r=\lceil(\Delta+\omega)/2\rceil$. **Theorem 1** gives the following additive bounds for ordinary and list coloring.

$$
\chi(G)\le r+6p^2,\qquad \operatorname{ch}(G)\le r+8p^2.
$$

The exact bound conjectured by Reed is outside the scope of the formalization.

## Check the results

Start with [the three main statements](Reed/Equivalence.lean#L121) or [the numerical bounds](Reed/Statement.lean#L33). All proof sources are in this repository. The manuscript PDF is optional for building the project.

The project uses **Lean 4.24.0** and **Mathlib v4.24.0**. The [toolchain](lean-toolchain) selects Lean, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. With Git, elan and Bash available, run the following commands in the repository root. The first run needs network access to obtain missing dependencies. The cache command retrieves the precompiled dependencies used by the project.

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

The [verification script](verify.sh) builds the library with warnings treated as errors. [Audit.lean](Audit.lean) prints theorem types and their axiom dependencies. [Replay.lean](Replay.lean) loads the external dependencies into a fresh Lean environment and submits the local declarations to the Lean kernel again. It rejects new axioms and checks that all axiom dependencies are among `propext`, `Quot.sound` and `Classical.choice`.

A successful run on this version reports the following line.

```text
Kernel replay passed. Modules = 15, declarations = 273
```

To run the three stages individually, use the following commands after obtaining the dependencies.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

## From the paper to Lean

| Paper | Formal statement | What to check |
| --- | --- | --- |
| Theorem 1 | [`Reed.theorem1_real`](Reed/Statement.lean#L33), [`Reed.theorem1_finite`](Reed/Equivalence.lean#L121) | Both numerical bounds, properness, and membership in arbitrary finite lists. |
| Proposition 2 | [`Reed.proposition2_finite`](Reed/Equivalence.lean#L133) | With at least $r+4p^2$ colors per list, an induced subgraph admits a proper list coloring leaving strictly fewer than $2p^2$ vertices uncolored. |
| Uniform error term | [`Reed.corollary_finite`](Reed/Equivalence.lean#L147) | A single function $E(n)$ satisfies both $O(n^{2/3})$ and $o(n)$ bounds for every graph of order $n$. |
| Lemma 3 | [`Reed.lemma3_path`](Reed/PathChecks.lean#L71) | A rainbow exposure path avoids the prescribed labels and has at most $p$ arcs. |
| Equation (4) and Lemma 4 | [`Reed.equation4`](Reed/PathChecks.lean#L183), [`Reed.lemma4`](Reed/Core.lean#L89) | The degree estimate and the nonempty set with large internal outdegree. |
| Lemma 5 | [`Reed.collision`](Reed/Merge.lean#L37), [`Reed.lemma5_adj`](Reed/Merge.lean#L84), [`Reed.lemma5`](Reed/Merge.lean#L120) | The first meeting of two paths, adjacency of predecessors with distinct labels, and the bound on their labels. |
| Section 5, path counts | [`Reed.path_counts`](Reed/PathChecks.lean#L227) | Both bounds on the same set of paths before cancellation. |
| Section 5, reservation of colors | [`Reed.Reserve.split_lists`](Reed/Reserve.lean#L65), [`Reed.Reserve.paper_probability`](Reed/Probability.lean#L107) | The existence of a common reserve set and the specific probability estimate in the paper. |

## Proof organization

[Reed.lean](Reed.lean) exports the core proof. Three further modules relate its definitions and proof steps to the paper.

- [Equivalence](Reed/Equivalence.lean) expresses the conclusions on finite nonempty graphs, including color types in arbitrary universes and a partial coloring on an induced subgraph.
- [PathChecks](Reed/PathChecks.lean) relates the inductive descriptions of paths to vertex sequences. The core argument counts endpoint and color records from one starting vertex. The supplementary proof recovers the two counts over all starting vertices.
- [Probability](Reed/Probability.lean) verifies the paper's displayed probability estimate on the finite space of possible reserve sets. The main proof uses conditional expectations to select the reserve. The general Chernoff theorem is outside the scope of this project.

After building the project, the following Lean snippet displays the principal results and two supplementary checks.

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
