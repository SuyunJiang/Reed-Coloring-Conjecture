import Reed.Statement

/-!
# An additive bound for Reed's coloring conjecture

Cheng, Ding and Jiang, draft dated 14 December 2026.

This is the public entry point. The two statements below use only Mathlib
and Lean objects in their conclusions. In particular they do not require
the reader to trust any project-specific definition of list colourability.
For the numerical ch(G) statement see Reed.theorem1_real. For the uniform
asymptotic bound see Reed.corollary.
-/
noncomputable section
open Finset
open scoped Classical
namespace Reed

variable {V C : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two explicit upper bounds. The second is stated for *every*
assignment of finite lists over a colour type in an arbitrary universe. -/
theorem paper :
    let p := ⌈(Fintype.card V : ℝ) ^ (1/3:ℝ)⌉₊
    let r := ⌈((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2⌉₊
    G.chromaticNumber ≤ ↑(r + 6*p^2 : ℕ) ∧
      ∀ L : V → Finset C, (∀ v, r + 8*p^2 ≤ (L v).card) →
        ∃ g : G.Coloring C, ∀ v, g v ∈ L v := by
  refine ⟨(theorem1_real G).1,?_⟩
  intro L hL
  apply theorem1_lists (G := G) (L := L)
  simpa only [radius,half_up,ceilCube_eq] using hL

/-- Proposition 2 without custom predicates. Uncoloured vertices carry
none. For a coloured vertex, the selected colour must belong to its list
and must not occur on any neighbour. -/
theorem paper_partial (L : V → Finset C) :
    let p := ⌈(Fintype.card V : ℝ) ^ (1/3:ℝ)⌉₊
    let r := ⌈((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2⌉₊
    (∀ v, r + 4*p^2 ≤ (L v).card) →
    ∃ f : V → Option C,
      (∀ v c, f v = some c → c ∈ L v ∧ ∀ w, G.Adj v w → f w ≠ some c) ∧
      (univ.filter fun v => f v = none).card < 2*p^2 := by
  intro p r h
  have hk : ∀ v, radius G + 4*(ceilCube (Fintype.card V))^2 ≤ (L v).card := by
    simpa only [p,r,radius,half_up,ceilCube_eq] using h
  obtain ⟨f,hf,hu⟩ :=
    proposition2 (G := G) (ceilCube_pos Fintype.card_pos) (le_ceilCube_pow _) hk
  exact ⟨f,hf.valid,by simpa only [p,holes,ceilCube_eq] using hu⟩

end Reed
