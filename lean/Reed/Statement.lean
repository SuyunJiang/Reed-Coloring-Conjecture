import Reed.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-! Matching the paper's real-number notation, and uniform asymptotics.
The same error function works for every graph of a given order. -/
noncomputable section
open Filter Asymptotics
namespace Reed

theorem ceilCube_eq (n : ℕ) : ceilCube n = ⌈(n:ℝ) ^ (1/3:ℝ)⌉₊ := by
  have cube : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
    simpa using (Real.rpow_inv_natCast_pow (x := (n:ℝ)) (n := 3)
      (by positivity) (by decide))
  have he : ∀ k : ℕ, ceilCube n ≤ k ↔ ⌈(n:ℝ)^(1/3:ℝ)⌉₊ ≤ k := by
    intro k
    rw [ceilCube_le,Nat.ceil_le,
      ← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))
        (by positivity : 0 ≤ (k:ℝ)) (by decide : (3:ℕ) ≠ 0),cube]
    norm_cast
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem half_up (a b : ℕ) :
    (a+b+1)/2 = ⌈((a:ℝ)+(b:ℝ))/2⌉₊ := by
  have he : ∀ k : ℕ, (a+b+1)/2 ≤ k ↔ ⌈((a:ℝ)+(b:ℝ))/2⌉₊ ≤ k := by
    intro k
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    norm_cast
    omega
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

/-- Theorem 1 using exactly the real powers and ceiling functions of the PDF. -/
theorem theorem1_real {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let p := ⌈(Fintype.card V : ℝ) ^ (1/3:ℝ)⌉₊
    let r := ⌈((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2⌉₊
    G.chromaticNumber ≤ ↑(r + 6*p^2 : ℕ) ∧ listChromaticNumber G ≤ r + 8*p^2 := by
  simpa only [ceilCube_eq,half_up] using theorem1 G

/-- A common error term independent of the graph except for its order. -/
def overhead (n : ℕ) : ℝ := 1 + 8*(ceilCube n : ℝ)^2

theorem uniform_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticNumber ≤ ↑(listChromaticNumber G) ∧
    (listChromaticNumber G:ℝ) ≤
      ((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2 + overhead (Fintype.card V) := by
  refine ⟨chromatic_le_list G,?_⟩
  have h := (theorem1 G).2
  have hn : 2*listChromaticNumber G ≤ G.maxDegree + G.cliqueNum + 1 +
      16*(ceilCube (Fintype.card V))^2 := by omega
  have hr : 2*(listChromaticNumber G:ℝ) ≤ (G.maxDegree:ℝ) + G.cliqueNum + 1 +
      16*(ceilCube (Fintype.card V):ℝ)^2 := by exact_mod_cast hn
  unfold overhead
  linarith

theorem overhead_bigO :
    overhead =O[atTop] (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨33,eventually_atTop.mpr ⟨1,fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold overhead; positivity),
    abs_of_nonneg (by positivity)]
  have h₁ : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h₂ : (ceilCube n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) := by
    rw [ceilCube_eq]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))]
  have he : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [he]
  unfold overhead
  nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2,
    pow_le_pow_left₀ (by norm_num) h₁ 2]

private theorem overhead_nat (k n : ℕ) (hn : (33*k+1)^3+1 ≤ n) :
    k*(1 + 8*(ceilCube n)^2) ≤ n := by
  have hk : 33*k+1 < ceilCube n := by
    by_contra! h
    have := ceilCube_le.mp h
    omega
  obtain ⟨i,hi⟩ : ∃ i, ceilCube n = i+1 := ⟨ceilCube n - 1,by omega⟩
  have hl : i^3 < n := by
    by_contra! h
    have := ceilCube_le.mpr h
    omega
  have h₁ : 1 ≤ i := by omega
  have h₂ : 33*k ≤ i := by omega
  rw [hi]
  calc
    _ ≤ k * (33*i^2) := Nat.mul_le_mul_left k (by nlinarith)
    _ = (33*k)*i^2 := by ring
    _ ≤ i*i^2 := Nat.mul_le_mul_right _ h₂
    _ = i^3 := by ring
    _ ≤ n := hl.le

theorem overhead_littleO : overhead =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro k
  refine eventually_atTop.mpr ⟨(33*k+1)^3+1,fun n hn => ?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold overhead; positivity),
    abs_of_nonneg (by positivity)]
  unfold overhead
  exact_mod_cast overhead_nat k n hn

universe u

/-- The uniform assertion from the abstract and the paragraph below Theorem 1. -/
theorem corollary :
    ∃ E : ℕ → ℝ, (E =O[atTop] (fun n : ℕ => (n:ℝ)^(2/3:ℝ))) ∧
      (E =o[atTop] (fun n : ℕ => (n:ℝ))) ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.chromaticNumber ≤ ↑(listChromaticNumber G) ∧
        (listChromaticNumber G:ℝ) ≤
          ((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2 + E (Fintype.card V) :=
  ⟨overhead,overhead_bigO,overhead_littleO,fun G => uniform_bound G⟩

end Reed
