import Reed.Finish
import Reed.Reserve

/-!
Theorem 1, for finite nonempty simple graphs. The scalar list chromatic
number is a minimum over all list assignments (with arbitrary small colour
types). The direct list-colouring theorem works in any colour universe.
-/
noncomputable section
open Finset
open scoped Classical
namespace Reed

variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {L : V → Finset C} {p : ℕ}

/-- Uniform finite-list version, including lists larger than the bound. -/
theorem list_bound [DecidableRel G.Adj] (hp : 0 < p) (hn : Fintype.card V ≤ p^3)
    (hk : ∀ v, radius G + 8*p^2 ≤ (L v).card) : Admits G L := by
  by_cases h : p ≤ 8
  · apply greedy
    intro v
    have hsmall : p^3 ≤ 8*p^2 := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h
    exact hn.trans (hsmall.trans ((Nat.le_add_left _ _).trans (hk v)))
  let K := radius G + 8*p^2
  choose M sub size using fun v => exists_subset_card_eq (hk v)
  have size' : ∀ v, (M v).card = K := size
  obtain ⟨R,hR⟩ := Reserve.split_lists (p := p) (by omega) hn
    (by unfold K; omega : 3*p^2 ≤ K) size'
  let A := fun v => M v \ R
  have hA : ∀ v, radius G + 4*p^2 ≤ (A v).card := by
    intro v
    have he := card_sdiff_add_card_inter (M v) R
    rw [inter_comm,size v] at he
    have := (hR v).2
    unfold A
    omega
  obtain ⟨f,hf,hu⟩ := proposition2 hp hn hA
  have hsub : ∀ v, A v ⊆ L v := fun v => sdiff_subset.trans (sub v)
  apply finish (R := fun v => R ∩ M v) (hf.valid.enlarge hsub) hu.le
    (fun v => inter_subset_right.trans (sub v)) (fun v => (hR v).1)
  intro v c hc w he
  exact (mem_sdiff.mp (hf.valid w c he).1).2 (mem_inter.mp hc).1

/-- k-choosability. No common palette size, overlap or local condition is
imposed beyond the lower bound on every list size. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : V → Finset C), (∀ v, k ≤ (L v).card) → Admits G L

theorem exists_choosable (G : SimpleGraph V) : ∃ k, Choosable G k :=
  ⟨Fintype.card V, fun _ _ h => greedy G h⟩

def listChromaticNumber (G : SimpleGraph V) : ℕ :=
  Nat.find (exists_choosable G)

theorem choosable_min (G : SimpleGraph V) : Choosable G (listChromaticNumber G) :=
  Nat.find_spec (exists_choosable G)

theorem Choosable.bound {k : ℕ} (h : Choosable G k) : listChromaticNumber G ≤ k :=
  Nat.find_min' (exists_choosable G) h

theorem chromatic_le_list (G : SimpleGraph V) :
    G.chromaticNumber ≤ ↑(listChromaticNumber G) :=
  (colorable_of_common (choosable_min G ℕ (fun _ => range (listChromaticNumber G))
    (by simp))).chromaticNumber_le

theorem cube_exists (n : ℕ) : ∃ t : ℕ, n ≤ t^3 :=
  ⟨n,Nat.le_self_pow (by decide) n⟩

/-- Exact integer ceiling of the real cube root. -/
def ceilCube (n : ℕ) : ℕ := Nat.find (cube_exists n)

theorem le_ceilCube_pow (n : ℕ) : n ≤ (ceilCube n)^3 := Nat.find_spec (cube_exists n)

theorem ceilCube_le {n k : ℕ} : ceilCube n ≤ k ↔ n ≤ k^3 :=
  ⟨fun h => (le_ceilCube_pow n).trans (Nat.pow_le_pow_left h _),
    fun h => Nat.find_min' (cube_exists n) h⟩

theorem ceilCube_pos {n : ℕ} (h : 0 < n) : 0 < ceilCube n := by
  by_contra! e
  have := ceilCube_le.mp e
  simp at this
  omega

variable [Nonempty V]

theorem theorem1_lists [DecidableRel G.Adj]
    (hk : ∀ v, radius G + 8*(ceilCube (Fintype.card V))^2 ≤ (L v).card) :
    Admits G L :=
  list_bound (ceilCube_pos Fintype.card_pos) (le_ceilCube_pow _) hk

/-- The explicit bounds in Theorem 1. The ordinary chromatic number is
Mathlib's extended natural number. All rounding is integer-exact. -/
theorem theorem1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    let p := ceilCube (Fintype.card V)
    let r := (G.maxDegree + G.cliqueNum + 1) / 2
    G.chromaticNumber ≤ ↑(r + 6*p^2 : ℕ) ∧ listChromaticNumber G ≤ r + 8*p^2 := by
  exact ⟨(ordinary G (ceilCube_pos Fintype.card_pos)
    (le_ceilCube_pow _)).chromaticNumber_le,
    Choosable.bound (G := G) (fun _ _ h => theorem1_lists (G := G) h)⟩

end Reed
