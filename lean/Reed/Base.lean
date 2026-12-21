import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
A vertex carries either one permitted colour or no colour. The key local
operation replaces a subset B of one colour class by an independent set A.
This handles single transfers, double transfers and the first collision.
-/
noncomputable section
open Finset
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

abbrev Paint (V C : Type*) := V → Option C

def Valid (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C) : Prop :=
  ∀ v c, f v = some c → c ∈ L v ∧ ∀ w, G.Adj v w → f w ≠ some c

def holes (f : Paint V C) : Finset V := univ.filter fun v => f v = none

@[simp] theorem mem_holes {f : Paint V C} {v : V} : v ∈ holes f ↔ f v = none := by
  simp [holes]

structure Best (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C) : Prop where
  valid : Valid G L f
  min : ∀ g, Valid G L g → (holes f).card ≤ (holes g).card

theorem exists_best (G : SimpleGraph V) (L : V → Finset C) :
    ∃ f, Best G L f := by
  classical
  have h : ∃ n : ℕ, ∃ f, Valid G L f ∧ (holes f).card = n :=
    ⟨_, fun _ => none, by simp [Valid], rfl⟩
  obtain ⟨f, hf, he⟩ := Nat.find_spec h
  refine ⟨f, hf, fun g hg => ?_⟩
  rw [he]
  exact Nat.find_min' h ⟨g, hg, rfl⟩

def label (f : Paint V C) (v : V) : V ⊕ C :=
  match f v with
  | none => .inl v
  | some c => .inr c

@[simp] theorem label_color {f : Paint V C} {v : V} {c : C} :
    label f v = .inr c ↔ f v = some c := by
  unfold label
  cases f v <;> simp

theorem label_blank {f : Paint V C} {v : V} (h : f v = none) :
    label f v = .inl v := by simp [label,h]

variable {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {A B : Finset V} {c : C} {u v : V}

/-- (2), including the colour of the arc. -/
structure Edge (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (u v : V) (c : C) : Prop where
  col : f v = some c
  ok : c ∈ L u
  adj : G.Adj u v
  unique : ∀ w, G.Adj u w → f w = some c → w = v

def Arc (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (u v : V) : Prop := ∃ c, Edge G L f u v c

theorem arc_inj {w : V} (a : Arc G L f u v) (b : Arc G L f u w)
    (e : label f v = label f w) : v = w := by
  obtain ⟨c,a⟩ := a
  obtain ⟨d,b⟩ := b
  exact b.unique _ a.adj (label_color.mp (e.trans (label_color.mpr b.col)))

def change (g : Paint V C) (A B : Finset V) (c : C) : Paint V C :=
  fun w => if w ∈ A then some c else if w ∈ B then none else g w

structure Legal (G : SimpleGraph V) (L : V → Finset C) (g : Paint V C)
    (A B : Finset V) (c : C) : Prop where
  free : ∀ v ∈ A, g v = none
  full : ∀ v ∈ B, g v = some c
  ok : ∀ v ∈ A, c ∈ L v
  indep : ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w
  unique : ∀ v ∈ A, ∀ w, G.Adj v w → g w = some c → w ∈ B

namespace Legal

theorem apart (h : Legal G L g A B c) (hb : v ∈ B) : v ∉ A := by
  intro ha
  have e := (h.free v ha).symm.trans (h.full v hb)
  contradiction

theorem cleared (h : Legal G L g A B c) (hb : v ∈ B) :
    change g A B c v = none := by simp [change,h.apart hb,hb]

theorem valid (h : Legal G L g A B c) (hg : Valid G L g) :
    Valid G L (change g A B c) := by
  have casesC : ∀ w d, change g A B c w = some d →
      (w ∈ A ∧ c = d) ∨ (w ∉ B ∧ g w = some d) := by
    intro w d hw
    by_cases ha : w ∈ A
    · exact .inl ⟨ha, by simpa [change,ha] using hw⟩
    · by_cases hb : w ∈ B
      · simp [change,ha,hb] at hw
      · exact .inr ⟨hb, by simpa [change,ha,hb] using hw⟩
  intro v d hv
  rcases casesC v d hv with ⟨ha,rfl⟩ | ⟨hb,hv'⟩
  · refine ⟨h.ok v ha, fun w e hw => ?_⟩
    rcases casesC w _ hw with ⟨hw',_⟩ | ⟨hw',he⟩
    · exact h.indep v ha w hw' e
    · exact hw' (h.unique v ha w e he)
  · refine ⟨(hg v d hv').1, fun w e hw => ?_⟩
    rcases casesC w d hw with ⟨ha,rfl⟩ | ⟨_,he⟩
    · exact hb (h.unique w ha v e.symm hv')
    · exact (hg v d hv').2 w e he

theorem count (h : Legal G L g A B c) :
    (holes (change g A B c)).card + A.card = (holes g).card + B.card := by
  have d₁ : Disjoint (holes (change g A B c)) A := by
    rw [disjoint_left]
    intro w hw ha
    simp [change,ha] at hw
  have d₂ : Disjoint (holes g) B := by
    rw [disjoint_left]
    intro w hw hb
    simp [h.full w hb] at hw
  rw [← card_union_of_disjoint d₁, ← card_union_of_disjoint d₂]
  congr 1
  ext w
  by_cases ha : w ∈ A
  · simp [ha,h.free w ha]
  · by_cases hb : w ∈ B <;> simp [change,ha,hb]

theorem bound (h : Legal G L g A B c) (hg : Best G L g) : A.card ≤ B.card := by
  have := hg.min _ (h.valid hg.valid)
  have := h.count
  omega

theorem best (h : Legal G L g A B c) (hg : Best G L g) (he : A.card = B.card) :
    Best G L (change g A B c) := by
  refine ⟨h.valid hg.valid, fun q hq => ?_⟩
  have := hg.min q hq
  have := h.count
  omega

end Legal

theorem uncovered (hg : Best G L g) (hv : g v = none) (hc : c ∈ L v) :
    ∃ w, G.Adj v w ∧ g w = some c := by
  by_contra no
  have h : Legal G L g {v} ∅ c := by
    refine ⟨by simp [hv], by simp, by simp [hc], by simp, ?_⟩
    intro a ha w e he
    simp only [mem_singleton] at ha
    subst a
    exact (no ⟨w,e,he⟩).elim
  simpa using h.bound hg

end Reed
