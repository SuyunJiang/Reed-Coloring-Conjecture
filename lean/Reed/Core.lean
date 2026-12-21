import Reed.Degree

/-! Section 3. A small layer and a double count of pairs (label, target)
give the large minimum outdegree inside Q. -/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}


theorem small_layer (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (hp : 2 ≤ p) (hn : Fintype.card V ≤ p^3) :
    ∃ i < p, (reach G L f p (i+1) \ reach G L f p i).card ≤ p^2 := by
  by_contra! h
  have grow : ∀ j ≤ p, j * (p^2+1) ≤ (reach G L f p j).card := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega)
      have := h j hj
      have := card_sdiff_add_card_eq_card
        (show reach G L f p j ⊆ reach G L f p (j+1) from reach_step)
      rw [Nat.succ_mul]
      omega
  have he := (grow p le_rfl).trans ((card_le_univ _).trans hn)
  nlinarith

def escape (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (p i : ℕ) (l : V ⊕ C) : Finset V :=
  univ.filter fun x => x ∉ reach G L f p (i+1) ∧
    l ∈ incoming G L f (reach G L f p i) x

def bad (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (p i : ℕ) : Finset (V ⊕ C) :=
  ((reach G L f p i).image (label f)).filter fun l =>
    2*p^2 < (escape G L f p i l).card

theorem escape_bound (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (p i : ℕ) (B : Finset (V ⊕ C)) :
    (∑ l ∈ B, (escape G L f p i l).card) ≤ Fintype.card V * (4*p) := by
  let R := reach G L f p i
  let R' := reach G L f p (i+1)
  unfold escape
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans (b := ∑ _x : V, 4*p) _ (by simp)
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  by_cases hx : x ∈ R'
  · simp [show x ∈ reach G L f p (i+1) from hx]
  · have hsmall : (incoming G L f R x).card < 4*p := by
      by_contra! hc
      apply hx
      rw [show R' = reach G L f p (i+1) from rfl, reach_succ]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
    exact (card_le_card fun _ h => (mem_filter.mp h).2.2).trans hsmall.le

theorem few_bad (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (i : ℕ) (hp : 2 ≤ p) (hn : Fintype.card V ≤ p^3) :
    (bad G L f p i).card < 2*p^2 := by
  let B := bad G L f p i
  by_contra! h
  have hb : 2*p^2 ≤ B.card := h
  have hpos : 0 < 2*p^2 := by
    have : 0 < p := by omega
    positivity
  have he : (∑ _l ∈ B, 2*p^2) < ∑ l ∈ B, (escape G L f p i l).card := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (hpos.trans_le hb))
    exact fun l hl => (mem_filter.mp hl).2
  rw [sum_const, smul_eq_mul] at he
  have hh := he.trans_le ((escape_bound G L f p i B).trans (Nat.mul_le_mul_right _ hn))
  have heq : p^3 * (4*p) = (2*p^2)*(2*p^2) := by ring
  rw [heq] at hh
  exact (Nat.not_lt_of_le (Nat.mul_le_mul_right _ hb)) hh

/-- At most one outneighbour per discarded label. -/
theorem loss_labels (B : Finset (V ⊕ C)) :
    ((out G L f Q v).filter fun w => label f w ∈ B).card ≤ B.card := by
  apply card_le_card_of_injOn (label f) (fun _ h => (mem_filter.mp h).2)
  exact fun _ ha _ hb => out_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1

theorem lemma4 [DecidableRel G.Adj] (hf : Best G L f)
    (hp : 2 ≤ p) (hn : Fintype.card V ≤ p^3) (hu : 2*p^2 ≤ (holes f).card)
    (hk : ∀ v, radius G + 4*p^2 ≤ (L v).card) :
    ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ reach G L f p p ∧
      ∀ v ∈ Q, G.cliqueNum + 3*p^2 ≤ (out G L f Q v).card + 2*p := by
  obtain ⟨i,hi,hgap⟩ := small_layer G L f hp hn
  let R := reach G L f p i
  let R' := reach G L f p (i+1)
  let B := bad G L f p i
  let Q := R.filter fun u => label f u ∉ B
  have hb : B.card < 2*p^2 := few_bad G L f i hp hn
  have sub : Q ⊆ reach G L f p p := (filter_subset _ R).trans (reach_mono hi.le)
  have hne : Q.Nonempty := by
    by_contra hh
    have hsmall : (holes f).card ≤ B.card := by
      apply card_le_card_of_injOn (label f)
      · intro w hw
        by_contra h
        have hs : holes f ⊆ R := reach_mono (Nat.zero_le i)
        exact hh ⟨w,mem_filter.mpr ⟨hs hw,h⟩⟩
      · intro a ha b hb he
        rwa [label_blank (mem_holes.mp ha),label_blank (mem_holes.mp hb),
          Sum.inl.injEq] at he
    omega
  refine ⟨Q,hne,sub,?_⟩
  intro v hv
  obtain ⟨vr,vb⟩ := mem_filter.mp hv
  let E := escape G L f p i (label f v)
  let D := out G L f univ v
  let M := D.filter fun w => label f w ∈ B
  have he : E.card ≤ 2*p^2 := by
    by_contra! h
    exact vb (mem_filter.mpr ⟨mem_image_of_mem _ vr,h⟩)
  have hm : M.card ≤ B.card := loss_labels B
  have hsub : D ⊆ ((out G L f Q v ∪ E) ∪ (R' \ R)) ∪ M := by
    intro w hw
    have a := (mem_filter.mp hw).2
    by_cases hr' : w ∈ R'
    · by_cases hr : w ∈ R
      · by_cases h : label f w ∈ B
        · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,h⟩,a⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hr',hr⟩))
    · have hw' : w ∈ E := mem_filter.mpr ⟨mem_univ _,hr',
        mem_image_of_mem _ (mem_filter.mpr ⟨vr,a⟩)⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw'))
  have hdeg : G.cliqueNum + 8*p^2 ≤ D.card + 2*p := degree_bound hf hp (sub hv) (hk v)
  have hgap' : (R' \ R).card ≤ p^2 := hgap
  have ht := (card_le_card hsub).trans (card_union_le _ _)
  have ht' := card_union_le (out G L f Q v ∪ E) (R' \ R)
  have ht'' := card_union_le (out G L f Q v) E
  omega

end Reed
