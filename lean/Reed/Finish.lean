import Reed.Counting

/-! From partial to total colourings. Both conclusions use the same
greedy lemma, with a common fresh palette or with vertex-specific lists. -/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}


/-- A full graph colouring taking its values in the permitted lists. -/
def Admits (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ g : G.Coloring C, ∀ v, g v ∈ L v

theorem Valid.enlarge {M : V → Finset C} (h : Valid G L f)
    (sub : ∀ v, L v ⊆ M v) : Valid G M f :=
  fun v c hv => ⟨sub v (h v c hv).1,(h v c hv).2⟩

theorem complete_of_no_holes (hf : Valid G L f) (h : (holes f).card = 0) :
    Admits G L := by
  have ht : ∀ v, ∃ c, f v = some c := by
    intro v
    cases he : f v with
    | none =>
      have hp := card_pos.mpr (show (holes f).Nonempty from ⟨v,mem_holes.mpr he⟩)
      omega
    | some c => exact ⟨c,rfl⟩
  choose g hg using ht
  have good : ∀ {v w : V}, G.Adj v w → g v ≠ g w := by
    intro v w e he
    exact (hf v _ (hg v)).2 w e ((hg w).trans (congrArg some he.symm))
  exact ⟨SimpleGraph.Coloring.mk g good, fun v => (hf v _ (hg v)).1⟩

/-- Assign the remaining vertices distinct colours. Every reserve colour
is unused everywhere, even at vertices with different lists. -/
theorem finish {R : V → Finset C} {n : ℕ} (hf : Valid G L f)
    (hn : (holes f).card ≤ n) (sub : ∀ v, R v ⊆ L v)
    (size : ∀ v, n ≤ (R v).card)
    (free : ∀ v, ∀ c ∈ R v, ∀ w, f w ≠ some c) : Admits G L := by
  induction n generalizing f R with
  | zero => exact complete_of_no_holes hf (by omega)
  | succ n ih =>
    by_cases h : (holes f).card = 0
    · exact complete_of_no_holes hf h
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨c,hc⟩ := card_pos.mp (Nat.zero_lt_succ n |>.trans_le (size v))
    have leg : Legal G L f {v} ∅ c := by
      refine ⟨by simp [mem_holes.mp hv],by simp,by simp [sub v hc],by simp,?_⟩
      exact fun _ _ w _ hw => (free v c hc w hw).elim
    apply ih (R := fun w => (R w).erase c) (leg.valid hf)
    · have he := leg.count
      simp only [card_singleton,card_empty] at he
      omega
    · exact fun w => (erase_subset _ _).trans (sub w)
    · intro w
      by_cases hc' : c ∈ R w
      · rw [card_erase_of_mem hc']
        have := size w
        omega
      · rw [erase_eq_of_notMem hc']
        exact Nat.le_of_succ_le (size w)
    · intro u d hd w
      obtain ⟨hne,hmem⟩ := mem_erase.mp hd
      by_cases he : w = v
      · simp [change,he,Ne.symm hne]
      · simpa [change,he] using free u d hmem w

theorem greedy (G : SimpleGraph V) (h : ∀ v, Fintype.card V ≤ (L v).card) :
    Admits G L := by
  apply finish (R := L) (n := Fintype.card V) (f := fun _ => none)
    (by simp [Valid]) (card_le_univ _) (fun _ => Subset.rfl) h
  simp

theorem colorable_of_common {k : ℕ} (h : Admits G (fun _ => range k)) :
    G.Colorable k := by
  obtain ⟨g,hg⟩ := h
  exact (SimpleGraph.colorable_iff_exists_bdd_nat_coloring k).mpr
    ⟨g, fun v => mem_range.mp (hg v)⟩

theorem ordinary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : 0 < p) (hn : Fintype.card V ≤ p^3) :
    G.Colorable (radius G + 6*p^2) := by
  let k := radius G + 4*p^2
  let m := radius G + 6*p^2
  obtain ⟨f,hf,hu⟩ := proposition2 (G := G) (L := fun _ => range k) hp hn
    (by simp [k])
  apply colorable_of_common
  have hfm : Valid G (fun _ => range m) f := by
    apply hf.valid.enlarge
    intro v c hc
    rw [mem_range] at hc ⊢
    unfold k at hc
    unfold m
    omega
  apply finish (R := fun _ => Ico k m) hfm hu.le
  · exact fun _ _ h => mem_range.mpr (mem_Ico.mp h).2
  · intro
    rw [Nat.card_Ico]
    unfold k m
    omega
  · intro v c hc w hw
    exact (Nat.not_lt_of_ge (mem_Ico.mp hc).1) (mem_range.mp (hf.valid w c hw).1)

end Reed
