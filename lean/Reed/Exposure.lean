import Reed.Base

/-! Section 2. The index S of a route records all labels, including its
private starting label. Its length is therefore S.card - 1. -/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}


def incoming (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (R : Finset V) (v : V) : Finset (V ⊕ C) :=
  (R.filter fun u => Arc G L f u v).image (label f)

/-- The nested sets Rᵢ in (3). -/
def reach (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C) (p : ℕ) :
    ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) (holes f) fun _ R =>
    R ∪ univ.filter fun v => 4*p ≤ (incoming G L f R v).card

theorem reach_zero : reach G L f p 0 = holes f := rfl

theorem reach_succ :
    reach G L f p (i+1) = reach G L f p i ∪
      univ.filter fun v => 4*p ≤ (incoming G L f (reach G L f p i) v).card := rfl

theorem reach_step : reach G L f p i ⊆ reach G L f p (i+1) := by
  rw [reach_succ]
  exact subset_union_left

theorem reach_mono {j : ℕ} (h : i ≤ j) : reach G L f p i ⊆ reach G L f p j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans reach_step

inductive Route (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C) :
    V → Finset (V ⊕ C) → Prop
  | start {v} : f v = none → Route G L f v {label f v}
  | step {u v c S} : Route G L f u S → Edge G L f u v c →
      label f v ∉ S → Route G L f v (insert (label f v) S)

theorem Route.last (h : Route G L f v S) : label f v ∈ S := by
  cases h <;> simp

theorem Route.privateLabel (h : Route G L f v S) : ∃ u : V, Sum.inl u ∈ S := by
  induction h with
  | @start v hv => exact ⟨v, by simp [label_blank hv]⟩
  | step _ _ _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u,mem_insert_of_mem hu⟩

/-- Inductive form of Lemma 3. The remaining budget grows at each
backwards step so that the current label may be forbidden. -/
theorem route_avoiding (hv : v ∈ reach G L f p i)
    (hs : F.card + i < 4*p) (hn : label f v ∉ F) :
    ∃ S, Route G L f v S ∧ S.card ≤ i+1 ∧ Disjoint S F := by
  induction i generalizing v F with
  | zero =>
    rw [reach_zero,mem_holes] at hv
    exact ⟨_, .start hv, by simp, by simpa⟩
  | succ i ih =>
    rw [reach_succ,mem_union,mem_filter] at hv
    rcases hv with hv | ⟨_,ht⟩
    · obtain ⟨S,hS,hc,hd⟩ := ih hv (by omega : F.card + i < 4*p) hn
      exact ⟨S,hS,by omega,hd⟩
    let F' := insert (label f v) F
    have hc : F'.card = F.card + 1 := card_insert_of_notMem hn
    have he : ¬incoming G L f (reach G L f p i) v ⊆ F' := by
      intro h
      have := card_le_card h
      omega
    obtain ⟨l,hl,hl'⟩ := not_subset.mp he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨hu,c,e⟩ := mem_filter.mp hu
    obtain ⟨S,hS,hsize,hd⟩ := ih hu (by omega : F'.card + i < 4*p) hl'
    have hv' : label f v ∉ S :=
      fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    refine ⟨_, .step hS e hv', ?_, ?_⟩
    · rw [card_insert_of_notMem hv']
      omega
    · rw [disjoint_insert_left]
      exact ⟨hn, hd.mono_right (subset_insert _ _)⟩

theorem lemma3 (hp : 2 ≤ p) (hv : v ∈ reach G L f p p)
    (hs : F.card ≤ 2*p + 1) (hn : label f v ∉ F) :
    ∃ S, Route G L f v S ∧ S.card ≤ p+1 ∧ Disjoint S F :=
  route_avoiding hv (by omega) hn

/-- The initial labels of changed vertices and the colours newly assigned
are confined to S. In particular all other colour classes are unchanged. -/
structure Frame (f g : Paint V C) (S : Finset (V ⊕ C)) : Prop where
  same : ∀ w, label f w ∉ S → g w = f w
  back : ∀ d : C, Sum.inr d ∉ S → ∀ w, g w = some d → f w = some d

theorem Frame.refl (f : Paint V C) : Frame f f ∅ :=
  ⟨fun _ _ => rfl, fun _ _ _ h => h⟩

theorem Frame.has (h : Frame f g S) (hc : Sum.inr c ∉ S)
    (hv : f v = some c) : g v = some c := by
  rw [h.same v (by rwa [label_color.mpr hv])]
  exact hv

theorem Frame.change {A B : Finset V} (h : Frame f g S) (hst : S ⊆ T)
    (ha : ∀ a ∈ A, label f a ∈ T) (hb : ∀ b ∈ B, label f b ∈ T)
    (hc : Sum.inr c ∈ T) : Frame f (Reed.change g A B c) T := by
  constructor
  · intro w hw
    have a : w ∉ A := fun t => hw (ha _ t)
    have b : w ∉ B := fun t => hw (hb _ t)
    simpa [Reed.change,a,b] using h.same w (fun t => hw (hst t))
  · intro d hd w hw
    by_cases a : w ∈ A
    · have : c = d := by simpa [Reed.change,a] using hw
      exact (hd (this ▸ hc)).elim
    by_cases b : w ∈ B
    · simp [Reed.change,a,b] at hw
    exact h.back d (fun t => hd (hst t)) w (by simpa [Reed.change,a,b] using hw)

/-- Execute a route on top of earlier, disjoint changes. This stronger
form permits the two exposures of Lemma 5 to be run in sequence. -/
theorem Route.run (r : Route G L f v S) (hg : Best G L g) (fr : Frame f g T)
    (hd : Disjoint S T) :
    ∃ q, Best G L q ∧ q v = none ∧ Frame f q (T ∪ S) ∧
      ∀ w, label f w ∉ S → q w = g w := by
  induction r with
  | @start v hv =>
    have hn : label f v ∉ T := by simpa using hd
    refine ⟨g,hg,(fr.same v hn).trans hv,⟨?_,?_⟩, fun _ _ => rfl⟩
    · exact fun w hw => fr.same w (fun h => hw (mem_union_left _ h))
    · exact fun d ht => fr.back d (fun h => ht (mem_union_left _ h))
  | @step u v c S r e hv ih =>
    rw [disjoint_insert_left] at hd
    obtain ⟨q,hq,hu,fq,he⟩ := ih hd.2
    have hcol := label_color.mpr e.col
    have hc : Sum.inr c ∉ T ∪ S := by rw [← hcol]; simp [hd.1,hv]
    have step : Legal G L q {u} {v} c := by
      refine ⟨by simp [hu], by simp [fq.has hc e.col], by simp [e.ok], by simp, ?_⟩
      intro a ha w hw hwc
      rw [mem_singleton] at ha
      subst a
      exact mem_singleton.mpr (e.unique w hw (fq.back _ hc _ hwc))
    refine ⟨_,step.best hq (by simp),step.cleared (mem_singleton_self _),?_,?_⟩
    · apply fq.change (union_subset_union_right (subset_insert _ _))
      · simp [r.last]
      · simp
      · simp [hcol]
    · intro w hw
      simp only [mem_insert,not_or] at hw
      have a : w ≠ u := by rintro rfl; exact hw.2 r.last
      have b : w ≠ v := fun e => hw.1 (congrArg _ e)
      simp [change,a,b,he w hw.2]

theorem Route.expose (r : Route G L f v S) (hf : Best G L f) :
    ∃ q, Best G L q ∧ q v = none ∧ Frame f q S := by
  obtain ⟨q,hq,hv,fr,_⟩ := r.run hf (.refl f) (by simp)
  exact ⟨q,hq,hv,by simpa using fr⟩

end Reed
