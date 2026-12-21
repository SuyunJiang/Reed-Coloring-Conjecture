import Reed.Exposure

/-! Section 4. A word specifies colours and a terminal vertex. The two
witnesses in the collision argument need not visit the same intermediate
vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}

variable {x y z : V} {cs : List C}

inductive Rainbow (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (Q : Finset V) : V → V → List C → Prop
  | nil {x} : x ∈ Q → Rainbow G L f Q x x []
  | cons {y v x c cs} : y ∈ Q → Edge G L f y v c →
      (∀ d ∈ c :: cs, f y ≠ some d) →
      Rainbow G L f Q v x cs → Rainbow G L f Q y x (c :: cs)

theorem Rainbow.first (r : Rainbow G L f Q y x cs) : y ∈ Q := by
  cases r <;> assumption

theorem Rainbow.fresh (r : Rainbow G L f Q y x cs) :
    ∀ d ∈ cs, f y ≠ some d := by
  cases r with
  | nil => simp
  | cons _ _ h _ => exact h

/-- Advance two holes through the same colour word until they coalesce.
When they do, formula (5) would replace one vertex by two, contradicting
optimality. We stop at the first collision by recursion. -/
theorem collision (hf : Valid G L f) (a : Rainbow G L f Q y x cs)
    (b : Rainbow G L f Q z x cs) (hne : y ≠ z) (hna : ¬ G.Adj y z)
    (hg : Best G L g) (hy : g y = none) (hz : g z = none) (fr : Frame f g T)
    (ty : label f y ∈ T) (tz : label f z ∈ T)
    (fresh : ∀ d ∈ cs, Sum.inr d ∉ T) : False := by
  induction cs generalizing y z g T with
  | nil => cases a; cases b; exact hne rfl
  | cons c cs ih =>
    cases a with
    | @cons _ u _ _ _ _ ea _ ra =>
      cases b with
      | @cons _ v _ _ _ _ eb _ rb =>
        have hc := fresh c (List.mem_cons_self ..)
        have step : Legal G L g {y,z} {u,v} c := by
          refine ⟨by simp [hy,hz], by simp [fr.has hc ea.col,fr.has hc eb.col],
            by simp [ea.ok,eb.ok], ?_, ?_⟩
          · have hzy : ¬ G.Adj z y := fun h => hna h.symm
            simp [hna,hzy]
          · intro i hi j hj hjc
            have he := fr.back c hc j hjc
            simp only [mem_insert,mem_singleton] at hi ⊢
            rcases hi with rfl|rfl
            · exact Or.inl (ea.unique _ hj he)
            · exact Or.inr (eb.unique _ hj he)
        have huv : u ≠ v := by
          intro e
          have := step.bound hg
          rw [card_pair hne,e] at this
          simp at this
        have hna' : ¬ G.Adj u v := fun h => (hf _ _ ea.col).2 _ h eb.col
        have heq : ({y,z} : Finset V).card = ({u,v} : Finset V).card := by
          rw [card_pair hne,card_pair huv]
        have hu := label_color.mpr ea.col
        have hv := label_color.mpr eb.col
        have fr' : Frame f (change g {y,z} {u,v} c) (insert (.inr c) T) := by
          apply fr.change (subset_insert _ _)
          · simp [ty,tz]
          · simp [ea.col,eb.col]
          · simp
        refine ih ra rb huv hna' (step.best hg heq) (step.cleared (by simp))
          (step.cleared (by simp)) fr' (by simp [hu]) (by simp [hv]) ?_
        intro d hd
        have hdc : d ≠ c := by rintro rfl; exact ra.fresh _ hd ea.col
        simp [hdc,fresh _ (List.mem_cons_of_mem _ hd)]

/-- Lemma 5, adjacency part. The first exposure avoids z as well as the
word. The second avoids the entire first route and the word. -/
theorem lemma5_adj (hf : Best G L f) (hp : 2 ≤ p) (hQ : Q ⊆ reach G L f p p)
    (hl : cs.length ≤ p) (a : Rainbow G L f Q y x cs)
    (b : Rainbow G L f Q z x cs) (hne : label f y ≠ label f z) : G.Adj y z := by
  by_contra hn
  let W : Finset (V ⊕ C) := cs.toFinset.image Sum.inr
  have hw : W.card ≤ p := card_image_le.trans ((List.toFinset_card_le cs).trans hl)
  have hy : label f y ∉ W := by
    intro h
    obtain ⟨d,hd,e⟩ := mem_image.mp h
    exact a.fresh d (List.mem_toFinset.mp hd) (label_color.mp e.symm)
  have hz : label f z ∉ W := by
    intro h
    obtain ⟨d,hd,e⟩ := mem_image.mp h
    exact b.fresh d (List.mem_toFinset.mp hd) (label_color.mp e.symm)
  have h₁ := card_insert_le (label f z) W
  obtain ⟨S,r,hs,ds⟩ := lemma3 (F := insert (label f z) W) hp (hQ a.first)
    (by omega) (by simp [hne,hy])
  rw [disjoint_insert_right] at ds
  have h₂ := card_union_le S W
  obtain ⟨T,t,_,dt⟩ := lemma3 (F := S ∪ W) hp (hQ b.first)
    (by omega) (by simp [ds.1,hz])
  rw [disjoint_union_right] at dt
  obtain ⟨g,hg,gy,fg⟩ := r.expose hf
  obtain ⟨q,hq,qz,fq,eq⟩ := t.run hg fg dt.1
  have qy := (eq y (disjoint_right.mp dt.1 r.last)).trans gy
  apply collision hf.valid a b (fun h => hne (congrArg _ h)) hn hq qy qz fq
    (mem_union_left _ r.last) (mem_union_right _ t.last)
  intro d hd
  have hd' : Sum.inr d ∈ W := mem_image_of_mem _ (List.mem_toFinset.mpr hd)
  exact disjoint_right.mp (disjoint_union_left.mpr ⟨ds.2,dt.2⟩) hd'

/-- All possible initial labels of a rainbow suffix ending at x. -/
def predLabels (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (Q : Finset V) (x : V) (cs : List C) : Finset (V ⊕ C) :=
  (Q.filter fun y => Rainbow G L f Q y x cs).image (label f)

theorem lemma5 (hf : Best G L f) (hp : 2 ≤ p) (hQ : Q ⊆ reach G L f p p)
    (hl : cs.length ≤ p) : (predLabels G L f Q x cs).card ≤ G.cliqueNum := by
  let R := Q.filter fun y => Rainbow G L f Q y x cs
  have hs : Set.SurjOn (label f) (↑R) ↑(predLabels G L f Q x cs) := by
    unfold predLabels
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hc : G.IsClique (↑A) := by
    intro y hy z hz hne
    exact lemma5_adj hf hp hQ hl (mem_filter.mp (ha hy)).2 (mem_filter.mp (ha hz)).2
      (fun e => hne (hi hy hz e))
  rw [← he,card_image_of_injOn hi]
  exact hc.card_le_cliqueNum

end Reed
