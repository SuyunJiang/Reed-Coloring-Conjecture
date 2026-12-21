import Reed.Exposure

/-! Section 3. Counting the colours with multiplicity one. -/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}

variable [DecidableRel G.Adj]

def radius (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.maxDegree + G.cliqueNum + 1) / 2

def out (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C)
    (Q : Finset V) (v : V) : Finset V := Q.filter fun w => Arc G L f v w

theorem out_inj : Set.InjOn (label f) ↑(out G L f Q v) :=
  fun _ ha _ hb => arc_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2

def neighboursOf (G : SimpleGraph V) [DecidableRel G.Adj] (f : Paint V C)
    (v : V) (c : C) := (G.neighborFinset v).filter fun w => f w = some c

def seen (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : Paint V C) (v : V) :=
  (L v).filter fun c => (neighboursOf G f v c).Nonempty

theorem many_seen (hf : Best G L f) (hp : 2 ≤ p) (hv : v ∈ reach G L f p p) :
    (L v).card ≤ (seen G L f v).card + p := by
  obtain ⟨S,r,hs,_⟩ := lemma3 (F := ∅) hp hv (by simp) (by simp)
  obtain ⟨u,hu⟩ := r.privateLabel
  obtain ⟨g,hg,gv,fr⟩ := r.expose hf
  have hmiss : (L v \ seen G L f v).card ≤ (S.erase (.inl u)).card := by
    apply card_le_card_of_injOn Sum.inr _ (Sum.inr_injective.injOn)
    intro c hc
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    apply mem_erase.mpr
    refine ⟨by simp, ?_⟩
    by_contra h
    obtain ⟨w,hadj,hw⟩ := uncovered hg gv hc
    exact hn (mem_filter.mpr ⟨hc,w,mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj,fr.back _ h _ hw⟩⟩)
  rw [card_erase_of_mem hu] at hmiss
  have hsub : seen G L f v ⊆ L v := filter_subset _ _
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem count_seen (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : Paint V C) (v : V) :
    2 * (seen G L f v).card ≤ G.maxDegree + (out G L f univ v).card := by
  let X := seen G L f v
  let N := neighboursOf G f v
  let A := X.filter fun c => (N c).card = 1
  have hdis : (↑X : Set C).PairwiseDisjoint N := by
    intro c _ d _ hne
    rw [Function.onFun, disjoint_left]
    intro w hc hd
    exact hne (Option.some.inj ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2))
  have hsum : (∑ c ∈ X, (N c).card) ≤ G.maxDegree := by
    rw [← card_biUnion hdis]
    apply le_trans _ (G.degree_le_maxDegree v)
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hc).1
  have hsingle : A.card ≤ (out G L f univ v).card := by
    apply le_trans _ (card_image_le (f := label f))
    apply card_le_card_of_injOn Sum.inr _ (Sum.inr_injective.injOn)
    intro c hc
    obtain ⟨hx,he⟩ := mem_filter.mp hc
    obtain ⟨w,hw⟩ := card_eq_one.mp he
    have hw' : w ∈ N c := by simp [hw]
    obtain ⟨hadj,hcol⟩ := mem_filter.mp hw'
    have e : Edge G L f v w c := by
      refine ⟨hcol,(mem_filter.mp hx).1,(G.mem_neighborFinset _ _).mp hadj,?_⟩
      intro z hz hzc
      have hz' : z ∈ N c := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz,hzc⟩
      simpa [hw] using hz'
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,c,e⟩,label_color.mpr hcol⟩
  have hcount : 2 * X.card ≤ (∑ c ∈ X, (N c).card) + A.card := by
    have ht : (∑ _c ∈ X, (2 : ℕ)) ≤
        ∑ c ∈ X, ((N c).card + if (N c).card = 1 then 1 else 0) := by
      apply sum_le_sum
      intro c hc
      have hn : 0 < (N c).card := card_pos.mpr (mem_filter.mp hc).2
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at ht
    simpa [A,mul_comm] using ht
  exact hcount.trans (Nat.add_le_add hsum hsingle)

/-- Formula (4), written without truncated subtraction. -/
theorem degree_bound (hf : Best G L f) (hp : 2 ≤ p) (hv : v ∈ reach G L f p p)
    (hk : radius G + 4*p^2 ≤ (L v).card) :
    G.cliqueNum + 8*p^2 ≤ (out G L f univ v).card + 2*p := by
  have := many_seen hf hp hv
  have := count_seen G L f v
  unfold radius at hk
  omega

end Reed
