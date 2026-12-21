import Reed

/-!
# The path statements in Sections 2 to 4

The original development uses inductive predicates. Here we extract actual
lists of vertices for Lemma 3, and characterize the witnesses in Lemma 5
in both directions. List.IsChain checks successive directed arcs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Reed

variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}
  {f : Paint V C} {x y : V}

/-- Equation (2) using the open neighborhood and the original color class. -/
theorem arc_iff_neighborhood :
    Arc G L f y x ↔ ∃ c, f x = some c ∧ c ∈ L y ∧
      G.neighborSet y ∩ {z | f z = some c} = {x} := by
  constructor
  · rintro ⟨c, e⟩
    refine ⟨c, e.col, e.ok, ?_⟩
    ext z
    exact ⟨fun h => e.unique z h.1 h.2, fun h => by
      change z = x at h
      subst z
      exact ⟨e.adj, e.col⟩⟩
  · rintro ⟨c, hx, hc, h⟩
    have hm : x ∈ G.neighborSet y ∩ {z | f z = some c} := by rw [h]; simp
    refine ⟨c, hx, hc, hm.1, ?_⟩
    intro z hz hzc
    have hz' : z ∈ G.neighborSet y ∩ {w | f w = some c} := ⟨hz, hzc⟩
    rwa [h, Set.mem_singleton_iff] at hz'

section Routes
variable [DecidableEq V] [DecidableEq C] {S F : Finset (V ⊕ C)}

/-- A route really gives a path. Its set of distinct labels is exactly S. -/
theorem Route.as_path (r : Route G L f x S) :
    ∃ (a : V) (xs : List V), f a = none ∧ (a :: xs).getLast? = some x ∧
      (a :: xs).IsChain (Arc G L f) ∧ ((a :: xs).map (label f)).Nodup ∧
      ((a :: xs).map (label f)).toFinset = S := by
  induction r with
  | @start v hv => exact ⟨v, [], hv, rfl, by simp, by simp, by simp⟩
  | @step u v c S _ e fresh ih =>
    obtain ⟨a, xs, ha, last, chain, nd, labels⟩ := ih
    refine ⟨a, xs ++ [v], ha, ?_, ?_, ?_, ?_⟩
    · exact List.getLast?_concat (l := a :: xs)
    · apply chain.append (List.isChain_singleton v)
      simp only [last, List.head?_cons, Option.mem_def, Option.some.injEq]
      rintro _ rfl _ rfl
      exact ⟨c,e⟩
    · change (((a :: xs) ++ [v]).map (label f)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨nd, by simp, ?_⟩
      intro d hd b hb he
      have h : d = label f v := he.trans (by simpa using hb)
      apply fresh
      rw [← labels, ← h]
      exact List.mem_toFinset.mpr hd
    · change (((a :: xs) ++ [v]).map (label f)).toFinset = _
      rw [List.map_append, List.toFinset_append, labels]
      simp

/-- Lemma 3 with a start vertex, a list of successive vertices, the
edge count, and avoidance of every label in F explicitly visible. -/
theorem lemma3_path [Fintype V] {p : ℕ} (hp : 2 ≤ p)
    (hx : x ∈ reach G L f p p) (hs : F.card ≤ 2*p+1) (hn : label f x ∉ F) :
    ∃ (a : V) (xs : List V), f a = none ∧ (a :: xs).getLast? = some x ∧
      (a :: xs).IsChain (Arc G L f) ∧ ((a :: xs).map (label f)).Nodup ∧
      xs.length ≤ p ∧ ∀ z ∈ a :: xs, label f z ∉ F := by
  obtain ⟨S, r, size, dis⟩ := lemma3 hp hx hs hn
  obtain ⟨a, xs, ha, last, chain, nd, labels⟩ := r.as_path
  refine ⟨a, xs, ha, last, chain, nd, ?_, ?_⟩
  · rw [← labels, List.toFinset_card_of_nodup nd, List.length_map, List.length_cons] at size
    omega
  · intro z hz
    apply disjoint_left.mp dis
    rw [← labels, List.mem_toFinset]
    exact List.mem_map_of_mem hz

end Routes

/-- A predecessor witness is exactly a rainbow path in Q with the specified
endpoint and color sequence. Each witness has its own intermediate vertices. -/
theorem rainbow_iff_path {Q : Finset V} {cs : List C} :
    Rainbow G L f Q y x cs ↔
      ∃ xs : List V, (y :: xs).getLast? = some x ∧
        (∀ z ∈ y :: xs, z ∈ Q) ∧ (y :: xs).IsChain (Arc G L f) ∧
        xs.map (label f) = cs.map Sum.inr ∧ ((y :: xs).map (label f)).Nodup := by
  have toColor {z : V} {c : C} : label f z = Sum.inr c ↔ f z = some c := by
    unfold label
    cases f z <;> simp
  constructor
  · intro h
    induction h with
    | nil hx => exact ⟨[], rfl, by simpa, by simp, rfl, by simp⟩
    | @cons y v x c cs hy e fresh _ ih =>
      obtain ⟨xs, last, inside, chain, word, nd⟩ := ih
      have hw : (v :: xs).map (label f) = (c :: cs).map Sum.inr := by
        rw [List.map_cons, word, toColor.mpr e.col, List.map_cons]
      refine ⟨v :: xs, by rwa [List.getLast?_cons_cons], ?_,
        List.isChain_cons_cons.mpr ⟨⟨c,e⟩, chain⟩, hw, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact inside z hz
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, nd⟩
        rw [hw]
        intro hm
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        exact fresh d hd (toColor.mp he.symm)
  · rintro ⟨xs, last, inside, chain, word, nd⟩
    induction xs generalizing y cs with
    | nil =>
      cases cs with
      | nil =>
        have he : y = x := by simpa using last
        subst y
        exact .nil (inside x (by simp))
      | cons c cs => simp at word
    | cons v xs ih =>
      cases cs with
      | nil => simp at word
      | cons c cs =>
        have word' := word
        simp only [List.map_cons, List.cons.injEq] at word
        rw [List.getLast?_cons_cons] at last
        rw [List.map_cons, List.nodup_cons] at nd
        obtain ⟨⟨d, e⟩, tail⟩ := List.isChain_cons_cons.mp chain
        have hd : d = c := Option.some.inj (e.col.symm.trans (toColor.mp word.1))
        subst d
        refine .cons (inside y (by simp)) e ?_
          (ih last (fun z hz => inside z (List.mem_cons_of_mem _ hz)) tail word.2 nd.2)
        intro b hb he
        apply nd.1
        rw [word', toColor.mpr he]
        exact List.mem_map_of_mem hb

section Counts
variable [Fintype V] [DecidableEq V] [DecidableEq C]
  {v : V} {p : ℕ} {Q : Finset V}

/-- An outneighbor is in bijection with a permitted color seen exactly
once in the open neighborhood. This checks the equality in (4). -/
theorem singleton_count [DecidableRel G.Adj] :
    (out G L f univ v).card =
      ((L v).filter fun c => (neighboursOf G f v c).card = 1).card := by
  let A := (L v).filter fun c => (neighboursOf G f v c).card = 1
  have eq : (out G L f univ v).image (label f) =
      A.image (Sum.inr : C → V ⊕ C) := by
    ext l
    constructor
    · intro h
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨c, e⟩ := (mem_filter.mp hw).2
      refine mem_image.mpr ⟨c, mem_filter.mpr ⟨e.ok, card_eq_one.mpr ⟨w,?_⟩⟩,
        (label_color.mpr e.col).symm⟩
      ext z
      rw [neighboursOf, mem_filter, G.mem_neighborFinset, mem_singleton]
      exact ⟨fun h => e.unique z h.1 h.2, by rintro rfl; exact ⟨e.adj, e.col⟩⟩
    · intro h
      obtain ⟨c, hc, rfl⟩ := mem_image.mp h
      obtain ⟨ok, one⟩ := mem_filter.mp hc
      obtain ⟨w, hw⟩ := card_eq_one.mp one
      have hm : w ∈ neighboursOf G f v c := by rw [hw]; simp
      rw [neighboursOf, mem_filter, G.mem_neighborFinset] at hm
      refine mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, c, hm.2, ok, hm.1, ?_⟩,
        label_color.mpr hm.2⟩
      intro z hz hzc
      have hz' : z ∈ neighboursOf G f v c :=
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz,hzc⟩
      rwa [hw, mem_singleton] at hz'
  rw [← card_image_of_injOn (out_inj (G := G) (L := L) (f := f) (Q := univ) (v := v)),
    eq, card_image_of_injective _ Sum.inr_injective]

/-- The full chain of estimates in (4). Subtraction is in the integers. -/
theorem equation4 [DecidableRel G.Adj] (hf : Best G L f) (hp : 2 ≤ p)
    (hv : v ∈ reach G L f p p) (hk : radius G + 4*p^2 ≤ (L v).card) :
    let k : ℕ := radius G + 4*p^2
    let a := ((L v).filter fun c => (neighboursOf G f v c).card = 1).card
    (out G L f univ v).card = a ∧
    2*((k:ℤ)-p) - G.maxDegree ≤ (a:ℤ) ∧
    (G.cliqueNum:ℤ) + 8*(↑(p^2:ℕ):ℤ) - 2*p ≤ 2*((k:ℤ)-p) - G.maxDegree := by
  intro k a
  have ha : (out G L f univ v).card = a := singleton_count
  have h₁ := many_seen hf hp hv
  have h₂ := count_seen G L f v
  have h₃ : k ≤ (L v).card := hk
  have h₄ : k = (G.maxDegree + G.cliqueNum + 1)/2 + 4*p^2 := rfl
  exact ⟨ha, by omega, by omega⟩

omit [Fintype V] [DecidableEq C] in
/-- Equation (5) for the class being recolored. -/
theorem class_replacement (A B : Finset V) (c : C) :
    {z | change f A B c z = some c} = ({z | f z = some c} \ (B : Set V)) ∪ (A : Set V) := by
  ext z
  by_cases a : z ∈ A
  · simp [change, a]
  · by_cases b : z ∈ B <;> simp [change, a, b]

/-- A starting vertex and the sequence of later labels determine the
whole vertex sequence. Thus records count paths without identifying any. -/
theorem path_unique {xs ys : List V}
    (ha : (v :: xs).IsChain (Arc G L f)) (hb : (v :: ys).IsChain (Arc G L f))
    (he : xs.map (label f) = ys.map (label f)) : xs = ys := by
  induction xs generalizing v ys with
  | nil => simpa using he.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at he
      rw [List.isChain_cons_cons] at ha hb
      have hxy := arc_inj ha.1 hb.1 he.1
      subst y
      exact congrArg (List.cons x) (ih ha.2 hb.2 he.2)

/-- Both bounds on the same set of all length-p paths, before cancellation
of the common factor in (6). By rainbow_iff_path and path_unique, each
triple (start, endpoint, color sequence) specifies exactly one such path. -/
theorem path_counts (hf : Best G L f) (hp : 2 ≤ p) (hQ : Q ⊆ reach G L f p p)
    (hq : ∀ v ∈ Q, G.cliqueNum + 3*p^2 ≤ (out G L f Q v).card + 2*p) :
    ∃ P : Finset (V × V × List C),
      (∀ v x cs, (v,x,cs) ∈ P ↔ cs.length = p ∧ Rainbow G L f Q v x cs) ∧
      Q.card * (G.cliqueNum + p^2)^p ≤ P.card ∧
      P.card ≤ Q.card^2 * G.cliqueNum^(p-1) := by
  obtain ⟨A, hA, cover⟩ := backward hf hp hQ (i := p-1) (by omega)
  have he : p-1+1 = p := by omega
  rw [he] at cover
  let B (v : V) := A.filter fun t => t.2.length = p ∧ Rainbow G L f Q v t.1 t.2
  let cell (v : V) := (B v).image (Prod.mk v)
  have hcell (v : V) : (cell v).card = (B v).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hd : (Q : Set V).PairwiseDisjoint cell := by
    intro v _ w _ hvw
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a, _, ha⟩ := mem_image.mp ht
    obtain ⟨b, _, hb⟩ := mem_image.mp ht'
    exact hvw (congrArg Prod.fst (ha.trans hb.symm))
  refine ⟨Q.biUnion cell, ?_, ?_, ?_⟩
  · intro v x cs
    constructor
    · intro h
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp h
      obtain ⟨⟨y, ds⟩, hm, eq⟩ := mem_image.mp hw
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact (mem_filter.mp hm).2
    · rintro ⟨hl,hr⟩
      exact mem_biUnion.mpr ⟨v,hr.first,mem_image.mpr
        ⟨(x,cs),mem_filter.mpr ⟨cover v x cs hl hr,hl,hr⟩,rfl⟩⟩
  · rw [card_biUnion hd, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    rw [hcell]
    apply forward hp hq hv (F := ∅) (by simp)
    intro x cs hl hr _
    exact mem_filter.mpr ⟨cover v x cs hl hr,hl,hr⟩
  · rw [sq, mul_assoc]
    apply card_biUnion_le_card_mul
    intro v _
    rw [hcell]
    exact (card_le_card (filter_subset _ A)).trans hA

end Counts

end Reed
