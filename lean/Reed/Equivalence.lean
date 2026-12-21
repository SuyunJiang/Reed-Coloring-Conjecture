import Reed

/-!
# Comparison with the statements in the manuscript

This module imports the original proof unchanged. The equivalences below
apply to arbitrary bounds, so they do not use Theorem 1 or Proposition 2.
The final three results then specialize the original theorems to their
paper formulations, with only finiteness and nonemptiness on the vertices.
-/

noncomputable section
open Finset Filter Asymptotics
open scoped Classical

namespace Reed
universe u v w
variable {V : Type u}

/-- The ordinary bound says exactly that a proper function into k colors exists. -/
theorem chromatic_bound_iff (G : SimpleGraph V) (k : ℕ) :
    G.chromaticNumber ≤ ↑k ↔
      ∃ g : V → Fin k, ∀ x y, G.Adj x y → g x ≠ g y := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  constructor
  · rintro ⟨g⟩
    exact ⟨g, fun _ _ h => g.valid h⟩
  · rintro ⟨g, hg⟩
    exact ⟨SimpleGraph.Coloring.mk g (fun {x y} => hg x y)⟩

/-- Transfer a list-coloring guarantee between any two color universes.
Only the finite union of the lists is renamed. Its single encoding preserves
all overlaps, including those between different vertices. No default color
is used, so this also works when the union is empty. -/
theorem admit_across_universes [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : ∀ (C : Type v) (M : V → Finset C), (∀ x, k ≤ (M x).card) → Admits G M)
    {D : Type w} (L : V → Finset D) (hs : ∀ x, k ≤ (L x).card) : Admits G L := by
  let U := univ.biUnion L
  let e : ↥U ≃ ULift.{v} (Fin (Fintype.card ↥U)) :=
    (Fintype.equivFin ↥U).trans Equiv.ulift.symm
  let inc (x : V) : ↥(L x) ↪ ↥U :=
    ⟨fun c => ⟨c.val, mem_biUnion.mpr ⟨x, mem_univ x, c.property⟩⟩,
     fun _ _ hEq => Subtype.ext (congrArg (fun z : ↥U => z.val) hEq)⟩
  let M (x : V) := (L x).attach.map ((inc x).trans e.toEmbedding)
  obtain ⟨g, hg⟩ := h _ M (fun x => by simpa [M] using hs x)
  let f (x : V) := (e.symm (g x)).val
  refine ⟨SimpleGraph.Coloring.mk f ?_, ?_⟩
  · intro x y hxy hEq
    exact g.valid hxy (e.symm.injective (Subtype.ext hEq))
  · intro x
    obtain ⟨a, _, ha⟩ := mem_map.mp (hg x)
    change e (inc x a) = g x at ha
    change (e.symm (g x)).val ∈ L x
    rw [← ha, e.symm_apply_apply]
    exact a.property

/-- At every threshold k and in any chosen universe of colors, the numerical
bound is equivalent to the unbundled definition in Section 1. -/
theorem list_bound_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    listChromaticNumber G ≤ k ↔
      ∀ (C : Type v) (L : V → Finset C), (∀ x, k ≤ (L x).card) →
        ∃ g : V → C, (∀ x, g x ∈ L x) ∧ (∀ x y, G.Adj x y → g x ≠ g y) := by
  constructor
  · intro hk C L hl
    obtain ⟨g, hg⟩ := admit_across_universes G _ (choosable_min G) L
      (fun x => hk.trans (hl x))
    exact ⟨g, hg, fun _ _ hxy => g.valid hxy⟩
  · intro h
    have all : ∀ (C : Type v) (L : V → Finset C),
        (∀ x, k ≤ (L x).card) → Admits G L := by
      intro C L hl
      obtain ⟨g, hg, hproper⟩ := h C L hl
      exact ⟨SimpleGraph.Coloring.mk g (fun {x y} => hproper x y), hg⟩
    exact Choosable.bound (fun _ L hl => admit_across_universes G k all L hl)

/-- The partial-coloring predicate in Reed.paper_partial is equivalent to
proper list coloring on an induced subgraph. Both directions preserve the
actual set of uncolored vertices, hence also the strict bound for every b. -/
theorem partial_iff_induced [Fintype V] {C : Type v} (G : SimpleGraph V)
    (L : V → Finset C) (b : ℕ) :
    (∃ f : V → Option C,
      (∀ x c, f x = some c → c ∈ L x ∧ ∀ y, G.Adj x y → f y ≠ some c) ∧
      (univ.filter fun x => f x = none).card < b) ↔
    (∃ S : Finset V, (univ \ S).card < b ∧
      ∃ g : (G.induce (S : Set V)).Coloring C, ∀ x, g x ∈ L x.val) := by
  constructor
  · rintro ⟨f, hf, hb⟩
    let S := univ.filter fun x => f x ≠ none
    have eq : univ \ S = univ.filter fun x => f x = none := by
      ext x
      simp [S]
    have colored : ∀ x : (S : Set V), ∃ c, f x.val = some c :=
      fun x => Option.ne_none_iff_exists'.mp (mem_filter.mp x.property).2
    choose g hg using colored
    refine ⟨S, by rwa [eq], SimpleGraph.Coloring.mk g ?_, fun x => (hf _ _ (hg x)).1⟩
    intro x y hxy he
    exact (hf _ _ (hg x)).2 y.val hxy ((hg y).trans (congrArg some he.symm))
  · rintro ⟨S, hb, g, hg⟩
    let f (x : V) := if hx : x ∈ S then some (g ⟨x,hx⟩) else none
    have eq : (univ.filter fun x => f x = none) = univ \ S := by
      ext x
      by_cases hx : x ∈ S <;> simp [f, hx]
    refine ⟨f, ?_, by rwa [eq]⟩
    intro x c hc
    by_cases hx : x ∈ S
    · have he : g ⟨x,hx⟩ = c := by simpa [f, hx] using hc
      subst c
      refine ⟨hg ⟨x,hx⟩, ?_⟩
      intro y hxy hy
      by_cases hys : y ∈ S
      · have he' : g ⟨y,hys⟩ = g ⟨x,hx⟩ := by simpa [f, hys] using hy
        exact g.valid (v := ⟨x,hx⟩) (w := ⟨y,hys⟩) hxy he'.symm
      · simp [f, hys] at hy
    · simp [f, hx] at hc

section FiniteGraphs
variable [Finite V] [Nonempty V] (G : SimpleGraph V)

/-- Theorem 1 with both properness requirements visible. Every color type
in an arbitrary universe is quantified inside the second conjunct. -/
theorem theorem1_finite :
    letI : Fintype V := Fintype.ofFinite V
    let p := ⌈(Fintype.card V : ℝ) ^ (1/3:ℝ)⌉₊
    let r := ⌈((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2⌉₊
    (∃ g : V → Fin (r + 6*p^2), ∀ x y, G.Adj x y → g x ≠ g y) ∧
    ∀ (C : Type v) (L : V → Finset C), (∀ x, r + 8*p^2 ≤ (L x).card) →
      ∃ g : V → C, (∀ x, g x ∈ L x) ∧ (∀ x y, G.Adj x y → g x ≠ g y) := by
  letI := Fintype.ofFinite V
  exact ⟨(chromatic_bound_iff G _).mp (theorem1_real G).1,
    (list_bound_iff G _).mp (theorem1_real G).2⟩

/-- Proposition 2 in terms of the induced subgraph on the colored vertices. -/
theorem proposition2_finite {C : Type v} (L : V → Finset C) :
    letI : Fintype V := Fintype.ofFinite V
    let p := ⌈(Fintype.card V : ℝ) ^ (1/3:ℝ)⌉₊
    let r := ⌈((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2⌉₊
    (∀ x, r + 4*p^2 ≤ (L x).card) →
    ∃ S : Finset V, (univ \ S).card < 2*p^2 ∧
      ∃ g : (G.induce (S : Set V)).Coloring C, ∀ x, g x ∈ L x.val := by
  letI := Fintype.ofFinite V
  exact fun h => (partial_iff_induced G L _).mp (paper_partial G L h)

end FiniteGraphs

/-- The error is selected before the vertex type and graph, and all
decidability instances are supplied internally. -/
theorem corollary_finite :
    ∃ E : ℕ → ℝ, (E =O[atTop] (fun n : ℕ => (n:ℝ)^(2/3:ℝ))) ∧
      (E =o[atTop] (fun n : ℕ => (n:ℝ))) ∧
      ∀ {W : Type u} [Finite W] [Nonempty W] (G : SimpleGraph W),
        letI : Fintype W := Fintype.ofFinite W
        G.chromaticNumber ≤ ↑(listChromaticNumber G) ∧
        (listChromaticNumber G:ℝ) ≤
          ((G.maxDegree:ℝ) + (G.cliqueNum:ℝ))/2 + E (Fintype.card W) := by
  refine ⟨overhead, overhead_bigO, overhead_littleO, ?_⟩
  intro W _ _ G
  letI := Fintype.ofFinite W
  exact uniform_bound G

end Reed
