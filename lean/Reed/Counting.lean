import Reed.Core
import Reed.Merge

/-!
Section 5. Fix one starting vertex for the lower bound. Count pairs
(endpoint, colour word) directly. The upper bound covers the words
from *all* starts. This cancels the common factor |Q| in the paper.
-/
noncomputable section
open Finset
open scoped Classical
namespace Reed
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → Finset C} {f g : Paint V C}
  {u v w : V} {c : C} {p i : ℕ} {S T F : Finset (V ⊕ C)} {Q : Finset V}


/-- A set of records covering every admissible continuation from v.
F contains labels already used before arriving at v. -/
def Covers (G : SimpleGraph V) (L : V → Finset C) (f : Paint V C) (Q : Finset V)
    (v : V) (F : Finset (V ⊕ C)) (i : ℕ) (A : Finset (V × List C)) : Prop :=
  ∀ x cs, cs.length = i → Rainbow G L f Q v x cs →
    (∀ d ∈ cs, Sum.inr d ∉ F) → (x,cs) ∈ A

/-- Forward count (6), per starting vertex. Split records by their
first colour, then apply the induction hypothesis to the tails. -/
theorem forward (hp : 2 ≤ p)
    (hq : ∀ v ∈ Q, G.cliqueNum + 3*p^2 ≤ (out G L f Q v).card + 2*p)
    (hv : v ∈ Q) (hb : F.card + i ≤ p)
    {A : Finset (V × List C)} (ha : Covers G L f Q v F i A) :
    (G.cliqueNum + p^2)^i ≤ A.card := by
  induction i generalizing v F A with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨(v,[]),ha v [] rfl (.nil hv) (by simp)⟩
  | succ i ih =>
    let H := insert (label f v) F
    let X := (out G L f Q v).image (label f)
    let Y := X \ H
    have hh : H.card ≤ F.card+1 := card_insert_le _ _
    have hX : X.card = (out G L f Q v).card := card_image_of_injOn out_inj
    have hY : G.cliqueNum + p^2 ≤ Y.card := by
      have hd := hq v hv
      have hle : X.card ≤ Y.card + H.card := card_le_card_sdiff_add_card
      have : 3*p ≤ 2*p^2 := by nlinarith
      omega
    let cell := fun l : V ⊕ C => A.filter fun k =>
      k.2.head?.map (Sum.inr : C → V ⊕ C) = some l
    have hdis : (↑Y : Set (V ⊕ C)).PairwiseDisjoint cell := by
      intro a _ b _ hne
      rw [Function.onFun,disjoint_left]
      intro k hka hkb
      exact hne (Option.some.inj ((mem_filter.mp hka).2.symm.trans (mem_filter.mp hkb).2))
    have lower : ∀ l ∈ Y, (G.cliqueNum + p^2)^i ≤ (cell l).card := by
      intro l hl
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hl
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      obtain ⟨hw,c,e⟩ := mem_filter.mp hw
      rw [label_color.mpr e.col] at hn ⊢
      let tail := fun k : V × List C => (k.1,k.2.tail)
      apply le_trans _ (card_image_le (f := tail))
      apply ih hw (F := H) (by omega)
      intro x cs hlen hr hfresh
      have hfull : ∀ d ∈ c::cs, Sum.inr d ∉ H := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl|h
        · exact hn
        · exact hfresh _ h
      have hnew : ∀ d ∈ c::cs, f v ≠ some d := by
        intro d hd h
        exact hfull _ hd (mem_insert.mpr (.inl (label_color.mpr h).symm))
      have hm := ha x (c::cs) (by simp [hlen]) (.cons hv e hnew hr)
        (fun d hd h => hfull d hd (mem_insert_of_mem h))
      exact mem_image.mpr ⟨(x,c::cs),mem_filter.mpr ⟨hm,rfl⟩,rfl⟩
    calc
      _ = (G.cliqueNum + p^2) * (G.cliqueNum + p^2)^i := pow_succ' _ _
      _ ≤ Y.card * (G.cliqueNum + p^2)^i := Nat.mul_le_mul_right _ hY
      _ = ∑ _l ∈ Y, (G.cliqueNum + p^2)^i := by simp
      _ ≤ ∑ l ∈ Y, (cell l).card := sum_le_sum lower
      _ = (Y.biUnion cell).card := (card_biUnion hdis).symm
      _ ≤ A.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

/-- A label on a positive-length path after its start is a real colour.
The private-label branch is immaterial for covering these paths. -/
def prepend (k : V × List C) (l : V ⊕ C) : V × List C :=
  match l with
  | .inl _ => k
  | .inr c => (k.1,c :: k.2)

/-- Backward count. When i = 0 the terminal vertex alone determines
the word of length one. Each extra letter costs at most ω choices. -/
theorem backward (hf : Best G L f) (hp : 2 ≤ p) (hQ : Q ⊆ reach G L f p p)
    (hi : i+1 ≤ p) :
    ∃ A : Finset (V × List C), A.card ≤ Q.card * G.cliqueNum^i ∧
      ∀ v x cs, cs.length = i+1 → Rainbow G L f Q v x cs → (x,cs) ∈ A := by
  induction i with
  | zero =>
    refine ⟨Q.image (fun x => (x,(f x).toList)), by simpa using
      (card_image_le (s := Q) (f := fun x => (x,(f x).toList))), ?_⟩
    intro v x cs hl r
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hnil : cs = [] := by simpa using hl
      subst cs
      cases r with
      | cons _ e _ t =>
        cases t with
        | nil hx => exact mem_image.mpr ⟨_,hx,by simp [e.col]⟩
  | succ i ih =>
    obtain ⟨A,hA,ha⟩ := ih (by omega)
    let extend := fun k : V × List C =>
      if k.2.length ≤ p then (predLabels G L f Q k.1 k.2).image (prepend k) else ∅
    refine ⟨A.biUnion extend,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right _ hA)
      apply card_biUnion_le_card_mul
      intro k _
      unfold extend
      split
      · exact card_image_le.trans (lemma5 hf hp hQ (by assumption))
      · simp
    · intro v x cs hl r
      cases r with
      | nil => simp at hl
      | @cons _ w _ c cs _ e _ t =>
        have ht : cs.length = i+1 := by simpa using hl
        refine mem_biUnion.mpr ⟨(x,cs),ha _ _ _ ht t,?_⟩
        have hle : cs.length ≤ p := by omega
        simp only [extend, if_pos hle]
        refine mem_image.mpr ⟨label f w,mem_image_of_mem _ (mem_filter.mpr ⟨t.first,t⟩),?_⟩
        rw [label_color.mpr e.col]
        rfl

/-- The first two terms of a binomial expansion, with no division. -/
theorem two_terms (a b i : ℕ) :
    (a + (i+1)*b) * a^i ≤ (a+b)^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ ≤ (a + (i+1)*b) * a^i * (a+b) := by
        rw [pow_succ a i]
        have hn : 0 ≤ (i+1)*b*b*a^i := Nat.zero_le _
        nlinarith only [hn]
      _ ≤ (a+b)^(i+1) * (a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem impossible_core (hf : Best G L f) (hp : 2 ≤ p)
    (hn : Fintype.card V ≤ p^3) (hne : Q.Nonempty) (hQ : Q ⊆ reach G L f p p)
    (hq : ∀ v ∈ Q, G.cliqueNum + 3*p^2 ≤ (out G L f Q v).card + 2*p) : False := by
  obtain ⟨v,hv⟩ := hne
  have hw : 0 < G.cliqueNum := by
    have h : G.IsClique (↑({v} : Finset V) : Set V) := by
      simp
    simpa using (show ({v} : Finset V).card ≤ G.cliqueNum from h.card_le_cliqueNum)
  obtain ⟨i,hi⟩ : ∃ i, p = i+1 := ⟨p-1,by omega⟩
  obtain ⟨A,hA,ha⟩ := backward hf hp hQ hi.ge
  have hl : (G.cliqueNum + p^2)^(i+1) ≤ A.card := by
    apply forward hp hq hv (F := ∅) (by simp [← hi])
    exact fun x cs h r _ => ha _ x cs h r
  have h := (two_terms G.cliqueNum (p^2) i).trans (hl.trans hA)
  have he := Nat.le_of_mul_le_mul_right h (pow_pos hw i)
  rw [← hi,show p*p^2 = p^3 from by ring] at he
  have := card_le_univ Q
  omega

/-- Proposition 2 in a slightly stronger form. Any positive p with n ≤ p³
works. At p = 1 the bound on the number of holes is automatic. -/
theorem proposition2 [DecidableRel G.Adj] (hp : 0 < p) (hn : Fintype.card V ≤ p^3)
    (hk : ∀ v, radius G + 4*p^2 ≤ (L v).card) :
    ∃ f, Best G L f ∧ (holes f).card < 2*p^2 := by
  obtain ⟨f,hf⟩ := exists_best G L
  refine ⟨f,hf,?_⟩
  by_cases h : 2 ≤ p
  · by_contra! hu
    obtain ⟨Q,hne,hQ,hq⟩ := lemma4 hf h hn hu hk
    exact impossible_core hf h hn hne hQ hq
  · have : p = 1 := by omega
    subst p
    exact lt_of_le_of_lt ((card_le_univ _).trans hn) (by decide)

end Reed
