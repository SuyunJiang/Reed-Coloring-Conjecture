import Reed.Tail

/-! A finite conditional-expectation argument. U is the set of undecided
colours, A the set already reserved. A decision on a colour is shared by
all vertices containing it. The recursion never branches per incidence. -/
noncomputable section
open Finset
namespace Reed.Reserve

variable {V C : Type*} [Fintype V] [DecidableEq C]
  {L : V → Finset C} {A U : Finset C} {q : ℝ} {p m K : ℕ} {c : C}

def cost (L : V → Finset C) (q : ℝ) (m : ℕ) (A U : Finset C) : ℝ :=
  ∑ v : V, score q m (A ∩ L v).card (U ∩ L v).card

theorem cost_step (L : V → Finset C) (q : ℝ) (m : ℕ)
    (ha : c ∉ A) (hu : c ∉ U) :
    cost L q m A (insert c U) =
      (1-q) * cost L q m A U + q * cost L q m (insert c A) U := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : c ∈ L v
  · rw [insert_inter_of_mem h,insert_inter_of_mem h,
      card_insert_of_notMem (by simp [hu]),card_insert_of_notMem (by simp [ha])]
    exact score_step _ _ _ _
  · rw [insert_inter_of_notMem h,insert_inter_of_notMem h]
    ring

theorem round (L : V → Finset C) (m : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hd : Disjoint A U) : ∃ R, cost L q m R ∅ ≤ cost L q m A U := by
  induction U using Finset.induction_on generalizing A with
  | empty => exact ⟨_,le_rfl⟩
  | @insert c U hu ih =>
    rw [disjoint_insert_right] at hd
    rw [cost_step L q m hd.1 hu]
    rcases le_total (cost L q m A U) (cost L q m (insert c A) U) with h|h
    · obtain ⟨R,hr⟩ := ih hd.2
      exact ⟨R,hr.trans (by linarith only [mul_le_mul_of_nonneg_left h hq])⟩
    · obtain ⟨R,hr⟩ := ih (disjoint_insert_left.mpr ⟨hu,hd.2⟩)
      exact ⟨R,hr.trans (by
        linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq')])⟩

theorem initial_lt_one (hp : 9 ≤ p) (hn : Fintype.card V ≤ p^3)
    (hsize : ∀ v, (L v).card = K)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : (K:ℝ)*q = 3*(↑(p^2:ℕ):ℝ)) :
    cost L q (p^2) ∅ (univ.biUnion L) < 1 := by
  have hn' : (Fintype.card V:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hn
  calc
    _ ≤ ∑ _v : V, 2*(7/8:ℝ)^(p^2) := by
      apply sum_le_sum
      intro v _
      have hsub : L v ⊆ univ.biUnion L :=
        fun _ h => mem_biUnion.mpr ⟨v,mem_univ _,h⟩
      rw [empty_inter,card_empty,inter_eq_right.mpr hsub,hsize v]
      exact score_initial hq hq' he
    _ = (Fintype.card V:ℝ) * (2*(7/8:ℝ)^(p^2)) := by simp
    _ ≤ (p:ℝ)^3 * (2*(7/8:ℝ)^(p^2)) := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ < 1 := tail_small p hp

/-- Uniform reservation. The conclusion uses a single global set R.
The proof even gives strict inequalities for the two tails, but the
non-strict version suffices for the application. -/
theorem split_lists (hp : 9 ≤ p) (hn : Fintype.card V ≤ p^3)
    (hk : 3*p^2 ≤ K) (hsize : ∀ v, (L v).card = K) :
    ∃ R : Finset C, ∀ v, 2*p^2 ≤ (R ∩ L v).card ∧ (R ∩ L v).card ≤ 4*p^2 := by
  let m : ℕ := p^2
  have hm : 0 < m := pow_pos (by omega) _
  have hk' : 3*m ≤ K := hk
  have hK : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  let q : ℝ := 3*(m:ℝ)/K
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ hK,one_mul]
    exact_mod_cast hk'
  have he : (K:ℝ)*q = 3*(m:ℝ) := by unfold q; field_simp
  have h₀ := initial_lt_one hp hn hsize hq hq' he
  obtain ⟨R,hr⟩ := round L m hq hq' (A := ∅) (U := univ.biUnion L) (by simp)
  have h : cost L q m R ∅ < 1 := lt_of_le_of_lt hr h₀
  simp only [cost,empty_inter,card_empty] at h
  refine ⟨R,fun v => score_good (q := q) ?_⟩
  exact lt_of_le_of_lt (single_le_sum
    (f := fun w => score q m (R ∩ L w).card 0) (fun _ _ => score_nonneg _ _ _) (mem_univ v)) h

end Reed.Reserve
