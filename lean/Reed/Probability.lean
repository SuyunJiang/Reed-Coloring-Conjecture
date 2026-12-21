import Reed

/-!
# The probability estimate on page 5

The original proof obtains a reserve set by the method of conditional
expectations. This supplementary check proves the displayed probability
bound itself on the finite sample space of subsets of the union of the
lists. Each distinct color is selected independently with probability q.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Reed.Reserve

variable {V C : Type*} [Fintype V]

/-- Summing the independent selection weights over all outcomes gives 1. -/
theorem total_weight (U : Finset C) (q : ℝ) :
    (∑ R ∈ U.powerset, q ^ R.card * (1-q) ^ (U.card - R.card)) = 1 := by
  rw [sum_pow_mul_eq_add_pow, show q+(1-q) = 1 by ring, one_pow]

/-- The cost in the original proof equals an expectation, taken over the
undecided colors U, conditional on the selections already in A. -/
theorem cost_as_sum (L : V → Finset C) (q : ℝ) (m : ℕ)
    (A U : Finset C) (hd : Disjoint A U) :
    cost L q m A U =
      ∑ R ∈ U.powerset, q ^ R.card * (1-q) ^ (U.card - R.card) *
        cost L q m (A ∪ R) ∅ := by
  induction U using Finset.induction_on generalizing A with
  | empty => simp
  | @insert c U hu ih =>
    rw [disjoint_insert_right] at hd
    rw [cost_step L q m hd.1 hu, ih A hd.2,
      ih (insert c A) (disjoint_insert_left.mpr ⟨hu,hd.2⟩),
      sum_powerset_insert hu, mul_sum, mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro R hr
      have h := card_le_card (mem_powerset.mp hr)
      rw [card_insert_of_notMem hu, show U.card + 1 - R.card = U.card - R.card + 1 by omega,
        pow_succ]
      ring
    · apply sum_congr rfl
      intro R hr
      have hc : c ∉ R := fun h => hu (mem_powerset.mp hr h)
      rw [card_insert_of_notMem hc, card_insert_of_notMem hu, Nat.add_sub_add_right,
        pow_succ, insert_union, union_insert]
      ring

/-- Bad outcomes include the boundary cases r = 2m and r = 4m. -/
theorem bad_score (q : ℝ) {m r : ℕ} (h : (m:ℝ) ≤ |(r:ℝ) - 3*m|) :
    1 ≤ score q m r 0 := by
  simp only [score, moment, pow_zero, mul_one]
  by_cases hlo : r ≤ 2*m
  · have ht : 1 ≤ (2/3:ℝ)^r / (2/3:ℝ)^(2*m) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlo
    exact ht.trans (le_add_of_nonneg_left (by positivity))
  · have hhi : 4*m ≤ r := by
      by_contra! hlt
      have a : 2*(m:ℝ) < r := by exact_mod_cast (Nat.lt_of_not_ge hlo)
      have b : (r:ℝ) < 4*m := by exact_mod_cast hlt
      exact (not_lt.mpr h) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have ht : 1 ≤ (4/3:ℝ)^r / (4/3:ℝ)^(4*m) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hhi
    exact ht.trans (le_add_of_nonneg_right (by positivity))

private theorem rational_tail (p : ℕ) (hp : 9 ≤ p) :
    (p:ℝ)^3 * (2*(9/10:ℝ)^(p^2)) < 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have hpr : (9:ℝ) ≤ p := by exact_mod_cast hp
    have hcube : ((p:ℝ)+1)^3 ≤ 2*(p:ℝ)^3 := by
      have h₁ : (p:ℝ)+1 ≤ (10/9)*(p:ℝ) := by linarith
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
      nlinarith [show 0 ≤ (p:ℝ)^3 by positivity]
    have hr : (9/10:ℝ)^(2*p+1) ≤ 1/2 := by
      calc
        _ ≤ (9/10:ℝ)^9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    rw [Nat.cast_succ, show (p+1)^2 = p^2+(2*p+1) from by ring, pow_add]
    calc
      _ ≤ 2*(p:ℝ)^3 * (2*((9/10:ℝ)^(p^2)*(1/2))) := by gcongr
      _ = (p:ℝ)^3 * (2*(9/10:ℝ)^(p^2)) := by ring
      _ < 1 := ih

private theorem exp_sandwich (p : ℕ) :
    (7/8:ℝ)^(p^2) ≤ exp (-((p:ℝ)^2)/9) ∧ exp (-((p:ℝ)^2)/9) ≤ (9/10:ℝ)^(p^2) := by
  have lo : 7/8 ≤ exp (-(1/9)) := by linarith [add_one_le_exp (-(1/9))]
  have hi : exp (-(1/9)) ≤ 9/10 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1/9)]
  have he : exp (-((p:ℝ)^2)/9) = exp (-(1/9)) ^ (p^2) := by
    rw [← exp_nat_mul, Nat.cast_pow]
    congr 1
    ring
  rw [he]
  exact ⟨pow_le_pow_left₀ (by norm_num) lo _, pow_le_pow_left₀ (exp_nonneg _) hi _⟩

/-- Page 5, with the probability written as a sum over the bad subsets.
Here r can be any natural number. The manuscript takes r = ceil((Δ+ω)/2).
The two comparisons and the final strict inequality hold simultaneously. -/
theorem paper_probability {p r : ℕ} (L : V → Finset C)
    (hp : 9 ≤ p) (hn : Fintype.card V ≤ p^3) (size : ∀ v, (L v).card = r+8*p^2) :
    let K : ℕ := r+8*p^2
    let q := 3*(p:ℝ)^2/K
    let U := univ.biUnion L
    let bad := U.powerset.filter fun R => ∃ v, (p:ℝ)^2 ≤ |((R ∩ L v).card:ℝ) - 3*(p:ℝ)^2|
    (∑ R ∈ bad, q ^ R.card * (1-q) ^ (U.card - R.card)) ≤
      2*(Fintype.card V:ℝ)*exp (-((p:ℝ)^2)/9) ∧
    2*(Fintype.card V:ℝ)*exp (-((p:ℝ)^2)/9) ≤ 2*(p:ℝ)^3*exp (-((p:ℝ)^2)/9) ∧
    2*(p:ℝ)^3*exp (-((p:ℝ)^2)/9) < 1 := by
  intro K q U bad
  have small : 3*p^2 ≤ K := by unfold K; omega
  have hK : 0 < (K:ℝ) := by
    have : 0 < p := by omega
    unfold K
    positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ hK,one_mul]
    exact_mod_cast small
  have he : (K:ℝ)*q = 3*(↑(p^2:ℕ):ℝ) := by
    unfold q
    rw [Nat.cast_pow]
    field_simp
  have cost_le : cost L q (p^2) ∅ U ≤ (Fintype.card V:ℝ) * (2*(7/8:ℝ)^(p^2)) := by
    calc
      _ ≤ ∑ _v : V, 2*(7/8:ℝ)^(p^2) := by
        apply sum_le_sum
        intro v _
        have sub : L v ⊆ U := fun _ h => mem_biUnion.mpr ⟨v,mem_univ _,h⟩
        rw [empty_inter,card_empty,inter_eq_right.mpr sub,size v]
        exact score_initial hq hq' he
      _ = _ := by simp
  have estimate : (∑ R ∈ bad, q ^ R.card * (1-q) ^ (U.card - R.card)) ≤
      cost L q (p^2) ∅ U := by
    rw [cost_as_sum L q (p^2) ∅ U (by simp)]
    unfold bad
    rw [sum_filter]
    apply sum_le_sum
    intro R _
    rw [empty_union]
    have hw : 0 ≤ q ^ R.card * (1-q) ^ (U.card - R.card) :=
      mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq') _)
    simp only [cost, empty_inter, card_empty]
    split
    · next h =>
      obtain ⟨v,hv⟩ := h
      have hs : 1 ≤ score q (p^2) (R ∩ L v).card 0 :=
        bad_score q (by simpa only [Nat.cast_pow] using hv)
      apply le_mul_of_one_le_right hw
      exact hs.trans (single_le_sum
        (f := fun w => score q (p^2) (R ∩ L w).card 0)
        (fun _ _ => score_nonneg _ _ _) (mem_univ v))
    · exact mul_nonneg hw (sum_nonneg fun _ _ => score_nonneg _ _ _)
  have hn' : (Fintype.card V:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hn
  obtain ⟨elo,ehi⟩ := exp_sandwich p
  refine ⟨estimate.trans (cost_le.trans ?_), ?_, ?_⟩
  · rw [mul_assoc 2 _ (exp _), mul_left_comm 2 (Fintype.card V:ℝ) _]
    gcongr
  · gcongr
  · rw [mul_assoc 2 _ (exp _), mul_left_comm 2 ((p:ℝ)^3) _]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ehi (by norm_num)) (by positivity))
      (rational_tail p hp)

end Reed.Reserve
