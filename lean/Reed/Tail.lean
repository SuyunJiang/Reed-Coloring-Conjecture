import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Exponential moments for the last paragraph of Section 5.
For K Bernoulli choices of probability q = 3m/K, use bases 4/3 and 2/3.
At the start each normalized moment is at most (7/8)^m. No concentration
inequality or numerical approximation is assumed as an axiom.
-/
noncomputable section
namespace Reed.Reserve
open Real

def moment (t q : ℝ) (b r s : ℕ) : ℝ :=
  t^r * (1 - q + q*t)^s / t^b

/-- r colours already reserved, s still undecided, m = p². -/
def score (q : ℝ) (m r s : ℕ) : ℝ :=
  moment (4/3) q (4*m) r s + moment (2/3) q (2*m) r s

theorem moment_step (t q : ℝ) (b r s : ℕ) :
    moment t q b r (s+1) =
      (1-q)*moment t q b r s + q*moment t q b (r+1) s := by
  unfold moment
  rw [pow_succ,pow_succ]
  ring

theorem score_step (q : ℝ) (m r s : ℕ) :
    score q m r (s+1) = (1-q)*score q m r s + q*score q m (r+1) s := by
  unfold score
  rw [moment_step,moment_step]
  ring

theorem score_nonneg (q : ℝ) (m r : ℕ) : 0 ≤ score q m r 0 := by
  simp only [score,moment,pow_zero,mul_one]
  positivity

theorem score_good {q : ℝ} {m r : ℕ} (h : score q m r 0 < 1) :
    2*m ≤ r ∧ r ≤ 4*m := by
  simp only [score,moment,pow_zero,mul_one] at h
  constructor
  · by_contra! e
    have ht : 1 ≤ (2/3:ℝ)^r / (2/3:ℝ)^(2*m) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) e.le
    have : 0 ≤ (4/3:ℝ)^r / (4/3:ℝ)^(4*m) := by positivity
    linarith
  · by_contra! e
    have ht : 1 ≤ (4/3:ℝ)^r / (4/3:ℝ)^(4*m) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) e.le
    have : 0 ≤ (2/3:ℝ)^r / (2/3:ℝ)^(2*m) := by positivity
    linarith

theorem moment_initial {t q a : ℝ} {m K b : ℕ} (ht : 0 < t)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : (K : ℝ) * (q*(t-1)) = (m : ℝ)*a)
    (hbase : exp a / t^b ≤ 7/8) :
    moment t q (b*m) 0 K ≤ (7/8:ℝ)^m := by
  simp only [moment,pow_zero,one_mul]
  have hx : 0 ≤ 1 - q + q*t := add_nonneg (sub_nonneg.mpr hq') (mul_nonneg hq ht.le)
  have hx' : 1 - q + q*t ≤ exp (q*(t-1)) := by
    linarith [add_one_le_exp (q*(t-1))]
  calc
    _ ≤ exp (q*(t-1)) ^ K / t^(b*m) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hx' K) (by positivity)
    _ = (exp a / t^b)^m := by
      rw [← exp_nat_mul, he, exp_nat_mul, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

theorem score_initial {q : ℝ} {m K : ℕ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : (K : ℝ)*q = 3*m) : score q m 0 K ≤ 2*(7/8:ℝ)^m := by
  rw [score,two_mul ((7/8:ℝ)^m)]
  apply add_le_add
  · apply moment_initial (a := 1) (by norm_num) hq hq'
    · linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith [exp_one_lt_d9]
  · apply moment_initial (a := -1) (by norm_num) hq hq'
    · linarith
    · rw [exp_neg,div_le_iff₀ (by positivity), inv_eq_one_div,
        div_le_iff₀ (exp_pos _)]
      linarith [exp_one_gt_d9]

/-- A rational geometric bound replaces the numerical tail check. -/
theorem tail_small (p : ℕ) (hp : 9 ≤ p) :
    (p:ℝ)^3 * (2*(7/8:ℝ)^(p^2)) < 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have hpr : (9:ℝ) ≤ p := by exact_mod_cast hp
    have hcube : ((p:ℝ)+1)^3 ≤ 2*(p:ℝ)^3 := by
      have h₁ : (p:ℝ)+1 ≤ (10/9)*(p:ℝ) := by linarith
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
      nlinarith [show 0 ≤ (p:ℝ)^3 by positivity]
    have hr : (7/8:ℝ)^(2*p+1) ≤ 1/2 := by
      calc
        _ ≤ (7/8:ℝ)^9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    rw [Nat.cast_succ,show (p+1)^2 = p^2+(2*p+1) from by ring,pow_add]
    calc
      _ ≤ 2*(p:ℝ)^3 * (2*((7/8:ℝ)^(p^2)*(1/2))) := by gcongr
      _ = (p:ℝ)^3 * (2*(7/8:ℝ)^(p^2)) := by ring
      _ < 1 := ih

end Reed.Reserve
