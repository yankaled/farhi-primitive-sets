import Paper.Recurrence
import Paper.Mass
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Odd-prime tails and their derivative, with the exceptional times removed
by a null-set argument rather than assuming differentiability at the kink. -/
noncomputable section
open Real Filter Topology MeasureTheory
namespace Farhi.Paper.Odd
def H (t : ℝ) := -log t
def r (p t : ℝ) := exp (-(1+t)*log p)
def tail (p : ℝ) (h : ℕ) (t : ℝ) := r p t ^ h * (1 - t*d p h (H t))
def out (p : ℝ) (h : ℕ) (t : ℝ) :=
  r p t ^ h * (h * log p * (1 - t*d p h (H t)) + d p h (H t) - dot p h (H t))
variable {p t u v : ℝ} {h : ℕ}

theorem Hbound (ht : 0 < t) (ht' : t ≤ exp (-1000)) : 1000 ≤ H t := by
  have ht'' := (log_le_iff_le_exp ht).mpr ht'
  unfold H
  linarith

theorem d_bound (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    0 ≤ d p h (H t) ∧ t*d p h (H t) < 1/2 := by
  have hb := Hbound ht ht'
  have hH : 100 ≤ H t := by linarith
  refine ⟨le_max_right _ _, ?_⟩
  by_cases hh : M (H t) ≤ h
  · rw [vanishes hp hH hh]; norm_num
  have hpos : 0 < H t := by linarith
  have hm := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100)
    (Real.log_nonneg (show 1 ≤ H t by linarith)))
  have hle : (h:ℝ) ≤ M (H t) := by exact_mod_cast (le_of_not_ge hh)
  have hd : δ p ≤ 2 := by
    rw [δ,div_le_iff₀ (show 0 < p-2 by linarith)]
    linarith [log_le_sub_one_of_pos (show 0 < p by linarith)]
  have hu : d p h (H t) ≤ 200 * H t := by
    apply max_le _ (by positivity)
    unfold M at hle
    linarith [apos hp hH h, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) h),
      log_le_sub_one_of_pos hpos]
  have hex : 400 * H t < exp (H t) := by
    nlinarith [quadratic_le_exp_of_nonneg hpos.le]
  rw [H, Real.exp_neg, Real.exp_log ht] at hex
  have hl : 400 * H t * t < 1 := (lt_div_iff₀ ht).mp (by simpa only [one_div,H] using hex)
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

theorem out_nn (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    0 ≤ out p h t := by
  have hd := d_bound hp ht ht' h
  have hH := Hbound ht ht'
  have hl := Real.log_pos (show 1 < p by linarith)
  have hd' : δ p ≤ log p := by
    rw [δ,div_le_iff₀ (show 0 < p-2 by linarith)]
    nlinarith
  have hd'' : dot p h (H t) ≤ (h:ℝ)*log p/2 := by
    unfold dot
    split
    · next ha =>
      rw [div_le_iff₀ (show 0 < H t+1+h by linarith)]
      have hle := ha.le.trans (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left (show 6 ≤ H t+1+h by linarith)
        (by positivity : 0 ≤ (h:ℝ)*log p)]
    · positivity
  apply mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-t*d p h (H t) by linarith [hd.2])
      (by positivity : 0 ≤ (h:ℝ)*log p),hd.1]

theorem tail_cell (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    0 < tail p h t - tail p (h+1) t := by
  have hl := Real.log_pos (show 1 < p by linarith)
  have hr : r p t < 1/2 := by
    rw [r, ← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1/2), one_div, Real.log_inv]
    nlinarith [Real.log_lt_log (by norm_num : (0:ℝ) < 2) (show 2 < p by linarith)]
  have hr' : 0 < r p t := exp_pos _
  unfold tail
  rw [pow_succ, mul_assoc, sub_pos]
  apply mul_lt_mul_of_pos_left _ (pow_pos hr' h)
  nlinarith [(d_bound hp ht ht' h).2,
    mul_nonneg hr'.le (mul_nonneg ht.le (d_bound hp ht ht' (h+1)).1)]

theorem a_deriv (hH : 100 ≤ H t) (ht : 0 < t) (p : ℝ) (h : ℕ) :
    HasDerivAt (fun x => a p h (H x)) (3 * a p h (H t)/(H t+1+h)/t) t := by
  have hx : 0 < H t+1+h := by linarith
  have hd : HasDerivAt H (-t⁻¹) t := (Real.hasDerivAt_log ht.ne').neg
  have hd' := ((hd.add_const 1).add_const (h:ℝ)).fun_pow 3
  convert (hasDerivAt_const t (log p / p^2 * (p/2)^h)).div hd' (pow_ne_zero 3 hx.ne') using 1
  unfold a
  norm_num
  field_simp

theorem tail_deriv (ht : 0 < t) (ht' : t ≤ exp (-1000))
    (hne : a p h (H t) ≠ h * δ p) :
    HasDerivAt (tail p h) (-out p h t) t := by
  have hH := Hbound ht ht'
  have ha := a_deriv (by linarith : 100 ≤ H t) ht p h
  have hd : HasDerivAt (fun x => d p h (H x)) (-(dot p h (H t) / t)) t := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [dot,if_pos hl]
      refine (ha.const_sub (h * δ p)).congr_of_eventuallyEq ?_
      filter_upwards [ha.continuousAt.eventually (gt_mem_nhds hl)] with x hx
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hx))
    · rw [dot,if_neg hl.not_gt, zero_div, neg_zero]
      refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hl)] with x hx
      exact max_eq_right (sub_nonpos.mpr (le_of_lt hx))
  have hr : HasDerivAt (r p) (r p t * (-log p)) t := by
    convert ((((hasDerivAt_id' t).const_add 1).neg).mul_const (log p)).exp using 1
    simp [r,Pi.neg_apply]
  have hpw : HasDerivAt (fun x => r p x ^ h) (r p t ^ h * (-(h:ℝ)*log p)) t := by
    convert hr.fun_pow h using 1
    cases h with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,pow_succ]; ring
  convert hpw.mul (((hasDerivAt_id' t).mul hd).const_sub 1) using 1
  unfold out
  simp only [Pi.mul_apply]
  field_simp
  ring
end Farhi.Paper.Odd
