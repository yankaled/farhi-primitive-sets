import Farhi.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary logarithm bounds

Compare an integer power with a nearby power of two. Applying
`log x ≤ x - 1` to the ratio and its reciprocal gives two rational
bounds in terms of the known bounds for the logarithm of two.
-/

namespace Farhi

theorem log_ratio_le {x : ℝ} (hx : 0 < x) (k m : ℕ) :
    (k : ℝ) * Real.log x - (m : ℝ) * Real.log 2 ≤ x ^ k / (2 : ℝ) ^ m - 1 := by
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_ratio_ge {x : ℝ} (hx : 0 < x) (k m : ℕ) :
    (m : ℝ) * Real.log 2 - (k : ℝ) * Real.log x ≤ (2 : ℝ) ^ m / x ^ k - 1 := by
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_three_gt : 1.09 < Real.log 3 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 3) 12 19
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem log_three_lt : Real.log 3 < 1.10 := by
  have h := log_ratio_le (by norm_num : (0 : ℝ) < 3) 12 19
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem log_four_gt : 1.38 < Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

theorem log_five_lt : Real.log 5 < 1.61 := by
  have h := log_ratio_le (by norm_num : (0 : ℝ) < 5) 3 7
  norm_num at h
  linarith [Real.log_two_lt_d9]

end Farhi
