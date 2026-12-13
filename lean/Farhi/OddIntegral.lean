import Farhi.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-sided quadrature bounds for an inverse power

On an interval of length two the integral is bounded below by twice
the value at the midpoint and above by the sum of the endpoint values.
The tangent inequality follows from the elementary exponential and
logarithm inequalities.
-/

noncomputable section
open Set MeasureTheory intervalIntegral
namespace Farhi

private theorem power_tangent {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : a ≤ 0) :
    x ^ a + (x ^ a * a / x) * (y - x) ≤ y ^ a := by
  have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) ha
  have he := (add_le_add_left h 1).trans (Real.add_one_le_exp _)
  rw [← Real.rpow_def_of_pos (div_pos hy hx), Real.div_rpow hy.le hx.le] at he
  have hm := (le_div_iff₀ (Real.rpow_pos_of_pos hx a)).mp he
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm, congrArg (fun z => x ^ a * a * z) (mul_inv_cancel₀ hx.ne')]

private theorem power_chord {x y a : ℝ} (hx : 0 < x) (hy : y ∈ Icc x (x + 2))
    (ha : a ≤ 0) :
    2 * y ^ a ≤ (x + 2 - y) * x ^ a + (y - x) * (x + 2) ^ a := by
  have hy' := hx.trans_le hy.1
  have h1 := power_tangent hy' hx ha
  have h2 := power_tangent hy' (show 0 < x + 2 by linarith) ha
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy.1)]

private theorem symmetric_power {x y a : ℝ} (hx : 0 < x) (hy : y ∈ Icc x (x + 2))
    (ha : a ≤ 0) :
    2 * (x + 1) ^ a ≤ y ^ a + (2 * x + 2 - y) ^ a ∧
      y ^ a + (2 * x + 2 - y) ^ a ≤ x ^ a + (x + 2) ^ a := by
  have hz : 2 * x + 2 - y ∈ Icc x (x + 2) := by
    constructor <;> linarith [hy.1, hy.2]
  constructor
  · have h1 : 0 < x + 1 := by linarith
    linarith only [power_tangent h1 (hx.trans_le hy.1) ha,
      power_tangent h1 (hx.trans_le hz.1) ha]
  linarith only [power_chord hx hy ha, power_chord hx hz ha]

/-- Midpoint and trapezoid inequalities on the interval `[x, x + 2]`. -/
theorem power_quadrature {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    2 * (x + 1) ^ (-(1 + t)) ≤ (x ^ (-t) - (x + 2) ^ (-t)) / t ∧
    (x ^ (-t) - (x + 2) ^ (-t)) / t ≤ x ^ (-(1 + t)) + (x + 2) ^ (-(1 + t)) := by
  let a := -(1 + t)
  let f := fun y : ℝ => y ^ a
  have ha : a ≤ 0 := by unfold a; linarith
  have hab : x ≤ x + 2 := by linarith
  have hne : (0 : ℝ) ∉ uIcc x (x + 2) := by
    rw [uIcc_of_le hab]
    exact fun h => hx.not_ge h.1
  have hd1 : 2 * x + 2 - x = x + 2 := by ring
  have hd2 : 2 * x + 2 - (x + 2) = x := by ring
  have hi : IntervalIntegrable f volume x (x + 2) := intervalIntegrable_rpow (.inr hne)
  have hj := (hi.comp_sub_left (2 * x + 2)).symm
  rw [hd1, hd2] at hj
  have hlow := integral_mono_on hab (intervalIntegral.intervalIntegrable_const (c := 2 * (x + 1) ^ a))
    (hi.add hj) (fun y hy => (symmetric_power hx hy ha).1)
  have hupp := integral_mono_on hab (hi.add hj)
    (intervalIntegral.intervalIntegrable_const (c := x ^ a + (x + 2) ^ a))
    (fun y hy => (symmetric_power hx hy ha).2)
  have he : (∫ y in x..(x+2), f y) = (x ^ (-t) - (x + 2) ^ (-t)) / t := by
    unfold f
    rw [integral_rpow (Or.inr ⟨show a ≠ -1 by unfold a; linarith, hne⟩),
      show a + 1 = -t by unfold a; ring, div_neg, ← neg_div, neg_sub]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    integral_comp_sub_left f, hd1, hd2, he] at hlow hupp
  unfold a at hlow hupp
  constructor <;> linarith

end Farhi
