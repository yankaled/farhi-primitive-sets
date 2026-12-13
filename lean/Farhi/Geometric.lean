import Farhi.Basic
import Mathlib.Analysis.PSeries

/-!
# Two telescoping estimates on a geometric partition

Use the points `t r = δ z^r`. The exponential estimate bounds our finite
quadrature from above. The power estimate bounds the same quadrature from
below when the integrand is the Dirichlet series.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Grid

def t (δ z : ℝ) (r : ℕ) := δ * z^r
def gap (δ z : ℝ) (r : ℕ) := t δ z r - t δ z (r+1)

variable {δ z : ℝ}

@[simp] theorem t_zero (δ z : ℝ) : t δ z 0 = δ := by simp [t]

theorem t_succ (δ z : ℝ) (r : ℕ) : t δ z (r+1) = t δ z r * z := by
  simp [t, pow_succ, mul_assoc]

theorem t_pos (hδ : 0 < δ) (hz : 0 < z) (r : ℕ) : 0 < t δ z r := by
  unfold t
  positivity

theorem t_le (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) : t δ z r ≤ δ :=
  mul_le_of_le_one_right hδ.le (pow_le_one₀ hz.le hz'.le)

theorem t_lim (δ : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Tendsto (t δ z) atTop (𝓝 0) := by
  simpa only [t, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz').const_mul δ

theorem gap_pos (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) :
    0 < gap δ z r := by
  rw [gap, t_succ, ← mul_one (t δ z r)] -- simplify after factoring
  simpa using sub_pos.mpr (mul_lt_of_lt_one_right (t_pos hδ hz r) hz')

theorem gap_sum (δ z : ℝ) (N : ℕ) :
    ∑ r ∈ range N, gap δ z r = δ - t δ z N := by
  unfold gap
  rw [sum_range_sub', t_zero]

private theorem exp_step {a : ℝ} (δ z : ℝ) (r : ℕ) :
    a * (gap δ z r * Real.exp (-t δ z r * a)) ≤
      Real.exp (-t δ z (r+1) * a) - Real.exp (-t δ z r * a) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (gap δ z r * a))
    (Real.exp_pos (-t δ z r * a)).le
  rw [← Real.exp_add, show gap δ z r * a + -t δ z r * a =
    -t δ z (r+1) * a by unfold gap; ring] at h
  linarith

theorem exp_sum_le (hδ : 0 < δ) (hz : 0 < z) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ r ∈ range N, gap δ z r * Real.exp (-t δ z r * a)) ≤ 1 / a := by
  rw [le_div_iff₀ ha, mul_comm, mul_sum]
  refine le_trans (sum_le_sum fun r _ => exp_step (a := a) δ z r) ?_
  rw [sum_range_sub (fun r => Real.exp (-t δ z r * a))]
  have he : Real.exp (-t δ z N * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (t_pos hδ hz N).le) ha.le)
  exact (sub_le_self _ (Real.exp_pos _).le).trans he

private theorem small_gap (hz : 0 < z) (hz' : z < 1) :
    z * (1 - z ^ (1-z)) ≤ (1-z)^2 := by
  rw [Real.rpow_def_of_pos hz]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hz.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hz.ne'] at h
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz'.le),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log z * (1-z))) hz.le]

private theorem power_step (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) :
    z * (t δ z r ^ (1-z) - t δ z (r+1) ^ (1-z)) ≤
      (1-z) * (gap δ z r * t δ z r ^ (-z)) := by
  have ht := t_pos hδ hz r
  rw [gap, t_succ, Real.mul_rpow ht.le hz.le]
  have hpow : t δ z r ^ (1-z) = t δ z r * t δ z r ^ (-z) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  rw [hpow]
  have h := mul_le_mul_of_nonneg_right (small_gap hz hz') (show
    0 ≤ t δ z r * t δ z r ^ (-z) by positivity)
  linarith only [h]

theorem power_sum_ge (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (N : ℕ) :
    z * (δ ^ (1-z) - t δ z N ^ (1-z)) ≤
      (1-z) * ∑ r ∈ range N, gap δ z r * t δ z r ^ (-z) := by
  have h := sum_le_sum (s := range N) fun r _ => power_step hδ hz hz' r
  rw [← mul_sum, ← mul_sum, sum_range_sub' (fun r => t δ z r ^ (1-z)), t_zero] at h
  exact h

end Farhi.Grid
