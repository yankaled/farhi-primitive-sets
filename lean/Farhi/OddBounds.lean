import Farhi.OddEuler
import Farhi.OddIntegral
import Farhi.LogBounds
import Farhi.EnvelopeDefs

/-!
# Bounds for the odd zeta factor

Sum the quadrature inequalities over intervals of length two.
The upper estimate uses intervals starting at 4, and the lower
estimate uses intervals starting at 5.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi
namespace Quadrature

variable {t a : ℝ}

def powerDiff (a t : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + a) ^ (-t) - (2 * (k : ℝ) + a + 2) ^ (-t)) / t

theorem powerDiff_hasSum (ha : 0 < a) (ht : 0 < t) :
    HasSum (powerDiff a t) (a ^ (-t) / t) := by
  have hpos (k : ℕ) : 0 ≤ powerDiff a t k := by
    apply div_nonneg _ ht.le
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  let f := fun k : ℕ => (2 * (k : ℝ) + a) ^ (-t)
  have he (N : ℕ) : (∑ k ∈ range N, powerDiff a t k) = (a ^ (-t) - f N) / t := by
    calc
      _ = ∑ k ∈ range N, (f k - f (k+1)) / t := by
        refine sum_congr rfl fun k _ => ?_
        unfold f powerDiff
        rw [Nat.cast_add, Nat.cast_one, show 2 * ((k : ℝ) + 1) + a = 2 * k + a + 2 by ring]
      _ = _ := by rw [← sum_div, sum_range_sub' f]; simp [f]
  have hlim : Tendsto f atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht).comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  simp_rw [he]
  simpa only [sub_zero] using ((hlim.const_sub (a ^ (-t))).div_const t)

theorem tail_hasSum (ht : 0 < t) :
    HasSum (fun k : ℕ => oddTerm t (k+2)) (oddZ t - (1 + (3:ℝ) ^ (-t) / 3)) := by
  have h := (hasSum_nat_add_iff' 2).mpr (oddTerm_summable ht).hasSum
  have h0 : oddTerm t 0 = 1 := by simp [oddTerm]
  have h1 : oddTerm t 1 = (3:ℝ) ^ (-t) / 3 := by
    rw [oddTerm_eq, show -(1+t) = -t - 1 by ring]
    norm_num
    rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0)]
  simpa [oddZ, sum_range_succ, h0, h1] using h

theorem tail_eq (t : ℝ) (k : ℕ) :
    oddTerm t (k + 2) = (2 * (k : ℝ) + 5) ^ (-(1 + t)) := by
  rw [oddTerm_eq]
  push_cast
  congr 1
  ring

theorem tail_upper (ht : 0 < t) :
    oddZ t ≤ 1 + (3 : ℝ) ^ (-t) / 3 + (4 : ℝ) ^ (-t) / (2*t) := by
  have h (k : ℕ) : 2 * oddTerm t (k+2) ≤ powerDiff 4 t k := by
    rw [tail_eq, show 2 * (k : ℝ) + 5 = 2 * k + 4 + 1 by ring]
    exact (power_quadrature (show 0 < 2 * (k : ℝ) + 4 by positivity) ht).1
  have hs := hasSum_le h ((tail_hasSum ht).mul_left 2)
    (powerDiff_hasSum (by norm_num : (0:ℝ) < 4) ht)
  rw [show (4 : ℝ) ^ (-t) / (2*t) = (4 : ℝ) ^ (-t) / t / 2 by ring]
  linarith only [hs]

theorem tail_lower (ht : 0 < t) :
    1 + (3 : ℝ) ^ (-t) / 3 + (1/(2*t) + 1/10) * (5 : ℝ) ^ (-t) ≤ oddZ t := by
  let f := fun k : ℕ => oddTerm t (k + 2)
  have hf : HasSum f (oddZ t - (1 + (3:ℝ) ^ (-t) / 3)) := tail_hasSum ht
  have h (k : ℕ) : powerDiff 5 t k ≤ f k + f (k+1) := by
    unfold f
    rw [tail_eq, tail_eq, Nat.cast_add, Nat.cast_one,
      show 2 * ((k:ℝ) + 1) + 5 = 2 * k + 5 + 2 by ring]
    exact (power_quadrature (show 0 < 2 * (k : ℝ) + 5 by positivity) ht).2
  have hs := hasSum_le h (powerDiff_hasSum (by norm_num : (0:ℝ) < 5) ht)
    (hf.add ((hasSum_nat_add_iff' 1).mpr hf))
  have h0 : f 0 = (5:ℝ) ^ (-t) / 5 := by
    unfold f
    rw [tail_eq, Nat.cast_zero, mul_zero, zero_add, show -(1+t) = -t - 1 by ring,
      Real.rpow_sub_one (by norm_num : (5:ℝ) ≠ 0)]
  rw [sum_range_one, h0] at hs
  rw [show (1 / (2 * t) + 1 / 10) * (5:ℝ) ^ (-t) =
    (5:ℝ) ^ (-t) / t / 2 + (5:ℝ) ^ (-t) / 10 by ring]
  linarith only [hs]

theorem exp_le {x b : ℝ} (hx : 0 < x) (hb : Real.log x ≤ b) (ht : 0 < t) :
    Real.exp (-b * t) ≤ x ^ (-t) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb ht.le]

theorem le_exp {x b : ℝ} (hx : 0 < x) (hb : b ≤ Real.log x) (ht : 0 < t) :
    x ^ (-t) ≤ Real.exp (-b * t) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb ht.le]

end Quadrature

theorem oddZ_le_Zplus {t : ℝ} (ht : 0 < t) : oddZ t ≤ Zplus t := by
  refine (Quadrature.tail_upper ht).trans ?_
  have h3 := Quadrature.le_exp (by norm_num) log_three_gt.le ht
  have h4 := Quadrature.le_exp (by norm_num) log_four_gt.le ht
  unfold Zplus
  gcongr

theorem Zminus_le_oddZ {t : ℝ} (ht : 0 < t) : Zminus t ≤ oddZ t := by
  refine le_trans ?_ (Quadrature.tail_lower ht)
  have h3 := Quadrature.exp_le (by norm_num) log_three_lt.le ht
  have h5 := Quadrature.exp_le (by norm_num) log_five_lt.le ht
  unfold Zminus
  gcongr

theorem Zminus_pos {t : ℝ} (ht : 0 < t) : 0 < Zminus t := by
  unfold Zminus
  positivity

end Farhi
