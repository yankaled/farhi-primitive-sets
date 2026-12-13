import Farhi.CrossJ
import Farhi.CrossEuler
import Farhi.CrossIntegral
import Farhi.OddEnvelope

/-!
# A certified enclosure of the prime crossing

The odd Euler product is squeezed between elementary functions. After
taking logarithms, the same baseline term occurs at both endpoints.
The error bounds use only eight terms of the baseline series and five
small odd primes, with rigorous bounds for both tails.
-/

noncomputable section
namespace Farhi
namespace Cross
open Transform

private def correction (a c t : ℝ) := c * decay a t * (1 - x t)

private theorem corr_int {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (c : ℝ) :
    Integral (fun t => decay h t * correction a c t)
      (c * (1 / (h+a) - 1 / (h+a+1))) := by
  have hs := add_pos hh ha
  refine (((basic_int hs).sub (basic_int (show 0 < h+a+1 by positivity))).scale c).congr
    (fun t => ?_) rfl
  rw [correction, decay_one, decay_add]
  ring

private theorem logarithm_lower {t : ℝ} (ht : 0 < t) :
    -Real.log (1 - x t ^ 2) + correction 1.10 0.255 t ≤ Real.log (oddZ t) := by
  have hx := x_pos t
  have hx' := x_lt ht
  have hv : 0 < 1 - x t ^ 2 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  have hc : correction 1.10 0.255 t < 1 := by
    have h1 : decay 1.10 t < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by norm_num) ht)
    have h2 : 0 < decay 1.10 t := Real.exp_pos _
    unfold correction
    nlinarith
  have he : Ustar t = (1 - x t^2) * (1 - correction 1.10 0.255 t) := by
    norm_num [Ustar, x, correction, decay]
  have h := Real.log_le_log (one_div_pos.mpr (oddZ_pos ht)) (inv_le_Ustar ht)
  rw [one_div, Real.log_inv, he, Real.log_mul hv.ne' (sub_pos.mpr hc).ne'] at h
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hc)]

private theorem logarithm_upper {t : ℝ} (ht : 0 < t) :
    Real.log (oddZ t) ≤ -Real.log (1 - x t ^ 2) + correction 1 (12/37) t := by
  have hx := x_pos t
  have hx' := x_lt ht
  have hv : 0 < 1 - x t ^ 2 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  let u := 0.3 * x t * (1 - x t)
  have hu : 0 ≤ u := by unfold u; exact mul_nonneg (by positivity) (sub_nonneg.mpr hx'.le)
  have hu' : 37/40 ≤ 1-u := by unfold u; nlinarith [sq_nonneg (x t - 1/2)]
  have hp : 0 < 1-u := lt_of_lt_of_le (by norm_num) hu'
  have he : V (Real.exp (-t)) = (1 - x t^2) * (1-u) := by
    unfold V u x
    ring
  have hV : 0 < V (Real.exp (-t)) := he.symm ▸ mul_pos hv hp
  have h := Real.log_le_log hV (V_le_inv ht)
  rw [one_div, Real.log_inv, he, Real.log_mul hv.ne' hp.ne'] at h
  have hlog : -Real.log (1-u) ≤ correction 1 (12/37) t := by
    have h₀ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h₀
    calc
      _ ≤ (1-u)⁻¹ - 1 := h₀
      _ = u / (1-u) := by field_simp; ring
      _ ≤ u / (37/40) := by gcongr
      _ = _ := by
        have he' : decay 1 t = x t := by simp [decay, x]
        rw [correction, he']
        unfold u
        ring
  linarith

private theorem two_int {h : ℝ} (hh : 0 < h) :
    Integral (fun t => decay h t * q 2 t) ((1/2) * (1/(h + Real.log 2))) := by
  simpa using q_int Nat.prime_two hh 1

theorem crossing_left_aux : 1 < piSum 0.78 := by
  have hh : (0 : ℝ) < 0.78 := by norm_num
  have h := (((two_int hh).add ((J_int hh.le).add
    (corr_int hh (by norm_num : (0 : ℝ) < 1.10) 0.255))).sub R_int).le
      (prime_int hh.le) (by
        intro t ht
        have hlo := logarithm_lower ht
        have hp := prime_lower ht
        rw [← mul_add, ← mul_add, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  have h2 : 1 / ((0.78 : ℝ) + 0.693148) ≤ 1 / (0.78 + Real.log 2) := by
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    gcongr
    linarith [Real.log_two_lt_d9]
  linarith only [h, h2, J_lower, R_upper]

theorem crossing_right_aux : piSum 0.90 < 1 := by
  have hh : (0 : ℝ) < 0.90 := by norm_num
  have h := (prime_int hh.le).le (((two_int hh).add ((J_int hh.le).add
    (corr_int hh (by norm_num : (0 : ℝ) < 1) (12/37)))).sub
      ((q_int Nat.prime_three hh 2).scale (1/2))) (by
        intro t ht
        have hup := logarithm_upper ht
        have hp := prime_upper ht
        rw [← mul_add, ← mul_add, mul_left_comm (1/2 : ℝ), ← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  push_cast at h
  have h2 : 1 / ((0.90 : ℝ) + Real.log 2) ≤ 1 / (0.90 + 0.693) := by
    gcongr
    linarith [Real.log_two_gt_d9]
  have h3 : 1 / ((0.90 : ℝ) + 2 * 1.10) ≤ 1 / (0.90 + 2 * Real.log 3) := by
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    gcongr
    exact log_three_lt.le
  linarith only [h, h2, h3, J_upper]

end Cross

theorem crossing_left : 1 < piSum 0.78 := Cross.crossing_left_aux

theorem crossing_right : piSum 0.90 < 1 := Cross.crossing_right_aux

theorem crossing_enclosed : ∃ t, 0.78 < t ∧ t < 0.90 ∧ piSum t = 1 :=
  crossing crossing_left crossing_right

end Farhi
