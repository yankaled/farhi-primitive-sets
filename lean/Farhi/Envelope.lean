import Farhi.EnvelopeDefs
import Farhi.Taylor

/-!
# Reciprocal odd-zeta envelope certificates

Use `x = t / 100`, so the Taylor bases are integers. For each of the
three inequalities Lean checks the coefficient test and verifies the
polynomial identity after clearing the factor `2t` and denominators.
-/

noncomputable section
namespace Farhi
open Taylor

private def termsV : List Term := [
  ⟨500, 0, 1800⟩,
  ⟨491, 0, -2000⟩,
  ⟨462, -30, 0⟩,
  ⟨400, 0, 4200⟩,
  ⟨391, 0, 600⟩,
  ⟨362, 9, 0⟩,
  ⟨300, 0, -1800⟩,
  ⟨291, 0, 1400⟩,
  ⟨262, 21, 0⟩,
  ⟨200, 0, 1800⟩,
  ⟨191, 0, -600⟩,
  ⟨162, -9, 0⟩,
  ⟨91, 0, 600⟩,
  ⟨62, 9, 0⟩]

private theorem checkV : valid 500 termsV = true := by decide +kernel

private theorem identityV (x : ℝ) (hx : 0 < x) :
    total termsV (poly x) = 6000 * x * (1 - V (Real.exp (-(100*x))) * Zplus (100*x)) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h109 : Real.exp (-1.09*(100*x)) = Real.exp (-x)^109 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h138 : Real.exp (-1.38*(100*x)) = Real.exp (-x)^138 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold V Zplus
  rw [h100, h109, h138]
  norm_num only [termsV, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem V_le {t : ℝ} (ht : 0 < t) : V (Real.exp (-t)) * Zplus t ≤ 1 := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 500 ≤ 600) checkV hx.le
  rw [identityV _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private def termsU : List Term := [
  ⟨490, 0, 400⟩,
  ⟨439, 6, 120⟩,
  ⟨400, 0, -1800⟩,
  ⟨300, 0, 1200⟩,
  ⟨290, 0, -600⟩,
  ⟨239, -9, -180⟩,
  ⟨200, 0, -600⟩,
  ⟨190, 0, 400⟩,
  ⟨139, 6, 120⟩,
  ⟨90, 0, -200⟩,
  ⟨39, -3, -60⟩]

private theorem checkU : valid 490 termsU = true := by decide +kernel

private theorem identityU (x : ℝ) (hx : 0 < x) :
    total termsU (poly x) = 1200 * x * (U (Real.exp (-(100*x))) * Zminus (100*x) - 1) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h110 : Real.exp (-1.10*(100*x)) = Real.exp (-x)^110 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h161 : Real.exp (-1.61*(100*x)) = Real.exp (-x)^161 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold U Zminus
  rw [h100, h110, h161]
  norm_num only [termsU, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem U_ge {t : ℝ} (ht : 0 < t) : 1 ≤ U (Real.exp (-t)) * Zminus t := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 490 ≤ 600) checkU hx.le
  rw [identityU _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private def termsUstar : List Term := [
  ⟨490, 0, 9400⟩,
  ⟨439, 600, 12000⟩,
  ⟨400, 0, -120000⟩,
  ⟨390, 0, 30600⟩,
  ⟨380, 0, -10200⟩,
  ⟨329, -153, -3060⟩,
  ⟨290, 0, -9400⟩,
  ⟨280, 0, 10200⟩,
  ⟨239, -600, -12000⟩,
  ⟨229, 153, 3060⟩,
  ⟨190, 0, -30600⟩,
  ⟨180, 0, 10200⟩,
  ⟨129, 153, 3060⟩,
  ⟨80, 0, -10200⟩,
  ⟨29, -153, -3060⟩]

private theorem checkUstar : valid 490 termsUstar = true := by decide +kernel

private theorem identityUstar (x : ℝ) (hx : 0 < x) :
    total termsUstar (poly x) = 120000 * x * (Ustar (100*x) * Zminus (100*x) - 1) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h110 : Real.exp (-1.10*(100*x)) = Real.exp (-x)^110 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h161 : Real.exp (-1.61*(100*x)) = Real.exp (-x)^161 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold Ustar Zminus
  rw [show (-1.1 : ℝ) = -1.10 by norm_num]
  rw [h100, h110, h161]
  norm_num only [termsUstar, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem Ustar_ge {t : ℝ} (ht : 0 < t) : 1 ≤ Ustar t * Zminus t := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 490 ≤ 600) checkUstar hx.le
  rw [identityUstar _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

end Farhi
