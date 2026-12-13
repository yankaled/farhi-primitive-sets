import Farhi.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The extra incoming mass at odd composites. Convexity at a midpoint
suffices after splitting a composite into two nontrivial factors. -/
noncomputable section
namespace Farhi
open Real Set

private def K (x : ℝ) := (x-2) * exp x + x + 2

private theorem K_deriv (x : ℝ) :
    HasDerivAt K ((x-1)*exp x + 1) x := by
  have h := ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
    (hasDerivAt_id' x)).add_const 2
  convert h using 1
  ring

private theorem K_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ K x := by
  have hm : MonotoneOn K (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (K_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (K_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(K_deriv y).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
    linarith
  have h0 : K 0 = 0 := by norm_num [K]
  exact h0 ▸ hm (self_mem_Ici) hx hx

def phi (x : ℝ) := x / (exp x - 1)
private def phi' (x : ℝ) := (exp x - 1 - x*exp x) / (exp x - 1)^2

private theorem phi_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt phi (phi' x) x := by
  have hne := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  simpa only [phi, phi', one_mul] using
    (hasDerivAt_id' x).div ((Real.hasDerivAt_exp x).sub_const 1) hne

private theorem phi_deriv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi' (exp x * K x / (exp x - 1)^3) x := by
  have hne := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  have he := (Real.hasDerivAt_exp x).sub_const 1
  have h := (he.sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_exp x))).div
    (he.pow 2) (pow_ne_zero 2 hne)
  convert h using 1
  unfold K
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem phi_convex : ConvexOn ℝ (Ioi 0) phi := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := phi') (f'' := fun x => exp x * K x / (exp x - 1)^3)
    (fun x hx => (phi_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (phi_deriv (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (phi_deriv2 (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (K_nonneg hp.le))
    (pow_nonneg (sub_nonneg.mpr (one_lt_exp_iff.mpr hp).le) _)

theorem phi_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+b) * exp (-((a+b)/2)) ≤ phi a + phi b := by
  have h := phi_convex.2 (show a ∈ Ioi 0 from ha) (show b ∈ Ioi 0 from hb)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * a + 1 / 2 * b = (a+b)/2 by ring] at h
  have hl : (a+b)/2 * exp (-((a+b)/2)) ≤ phi ((a+b)/2) := by
    rw [exp_neg, ← div_eq_mul_inv, phi]
    exact div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) (by linarith)
  linarith

end Farhi
