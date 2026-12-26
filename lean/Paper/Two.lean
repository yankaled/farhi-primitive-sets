import Paper.Constants
import Paper.OddLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §§5 and 10: exact cancellation of the discrete correction. -/
noncomputable section
open Real Filter Topology MeasureTheory
namespace Farhi.Paper.Binary

def F (x : ℝ) := ∫ u in Set.Ioi (1:ℝ), exp (-x*u) / u^2
def G (e H : ℝ) := (e+2*H)*log (e+2*H) - e*log e - 2*H*log (2*H)
def g (x : ℝ) := log x ^ 2
def adjusted (α e H : ℝ) := G e H - α*(g (H+e/2) - g H)
def B (α : ℝ) (e : ℕ) (t : ℝ) :=
  let x := b * e * t
  F x + b*t * exp (-x) * max (adjusted α e (Odd.H t)) 0

theorem GH {e H : ℝ} (he : 0 ≤ e) (hH : 0 < H) :
    HasDerivAt (G e) (2 * log (1+e/(2*H))) H := by
  have hd := (hasDerivAt_id' H).const_mul 2
  have hs := hd.const_add e
  have ha : 0 < e+2*H := by positivity
  have hb : 0 < 2*H := by positivity
  convert (((hs.mul (hs.log ha.ne')).sub_const (e * log e)).sub
    (hd.mul (hd.log hb.ne'))) using 1
  rw [show 1+e/(2*H) = (e+2*H)/(2*H) by field_simp; ring,
      log_div ha.ne' hb.ne']
  field_simp
  ring

theorem log_step {x : ℝ} (hx : 0 < x) :
    (x+1)*log (x+1)-x*log x ≤ log (x+1)+1 := by
  have hy : 0 < x+1 := by positivity
  have hh := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hh
  linarith

theorem base_cancel {e H : ℝ} (he : 0 ≤ e) (hH : 0 < H) :
    -2*log (2*H) ≤ deriv (G (e+1)) H - 2*(G (e+1) H - G e H) -
      2*(∫ u in e..e+1, log u) := by
  rw [(GH (by linarith : 0 ≤ e+1) hH).deriv,
    show 1+(e+1)/(2*H) = (e+2*H+1)/(2*H) by field_simp; ring,
    log_div (by positivity) (by positivity),integral_log]
  unfold G
  rw [show e+1+2*H = e+2*H+1 by ring]
  linarith [log_step (by positivity : 0 < e+2*H)]

theorem gderiv {x : ℝ} (hx : 0 < x) : HasDerivAt g (2*log x / x) x := by
  convert (Real.hasDerivAt_log hx.ne').fun_pow 2 using 1
  norm_num
  ring

/-- The tangent-line inequality at the right endpoint. -/
theorem gstep {x : ℝ} (hx : 3 ≤ x) :
    2*log (x+1/2)/(x+1/2) ≤ 2*(g (x+1/2)-g x) := by
  let y := x+1/2
  have hx' : 0 < x := by linarith
  have hy : 0 < y := by unfold y; linarith
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx').mpr (by linarith [exp_one_lt_d9])
  have hxy : x ≤ y := by unfold y; linarith
  have hf : DifferentiableOn ℝ g (Set.Icc x y) := fun z hz =>
    (gderiv (hx'.trans_le hz.1)).differentiableAt.differentiableWithinAt
  have hd : ∀ z ∈ interior (Set.Icc x y), 2*log y/y ≤ deriv g z := by
    intro z h
    have hz := interior_subset h
    have hz' := hx'.trans_le hz.1
    have h1 := hl.trans (Real.log_le_log hx' hz.1)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hy hz')
    rw [log_div hy.ne' hz'.ne', le_sub_iff_add_le,le_div_iff₀ hz'] at h2
    rw [(gderiv hz').deriv,div_le_div_iff₀ hy hz']
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h1)]
  have hm := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hf.continuousOn
    (hf.mono interior_subset) hd x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  rw [show y-x=1/2 by unfold y; ring] at hm
  change 2*log y/y ≤ 2*(g y-g x)
  linarith

theorem adjusted_deriv {α e H : ℝ} (he : 0 ≤ e) (hH : 0 < H) :
    HasDerivAt (adjusted α e)
      (deriv (G e) H - α*(2*log (H+e/2)/(H+e/2) - 2*log H/H)) H := by
  have hc := (gderiv (show 0 < H+e/2 by positivity)).comp H ((hasDerivAt_id' H).add_const (e/2))
  rw [mul_one] at hc
  exact (GH he hH).differentiableAt.hasDerivAt.sub ((hc.sub (gderiv hH)).const_mul α)

/-- The sign-sensitive extra gain at the next scale, before truncation. -/
theorem cancellation {α e H : ℝ} (he : 0 ≤ e) (hH : 3 ≤ H) (hα : 0 ≤ α) :
    -2*log (2*H) + α*(2*log H/H) ≤ deriv (adjusted α (e+1)) H -
      2*(adjusted α (e+1) H - adjusted α e H) - 2*(∫ u in e..e+1, log u) := by
  have hh : 0 < H := by linarith
  rw [(adjusted_deriv (α := α) (by linarith : 0 ≤ e+1) hh).deriv]
  unfold adjusted
  rw [show H+(e+1)/2=H+e/2+1/2 by ring]
  linarith only [base_cancel he hh,mul_le_mul_of_nonneg_left
    (gstep (by linarith : 3 ≤ H+e/2)) hα]
end Farhi.Paper.Binary
