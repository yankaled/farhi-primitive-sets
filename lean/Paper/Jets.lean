import Paper.Harmonic
/-! The two parameter derivatives on the penultimate page of §9.
The factor 2^k has already been absorbed in coef. -/
noncomputable section
open Real
namespace Farhi.Paper.Layers

theorem de (x : ℝ) : HasDerivAt (fun a => exp (-a*b)) (exp (-x*b)*(-b)) x := by
  convert (((hasDerivAt_id' x).neg.mul_const b).exp) using 1
  simp

theorem dcoef (k : ℕ) (x : ℝ) :
    deriv (coef k) x = exp (-x*b)*(-b) * c k x + exp (-x*b) * deriv (c k) x := by
  have hd : DifferentiableAt ℝ (c k) x := by unfold c; fun_prop
  exact ((de x).mul hd.hasDerivAt).deriv

theorem log_over_square (k : ℕ) :
    -deriv (coef k) 2 = ((k:ℝ)+1)/4 * (b+1-H (k+1)) := by
  have he : exp (-2*b) = 1/4 := by
    rw [show -2*b= -(b+b) by ring, Real.exp_neg, Real.exp_add,b,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [dcoef,he,dc2,c2]
  ring

theorem square_log_over_linear (k : ℕ) :
    deriv (deriv (coef k)) 1 = 1/2 * ((b-H k)^2-H2 k) := by
  have h1 : HasDerivAt (c k) (H k) 1 := by
    rw [← dc1]
    exact DifferentiableAt.hasDerivAt (by unfold c; fun_prop)
  have hh := (((de 1).mul_const (-b)).mul h1).add ((de 1).mul (ddc1 k))
  have he : exp (-1*b) = 1/2 := by
    rw [neg_one_mul, Real.exp_neg, b, Real.exp_log (by norm_num : (0:ℝ)<2), one_div]
  rw [funext (dcoef k)]
  convert hh.deriv using 1
  simp only [dc1,c1,he]
  ring
end Farhi.Paper.Layers
