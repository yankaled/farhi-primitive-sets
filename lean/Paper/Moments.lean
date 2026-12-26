import Paper.Constants
import Mathlib.NumberTheory.Harmonic.GammaDeriv
/-! The two moments of the exponential distribution used in §§5 and 7. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper

theorem gamma_moment {s : ℂ} (hs : 0 < s.re) :
    deriv Complex.Gamma s =
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * (Real.log t * Real.exp (-t) : ℂ) := by
  apply HasDerivAt.deriv
  refine (Complex.hasDerivAt_GammaIntegral hs).congr_of_eventuallyEq ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  exact Complex.Gamma_eq_integral hz

theorem moment_zero : (∫ u : ℝ in Ioi 0, log u * exp (-u)) = -γ := by
  have h := gamma_moment (s := 1) (by simp)
  rw [Complex.hasDerivAt_Gamma_one.deriv] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [γ] using h.symm

theorem moment_one : (∫ u : ℝ in Ioi 0, u * (log u * exp (-u))) = 1-γ := by
  have h := gamma_moment (s := 1+1) (by norm_num)
  have hd : deriv Complex.Gamma (1+1) = 1-γ := by
    simpa [γ,harmonic,sub_eq_add_neg,add_comm] using (Complex.hasDerivAt_Gamma_nat 1).deriv
  rw [hd] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa using h.symm
end Farhi.Paper
