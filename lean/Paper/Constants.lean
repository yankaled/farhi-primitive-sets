import Paper.Recurrence
import Farhi.Main
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The constants and prime series in §§1,6–8. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper
abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}
def term (p : OddPrime) := log p.val / ((p.val-1:ℝ)*(p.val-2:ℝ))
def So := ∑' p : OddPrime, term p
def b := log 2
def γ := Real.eulerMascheroniConstant
def κ := γ + b
def Cstar := -2*κ + 2*So - 3*b - 2*b*log (2*b)
def beta0 := -2*κ - b*(1+2*γ+2*log (2*b))
def betaStar := beta0 + 2*So
def shift := 2*b*(1-γ)
def Xi2 := 2*κ-2*So

theorem shift_pos : 0 < shift := mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1:ℝ)<2))) (sub_pos.mpr (Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)))
theorem b_pos : 0 < b := Real.log_pos (by norm_num)
theorem constants : Cstar = betaStar - shift := by unfold Cstar betaStar beta0 shift; ring
theorem abel_coefficient (β : ℝ) :
    2*b+4*b*(log (2*b)+γ)+2*β+2*Xi2 = 2*(β-betaStar) := by
  unfold Xi2 betaStar beta0
  ring

theorem p3 (p : OddPrime) : (3:ℝ) ≤ p.val := by exact_mod_cast p.property.2

theorem term_bounds (p : OddPrime) :
    0 < log p.val / (p.val:ℝ)^2 ∧ log p.val / (p.val:ℝ)^2 ≤ term p ∧
    term p ≤ 10 * w 0 p.val := by
  have h3 := p3 p
  have h2 : 0 < (p.val:ℝ)-2 := by linarith
  have h1 : 0 < (p.val:ℝ)-1 := by linarith
  have h0 : 0 < (p.val:ℝ) := by linarith
  have hl := Real.log_pos (show (1:ℝ) < p.val by linarith)
  have hu := Real.quadratic_le_exp_of_nonneg hl.le
  rw [Real.exp_log h0] at hu
  refine ⟨by positivity,?_,?_⟩
  · unfold term
    gcongr
    nlinarith
  · unfold term w
    rw [add_zero]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (log p.val)^2 ≤ 2*p.val by linarith) h0.le,
      mul_nonneg (sub_nonneg.mpr h3) (show (0:ℝ) ≤ p.val-3 by linarith)]

theorem So_summable : Summable term := by
  let e := fun p : OddPrime => (⟨p.val,p.property.1⟩ : primes)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun a : primes => a.val) h)
  have hs := ((prime_summable (le_refl (0:ℝ))).comp_injective he).mul_left 10
  exact hs.of_nonneg_of_le (fun p => (term_bounds p).1.le.trans (term_bounds p).2.1)
    (fun p => (term_bounds p).2.2)
end Farhi.Paper
