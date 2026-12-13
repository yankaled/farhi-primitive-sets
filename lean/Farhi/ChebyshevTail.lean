import Farhi.LogBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Primorial

/-!
# A finite weighted prime tail

Use the elementary Chebyshev estimate from the bound on the primorial.
Represent the weight at `q` as a tail integral of `K`, so that summation
over primes first inserts the Chebyshev function. The antiderivative
of the resulting majorant is a logarithm. The limiting constant
`log 4 * log 2` is strictly below one.
-/

noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace Farhi
namespace ChebyshevTail

variable {s x a : ℝ} {p : ℕ}

/-- An elementary estimate for any finite subset of the primes up to `x`. -/
theorem cutoff (hx : 0 ≤ x) (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q ∧ (q : ℝ) ≤ x) :
    ∑ q ∈ Q, Real.log q ≤ Real.log 4 * x := by
  let T := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  have hsub : Q ⊆ T := by
    intro q h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff hx).mpr (hq q h).2)), (hq q h).1⟩
  have hprime : ∀ q ∈ T, Nat.Prime q := fun _ h => (mem_filter.mp h).2
  calc
    _ ≤ ∑ q ∈ T, Real.log q :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
        Real.log_nonneg (by exact_mod_cast (hprime q hq).one_le))
    _ = Real.log (primorial ⌊x⌋₊) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod (by
        intro q hq
        exact_mod_cast (hprime q hq).ne_zero)]
    _ ≤ Real.log ((4 : ℝ) ^ ⌊x⌋₊) :=
      Real.log_le_log (by exact_mod_cast primorial_pos _) (by exact_mod_cast primorial_le_four_pow _)
    _ ≤ _ := by
      rw [Real.log_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Real.log_nonneg (by norm_num))

def H (s x : ℝ) := Real.log (1 + s / Real.log x)
def D (s x : ℝ) := s / Real.log x / (s + Real.log x) / x
def K (s x : ℝ) := D s x / x * (1 + 1 / Real.log x + 1 / (s + Real.log x))

theorem D_nonneg (hs : 0 < s) (hx : 1 < x) : 0 ≤ D s x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  unfold D
  positivity

theorem K_nonneg (hs : 0 < s) (hx : 1 < x) : 0 ≤ K s x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hd := D_nonneg hs hx
  unfold K
  positivity

theorem H_deriv (hs : 0 < s) (hx : 1 < x) :
    HasDerivAt (fun y => -H s y) (D s x) x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hdiv := (hasDerivAt_const x s).div (Real.hasDerivAt_log hx'.ne') h.ne'
  have hne : 1 + s / Real.log x ≠ 0 := by positivity
  convert ((hdiv.const_add 1).log hne).neg using 1
  unfold D
  simp only [Pi.div_apply]
  field_simp
  ring

theorem D_deriv (hs : 0 < s) (hx : 1 < x) :
    HasDerivAt (fun y => -D s y) (K s x) x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hlog := Real.hasDerivAt_log hx'.ne'
  have hdiv := (hasDerivAt_const x s).div hlog h.ne'
  have hne : s + Real.log x ≠ 0 := by positivity
  convert (((hdiv.div (hlog.const_add s) hne).div (hasDerivAt_id' x) hx'.ne')).neg using 1
  unfold K D
  simp only [Pi.div_apply]
  field_simp
  ring

theorem H_limit (s : ℝ) : Tendsto (fun y => -H s y) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa [H] using ((h.const_add 1).log (by norm_num : (1:ℝ) + 0 ≠ 0)).neg

theorem D_limit (s : ℝ) : Tendsto (fun y => -D s y) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h' : Tendsto (fun x => s + Real.log x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  simpa [D] using ((h.div_atTop h').div_atTop tendsto_id).neg

theorem D_integrable (hs : 0 < s) (ha : 1 < a) :
    IntegrableOn (D s) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => H_deriv hs (ha.trans_le hx))
    (fun _ hx => D_nonneg hs (ha.trans hx)) (H_limit s)

theorem K_integrable (hs : 0 < s) (ha : 1 < a) :
    IntegrableOn (K s) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => D_deriv hs (ha.trans_le hx))
    (fun _ hx => K_nonneg hs (ha.trans hx)) (D_limit s)

theorem D_integral (hs : 0 < s) (ha : 1 < a) :
    (∫ x in Set.Ioi a, D s x) = H s a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hx => H_deriv hs (ha.trans_le hx))
    (D_integrable hs ha) (H_limit s)]
  simp

theorem K_integral (hs : 0 < s) (ha : 1 < a) :
    (∫ x in Set.Ioi a, K s x) = D s a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hx => D_deriv hs (ha.trans_le hx))
    (K_integrable hs ha) (D_limit s)]
  simp

theorem K_bound (hs : 200 ≤ s) (hx : 1 < x) (hl : s ≤ Real.log x) :
    x * K s x ≤ 1.01 * D s x := by
  have hx' : 0 < x := by linarith
  have hd := D_nonneg (show 0 < s by linarith) hx
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200)
    (hs.trans hl)
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200)
    (show 200 ≤ s + Real.log x by linarith)
  rw [K, ← mul_assoc, mul_div_cancel₀ _ hx'.ne', mul_comm (1.01:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hd

end ChebyshevTail
end Farhi
