import Farhi.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# A lower bound for the weighted Dirichlet series

The weights are `z ^ Ω n`. A local logarithmic comparison of Euler factors
costs at most `2 * (1 - z) / p^2` per prime. Its total cost tends to zero as
`z` approaches one. We bound the ordinary series from below by telescoping
successive differences of inverse real powers.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi

def dTerm (z t : ℝ) (n : ℕ) : ℝ := z ^ Ω n * (n : ℝ) ^ (-(1 + t))

def dirichlet (z t : ℝ) : ℝ := ∑' n : ℕ, dTerm z t n

theorem dTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) (n : ℕ) : 0 ≤ dTerm z t n := by
  unfold dTerm
  positivity

theorem dTerm_zero (z : ℝ) {t : ℝ} (ht : 0 < t) : dTerm z t 0 = 0 := by
  have h : -(1 + t) ≠ 0 := by linarith
  rw [dTerm, Nat.cast_zero, Real.zero_rpow h, mul_zero]

@[simp] theorem dTerm_one (z t : ℝ) : dTerm z t 1 = 1 := by simp [dTerm]

theorem dTerm_summable {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    Summable (dTerm z t) := by
  refine Summable.of_nonneg_of_le (dTerm_nonneg hz t) ?_
    (Real.summable_nat_rpow.mpr (show -(1 + t) < -1 by linarith))
  intro n
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz hz')

theorem dirichlet_pos {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    0 < dirichlet z t := by
  have h := (dTerm_summable hz hz' ht).le_tsum 1 (fun i _ => dTerm_nonneg hz t i)
  rw [dTerm_one] at h
  exact zero_lt_one.trans_le h

private def dChar (z : ℝ) {t : ℝ} (ht : 0 < t) : ℕ →*₀ ℝ where
  toFun := dTerm z t
  map_zero' := dTerm_zero z ht
  map_one' := dTerm_one z t
  map_mul' := by
    intro m n
    by_cases hm : m = 0
    · simp [hm, dTerm_zero z ht]
    by_cases hn : n = 0
    · simp [hn, dTerm_zero z ht]
    unfold dTerm
    rw [ArithmeticFunction.cardFactors_mul hm hn, pow_add, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

private theorem product_limit {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - dTerm z t p)⁻¹)
      atTop (𝓝 (dirichlet z t)) :=
  by
    apply EulerProduct.eulerProduct_completely_multiplicative (f := dChar z ht)
    refine (dTerm_summable hz hz' ht).congr ?_
    intro n
    exact (Real.norm_of_nonneg (dTerm_nonneg hz t n)).symm

private theorem power_step {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x ^ (-t) - (x+1) ^ (-t) ≤ t * x ^ (-(1+t)) := by
  have hpos : 0 < (x+1)/x := by positivity
  have hlog : Real.log ((x+1)/x) ≤ 1/x := by
    refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
    apply le_of_eq
    field_simp
    ring
  have h : 1 - t/x ≤ ((x+1)/x) ^ (-t) := by
    rw [Real.rpow_def_of_pos hpos]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hmul := mul_le_mul_of_nonneg_right hlog ht.le
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  rw [Real.div_rpow (by positivity) hx.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hx (-t))).1 h
  rw [show -(1+t) = -t - 1 by ring, Real.rpow_sub_one hx.ne']
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

private theorem zeta_ge {t : ℝ} (ht : 0 < t) : 1 / t ≤ dirichlet 1 t := by
  have hsum := dTerm_summable zero_le_one le_rfl ht
  have hfin (N : ℕ) : 1 - ((N : ℝ)+1)^(-t) ≤ t * dirichlet 1 t := by
    calc
      _ = ∑ k ∈ range N, (((k : ℝ)+1)^(-t) - (((k+1 : ℕ) : ℝ)+1)^(-t)) := by
        rw [sum_range_sub' (fun k : ℕ => ((k : ℝ)+1)^(-t))]
        simp
      _ ≤ ∑ k ∈ range N, t * dTerm 1 t (k+1) := by
        refine sum_le_sum fun k _ => ?_
        simpa only [dTerm, one_pow, one_mul, Nat.cast_add, Nat.cast_one] using
          (power_step (x := (k : ℝ)+1) (by positivity) ht)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ ht.le
        have h := hsum.sum_le_tsum ((range N).image Nat.succ)
          (fun i _ => dTerm_nonneg zero_le_one t i)
        rw [sum_image Nat.succ_injective.injOn] at h
        exact h
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ)+1)^(-t)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := le_of_tendsto (tendsto_const_nhds.sub hlim) (Eventually.of_forall hfin)
  rw [sub_zero, mul_comm] at h
  exact (div_le_iff₀ ht).mpr h

private theorem log_factor_le {q z : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hz' : z ≤ 1) :
    z * Real.log (1 - q)⁻¹ - (1 - z) * (2 * q^2) ≤ Real.log (1 - z*q)⁻¹ := by
  have h : 0 < 1 - q := by linarith
  have h' : 0 < 1 - z*q := by nlinarith
  have hl : Real.log (1 - z*q) - Real.log (1 - q) ≤
      (1-z) * (q / (1-q)) := by
    rw [← Real.log_div h'.ne' h.ne']
    refine le_trans (Real.log_le_sub_one_of_pos (div_pos h' h)) ?_
    apply le_of_eq
    field_simp
    ring
  have hb : q / (1-q) ≤ q + 2*q^2 := by
    rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq')]
  rw [Real.log_inv, Real.log_inv]
  have hz := sub_nonneg.mpr hz'
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hz,
    mul_le_mul_of_nonneg_left hb hz]


private theorem q_le_inv {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    (p : ℝ)^(-(1+t)) ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

private theorem q_le_half {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    (p : ℝ)^(-(1+t)) ≤ 1 / 2 := by
  refine le_trans (q_le_inv hp ht) ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem prime_factor_pos {p : ℕ} (hp : p.Prime) {z t : ℝ} (hz' : z ≤ 1)
    (ht : 0 < t) : 0 < 1 - dTerm z t p := by
  rw [dTerm, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
  exact sub_pos.mpr ((mul_le_of_le_one_left (by positivity) hz').trans_lt
    ((q_le_half hp ht).trans_lt (by norm_num)))

private theorem prime_log_le {p : ℕ} (hp : p.Prime) {z t : ℝ} (hz' : z ≤ 1)
    (ht : 0 < t) :
    z * Real.log (1 - dTerm 1 t p)⁻¹ - (1-z) * (2 * (1 / (p : ℝ)^2)) ≤
      Real.log (1 - dTerm z t p)⁻¹ := by
  simp only [dTerm, one_mul, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
  refine le_trans ?_ (log_factor_le (by positivity) (q_le_half hp ht) hz')
  apply sub_le_sub le_rfl
  have hz := sub_nonneg.mpr hz'
  rw [one_div, ← inv_pow]
  gcongr
  exact q_le_inv hp ht

/-- A fixed convergent error majorant. Its exact value is immaterial. -/
def eulerCost : ℝ := ∑' n : ℕ, 2 * (1 / (n : ℝ)^2)

private theorem log_product_le (N : ℕ) {z t : ℝ} (hz' : z ≤ 1) (ht : 0 < t) :
    z * Real.log (∏ p ∈ N.primesBelow, (1 - dTerm 1 t p)⁻¹) - (1-z) * eulerCost ≤
      Real.log (∏ p ∈ N.primesBelow, (1 - dTerm z t p)⁻¹) := by
  have hn (u : ℝ) (hu : u ≤ 1) : ∀ p ∈ N.primesBelow, (1 - dTerm u t p)⁻¹ ≠ 0 :=
    fun _ hp => (inv_pos.mpr (prime_factor_pos (Nat.prime_of_mem_primesBelow hp) hu ht)).ne'
  rw [Real.log_prod (hn 1 le_rfl), Real.log_prod (hn z hz')]
  have hs : Summable (fun n : ℕ => 2 * (1 / (n : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have hc := hs.sum_le_tsum N.primesBelow (fun _ _ => by positivity)
  apply le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz')))
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun p hp => prime_log_le (Nat.prime_of_mem_primesBelow hp) hz' ht

/-- The weighted Euler product is at least the `z`th power of the ordinary
series times an error factor that tends to one. -/
theorem dirichlet_ge {z t : ℝ} (hz : 0 < z) (hz' : z < 1) (ht : 0 < t) :
    Real.exp (-(1-z) * eulerCost) * t ^ (-z) ≤ dirichlet z t := by
  have h1 := dirichlet_pos zero_le_one le_rfl ht
  have h2 := dirichlet_pos hz.le hz'.le ht
  have hprod : z * Real.log (dirichlet 1 t) - (1-z) * eulerCost ≤
      Real.log (dirichlet z t) :=
    le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul ((product_limit zero_le_one le_rfl ht).log h1.ne')).sub
        tendsto_const_nhds)
      ((product_limit hz.le hz'.le ht).log h2.ne')
      (Eventually.of_forall fun N => log_product_le N hz'.le ht)
  have hzeta := Real.log_le_log (by positivity) (zeta_ge ht)
  rw [one_div, Real.log_inv] at hzeta
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.le_log_iff_exp_le h2]
  linarith [mul_le_mul_of_nonneg_left hzeta hz.le]

end Farhi
