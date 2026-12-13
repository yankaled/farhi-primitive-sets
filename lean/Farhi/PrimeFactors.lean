import Farhi.OddEnvelope
import Farhi.Laplace

/-!
# The bounds at a single odd prime

Write out the three densities arriving at the prime and at twice
that prime. The term `log p / (1 - q p t)` is at most
`log p + 0.55 * exp (-t)`, using the estimate for the logarithm of 3.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

variable {p : ℕ} {t : ℝ}

private theorem x_range (ht : 0 < t) : 0 < x t ∧ x t ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩

theorem log_prime_ge_one (hp2 : 2 < p) : 1 ≤ Real.log p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  exact (by linarith [log_three_gt] : (1 : ℝ) ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) h3)

theorem log_prime_upper (hp2 : 2 < p) : Real.log p ≤ 0.55 * ((p : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp : (0 : ℝ) < p := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / 3 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith [log_three_lt]

theorem q_log (hp2 : 2 < p) (t : ℝ) : (p : ℝ) * q p t = decay (Real.log p) t := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  simp [q, rate, show p ≠ 2 by omega, decay]
  field_simp

def primeRate (p : ℕ) (t : ℝ) : ℝ := Real.log p / (1 - q p t)

theorem primeRate_bounds (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    Real.log p ≤ primeRate p t ∧ primeRate p t ≤ Real.log p + 0.55 * x t := by
  have hlog := log_prime_ge_one hp2
  have hden := one_sub_q_pos hp ht.le
  have hpos := q_pos hp t
  obtain ⟨hx, hxl⟩ := x_range ht
  unfold primeRate
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith
  have hq : (p : ℝ) * q p t ≤ x t := by
    rw [q_log hp2]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h1 : Real.log p + 0.55 * x t ≤ 0.55 * (p : ℝ) := by
    linarith [log_prime_upper hp2]
  apply (div_le_iff₀ hden).mpr
  linarith [mul_le_mul_of_nonneg_right h1 hpos.le]

private theorem mass_at_prime (hp : p.Prime) (t : ℝ) : mass Z p t = Z t * q p t := by
  rw [mass, score_prime hp, q]

private theorem mass_at_one (t : ℝ) : mass Z 1 t = Z t := by simp [mass]

theorem density_at_prime (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * density Z 1 p t =
      decay (Real.log p) t * (1 / oddZ t) * (1 - x t / 2) * primeRate p t := by
  have hr : rate p = Real.log p := if_neg (by omega)
  rw [density, mass_at_one, Z_eq ht, ← q_log hp2, hr]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, zero_add, primeRate, x]
  ring

theorem density_from_prime (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * density Z p 2 t = decay (Real.log p) t * (1 / oddZ t) * (x t / 2) := by
  have hne : p ≠ 2 := by omega
  have hval : p.factorization 2 = 0 := by simp [hp.factorization, hne]
  have hden := (one_sub_q_pos Nat.prime_two ht.le).ne'
  rw [density, mass_at_prime hp, hval, show rate 2 = 1 by simp [rate], ← q_log hp2, Z_eq ht]
  rw [← q_two t]
  unfold x
  rw [← q_two t]
  simp only [Nat.cast_zero, zero_add, one_mul]
  field_simp

theorem density_from_two (hp2 : 2 < p) (t : ℝ) :
    density Z 2 p t = density Z 1 p t * (x t / 2) := by
  have hne : 2 ≠ p := by omega
  have hval : Nat.factorization 2 p = 0 := by
    simp [Nat.prime_two.factorization, hne]
  rw [density, density, mass_at_prime Nat.prime_two, mass_at_one, hval, q_two]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, zero_add, x]
  ring

theorem density_difference_bound (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * (density Z 1 p t - density Z p 2 t) ≤
      decay (Real.log p) t * U (x t) *
        ((1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2) := by
  obtain ⟨hx, hxl⟩ := x_range ht
  have hd : 0 ≤ decay (Real.log p) t := (Real.exp_pos _).le
  have hz := oddZ_pos ht
  have hlog := log_prime_ge_one hp2
  have hb := (primeRate_bounds hp hp2 ht).2
  have hhalf : 0 ≤ 1 - x t / 2 := by linarith
  have hbracket : 0 ≤ (1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hhalf]
  calc
    _ = decay (Real.log p) t * (1 / oddZ t) *
        ((1 - x t / 2) * primeRate p t - x t/2) := by
      rw [mul_sub, density_at_prime hp2 ht, density_from_prime hp hp2 ht]
      ring
    _ ≤ decay (Real.log p) t * (1 / oddZ t) *
        ((1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hb hhalf) le_rfl)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_le_U ht) hd) hbracket

theorem density_sum_bound (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    decay (Real.log p) t * V (x t) * (1 - (x t)^2 / 4) * Real.log p ≤
      (p : ℝ) * (density Z 1 p t + density Z 2 p t) := by
  obtain ⟨hx, hxl⟩ := x_range ht
  have hd : 0 ≤ decay (Real.log p) t := (Real.exp_pos _).le
  have hz := oddZ_pos ht
  have hlog : 0 ≤ Real.log p := zero_le_one.trans (log_prime_ge_one hp2)
  have hb := (primeRate_bounds hp hp2 ht).1
  have hhalf : 0 ≤ 1 - (x t)^2 / 4 := by nlinarith
  calc
    _ ≤ decay (Real.log p) t * (1 / oddZ t) * (1 - (x t)^2 / 4) * Real.log p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (V_le_inv ht) hd) hhalf) hlog
    _ ≤ decay (Real.log p) t * (1 / oddZ t) * (1 - (x t)^2 / 4) * primeRate p t :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [density_from_two hp2, mul_add, ← mul_assoc (p : ℝ), density_at_prime hp2 ht]
      ring

end Farhi.Kernel
