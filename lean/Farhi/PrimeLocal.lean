import Farhi.PrimeFactors

/-!
# Local inequalities for the transfer

The signed difference between the desired prime weight and the actual
incoming weight is strictly inside the interval allowed by the two
edges ending at twice that prime.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

private theorem cost_integral {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    Integral (density Z n p) (cost Z n p) :=
  ⟨density_integrable hn hp, rfl⟩

theorem prime_lower (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (p : ℝ) * (r p - E p (2 * p)) ≤ G (Real.log p) := by
  rw [Nat.mul_comm 2 p, E_mul hp.two_le Nat.prime_two]
  have h := ((cost_integral (by decide : 0 < 1) hp).sub
    (cost_integral hp.pos Nat.prime_two)).scale (p : ℝ)
  exact h.le (G_integral (Farhi.log_pos hp.two_le)) (fun _ ht => density_difference_bound hp hp2 ht)

theorem prime_upper (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    P (Real.log p) ≤ (p : ℝ) * (r p + E 2 (2 * p)) := by
  rw [E_mul (le_refl 2) hp]
  have h := ((cost_integral (by decide : 0 < 1) hp).add
    (cost_integral (by decide : 0 < 2) hp)).scale (p : ℝ)
  exact (P_integral (Farhi.log_pos hp.two_le)).le h (fun _ ht => density_sum_bound hp hp2 ht)

theorem lo_strict {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 0.90)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : -E p (2*p) < w t p - r p := by
  have hs := log_prime_ge_one hp2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb' := (prime_lower p hp hp2).trans_lt (forced hs)
  have hw : (p : ℝ) * w 0.90 p = 1 / (Real.log p + 0.90) := by
    unfold w
    field_simp
  rw [← hw] at hb'
  have h := lt_of_mul_lt_mul_left hb' hp'.le
  linarith [w_anti ht hb hp.two_le]

theorem hi_strict {t : ℝ} (ha : 0.78 ≤ t)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : w t p - r p < E 2 (2*p) := by
  have hs := log_prime_ge_one hp2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb' := (possible hs).trans_le (prime_upper p hp hp2)
  have hw : (p : ℝ) * w 0.78 p = 1 / (Real.log p + 0.78) := by
    unfold w
    field_simp
  rw [← hw] at hb'
  have h := lt_of_mul_lt_mul_left hb' hp'.le
  linarith [w_anti (by norm_num) ha hp.two_le]

theorem lo {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 0.90)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : -E p (2*p) ≤ w t p - r p :=
  (lo_strict ht hb p hp hp2).le

theorem hi {t : ℝ} (ha : 0.78 ≤ t)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : w t p - r p ≤ E 2 (2*p) :=
  (hi_strict ha p hp hp2).le

end Farhi.Kernel
