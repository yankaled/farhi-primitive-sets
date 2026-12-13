import Farhi.Bonus
import Farhi.OddEnvelope

/-! The composite inequality. We compare the incoming integrated flow
with explicit functions before integrating. All shifts are real. -/
noncomputable section
namespace Farhi.Kernel
open Finset MeasureTheory Transform

variable {n p : ℕ} {t : ℝ}

def arrivals (n : ℕ) (t : ℝ) :=
  ∑ p ∈ n.primeFactors, density Z (n/p) p t

theorem arrivals_integral (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    Integral (arrivals n) (incoming E n) := by
  have hi : ∀ p ∈ n.primeFactors, IntegrableOn (density Z (n/p) p) (Set.Ioi 0) := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact density_integrable (cofactor (by omega : 0 < n) hd).1 hpp
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  unfold arrivals
  rw [integral_finset_sum _ hi, incoming_eq hn hc]
  rfl

theorem arrivals_eq (hn : 0 < n) (ht : 0 < t) :
    (n : ℝ) * arrivals n t =
    decay (score n) t * (1 / oddZ t) * ((1-x t/2) * (score n + bonus n t)) := by
  have h : arrivals n t = mass Z n t * (score n + bonus n t) := by
    unfold arrivals score bonus
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have he := unit_balance Z hn hpp ht.le
    rw [if_pos hp] at he
    unfold density at he
    unfold density
    linear_combination -he
  rw [h]
  unfold mass decay x
  rw [Z_eq ht]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

private theorem fx_pos (ht : 0 < t) : 0 < 1 - x t / 2 := by
  have h := one_sub_q_pos Nat.prime_two ht.le
  rw [q_two] at h
  exact h

theorem even_arrivals (hn : 0 < n) (hd : 2 ∣ n) (ht : 0 < t) :
    decay (score n) t * V (x t) *
      ((1 - x t/2)*score n + (n.factorization 2 : ℝ) * x t/2) ≤ (n : ℝ) * arrivals n t := by
  rw [arrivals_eq hn ht]
  have hdcy : 0 < decay (score n) t := Real.exp_pos _
  have hx : 0 < x t := Real.exp_pos _
  have hf := fx_pos ht
  have hz := oddZ_pos ht
  have hs := score_nonneg n
  have hb := (div_le_iff₀ hf).mp (bonus_two hn.ne' hd ht)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le_inv ht) hdcy.le)
    (by linarith only [hb]) (by positivity) (by positivity)

theorem odd_arrivals (hn : 2 ≤ n) (hc : ¬ n.Prime) (ho : ¬ 2 ∣ n) (ht : 0 < t) :
    decay (score n) t * V (x t) * (1 - x t / 2) *
      (score n + score n * Real.exp (-(1+t)*(score n/2))) ≤ (n : ℝ) * arrivals n t := by
  rw [arrivals_eq (by omega : 0 < n) ht, mul_assoc _ (1 - x t / 2)]
  have hdcy : 0 < decay (score n) t := Real.exp_pos _
  have hf := fx_pos ht
  have hz := oddZ_pos ht
  have hs := score_nonneg n
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le_inv ht) hdcy.le)
    (mul_le_mul_of_nonneg_left (add_le_add_right (bonus_odd hn hc ho ht) _) hf.le)
    (by positivity) (by positivity)

/-- The composite estimate holds at 0.78, strictly below the crossing. -/
theorem composite (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    w 0.78 n < incoming E n := by
  have hs := score_ge_two hn hc
  have hs' : 0 < score n := by linarith
  have hn' : 0 < n := by omega
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have hi := (arrivals_integral hn hc).scale (n : ℝ)
  have he : (n : ℝ) * w 0.78 n = 1 / (Real.log n + 0.78) := by
    unfold w
    field_simp
  apply lt_of_mul_lt_mul_left _ hn''.le
  rw [he]
  by_cases hd : 2 ∣ n
  · have hr : (1:ℝ) ≤ n.factorization 2 := by
      exact_mod_cast Nat.prime_two.factorization_pos_of_dvd hn'.ne' hd
    have hrs : (n.factorization 2 : ℝ) ≤ score n := by
      have h₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn'.ne'⟩
      have h := single_le_sum (f := fun p => (n.factorization p : ℝ) * rate p)
        (s := n.primeFactors) (fun p hp => mul_nonneg (by positivity)
          (rate_pos (Nat.mem_primeFactors.mp hp).1).le) h₂
      simpa [score, rate] using h
    have hden : score n - 0.31 * (n.factorization 2 : ℝ) + 0.78 ≤ Real.log n + 0.78 := by
      rw [score_formula hn'.ne']
      nlinarith only [mul_nonneg (show 0 ≤ (n.factorization 2 : ℝ) by positivity)
        (show 0 ≤ Real.log 2 - 0.69 by linarith [Real.log_two_gt_d9])]
    exact (one_div_le_one_div_of_le (by linarith) hden).trans_lt
      ((Transform.even hs hr hrs).trans_le
        ((even_integral hs' _).le hi (fun _ ht => even_arrivals hn' hd ht)))
  · rw [← score_odd hn'.ne' hd]
    exact (Transform.odd hs).trans_le
      ((odd_integral hs').le hi (fun _ ht => odd_arrivals hn hc hd ht))

end Farhi.Kernel
