import Farhi.Convex
import Farhi.LogBounds
import Farhi.OddEuler
import Farhi.Laplace

/-! Pointwise lower bounds for the sum of the rate corrections over prime factors. -/
noncomputable section
namespace Farhi.Kernel
open Real Finset Transform

variable {n m p : ℕ} {t : ℝ}

theorem score_formula (hn : n ≠ 0) :
    score n = log n + (n.factorization 2 : ℝ) * (1 - log 2) := by
  have he : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  have hf : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = log n := by
    have h := Real.log_prod (s := n.primeFactors)
      (f := fun p => (p : ℝ) ^ n.factorization p) (fun p hp =>
        pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))
    rw [he] at h
    simpa only [Real.log_pow] using h.symm
  rw [← hf, ← sub_eq_iff_eq_add', score, ← sum_sub_distrib]
  by_cases h : 2 ∈ n.primeFactors
  · rw [sum_eq_single_of_mem 2 h]
    · simp [rate, mul_sub]
    · intro p _ hp
      simp [rate, hp]
  · have h2 : n.factorization 2 = 0 := by simpa [← Nat.support_factorization] using h
    rw [h2, Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun p hp => by simp [rate, show p ≠ 2 from fun he => h (he ▸ hp)]

theorem score_ge_one (hn : 2 ≤ n) : 1 ≤ score n := by
  by_cases h : n = 2
  · simp [h, score_prime Nat.prime_two, rate]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    (show (3 : ℝ) ≤ n by exact_mod_cast (show 3 ≤ n by omega))
  rw [score_formula (by omega : n ≠ 0)]
  exact le_add_of_le_of_nonneg (by linarith [log_three_gt])
    (mul_nonneg (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem split_composite (hn : 2 ≤ n) (hc : ¬n.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a*b := by
  obtain ⟨a, hd, h1, h2⟩ := (Nat.not_prime_iff_exists_dvd_ne hn).mp hc
  obtain ⟨b, rfl⟩ := hd
  have ha : a ≠ 0 := fun h => by simp [h] at hn
  have hb : b ≠ 0 := fun h => by simp [h] at hn
  have hb' : b ≠ 1 := fun h => h2 (by simp [h])
  exact ⟨a, b, by omega, by omega, rfl⟩

theorem score_ge_two (hn : 2 ≤ n) (hc : ¬n.Prime) : 2 ≤ score n := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_composite hn hc
  rw [score_add (by omega : a ≠ 0) (by omega : b ≠ 0)]
  linarith [score_ge_one ha, score_ge_one hb]

def bonus (n : ℕ) (t : ℝ) :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p * q p t / (1 - q p t)

theorem bonus_on {D : Finset ℕ} (hD : n.primeFactors ⊆ D) :
    bonus n t = ∑ p ∈ D, (n.factorization p : ℝ) * rate p * q p t / (1 - q p t) := by
  apply sum_subset hD
  intro p _ hp
  have he : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
  simp [he]

theorem bonus_add (hm : m ≠ 0) (hn : n ≠ 0) :
    bonus (m*n) t = bonus m t + bonus n t := by
  rw [bonus_on (D := m.primeFactors ∪ n.primeFactors) (by rw [Nat.primeFactors_mul hm hn]),
    bonus_on (n := m) (D := m.primeFactors ∪ n.primeFactors) subset_union_left,
    bonus_on (n := n) (D := m.primeFactors ∪ n.primeFactors) subset_union_right]
  simp [Nat.factorization_mul hm hn, add_mul, add_div, sum_add_distrib]

theorem bonus_two (hn : n ≠ 0) (hd : 2 ∣ n) (ht : 0 < t) :
    (n.factorization 2 : ℝ) * (x t / 2) / (1 - x t / 2) ≤ bonus n t := by
  have h₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  unfold bonus
  have h := single_le_sum (f := fun p => (n.factorization p : ℝ) * rate p * q p t / (1-q p t))
    (s := n.primeFactors) (fun p hp => by
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hr := rate_pos hpp
      have hq := q_pos hpp t
      have hone := one_sub_q_pos hpp ht.le
      positivity) h₂
  simpa [rate, q_two, x] using h

theorem score_odd (hn : n ≠ 0) (ho : ¬2 ∣ n) : score n = log n := by
  rw [score_formula hn, Nat.factorization_eq_zero_of_not_dvd ho]
  simp

theorem bonus_odd_one (hn : 2 ≤ n) (ho : ¬2 ∣ n) (ht : 0 < t) :
    phi ((1+t)*score n) ≤ (1+t)*bonus n t := by
  have hsn := score_ge_one hn
  have hsn' : 0 < score n := by linarith
  have hen : 1 < exp ((1+t)*score n) := one_lt_exp_iff.mpr (by positivity)
  have hb : score n / (exp ((1+t)*score n) - 1) ≤ bonus n t := by
    conv_lhs => lhs; unfold score
    rw [Finset.sum_div]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hpn, hn'⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by rintro rfl; contradiction
    have hle : rate p ≤ score n := by
      rw [rate, if_neg hne, score_odd hn' ho]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) hpn)
    have hr := rate_pos hpp
    have hq : q p t = 1 / exp ((1+t)*rate p) := by
      rw [one_div, ← Real.exp_neg, q, rate, if_neg hne]
      conv_lhs => rhs; rw [← Real.exp_log (by exact_mod_cast hpp.pos : (0:ℝ) < p)]
      rw [← Real.exp_sub]
      congr 1
      ring
    have hex : 1 < exp ((1+t)*rate p) := one_lt_exp_iff.mpr (by positivity)
    have he := sub_pos.mpr hex
    have he' := one_sub_q_pos hpp ht.le
    calc
      _ ≤ (n.factorization p : ℝ) * rate p / (exp ((1+t)*rate p) - 1) := by
        gcongr
      _ = _ := by
        rw [hq] at he' ⊢
        field_simp

  unfold phi
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem bonus_odd (hn : 2 ≤ n) (hc : ¬n.Prime) (ho : ¬2 ∣ n) (ht : 0 < t) :
    score n * exp (-(1+t)*(score n/2)) ≤ bonus n t := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_composite hn hc
  have ha' : ¬2 ∣ a := fun h => ho (dvd_mul_of_dvd_left h _)
  have hb' : ¬2 ∣ b := fun h => ho (dvd_mul_of_dvd_right h _)
  have h1 := bonus_odd_one ha ha' ht
  have h2 := bonus_odd_one hb hb' ht
  have hp := phi_pair (show 0 < (1+t)*score a from
    mul_pos (by positivity) (by linarith [score_ge_one ha]))
    (show 0 < (1+t)*score b from mul_pos (by positivity) (by linarith [score_ge_one hb]))
  have he := hp.trans (add_le_add h1 h2)
  rw [← mul_add, ← mul_add] at he
  rw [score_add (by omega : a ≠ 0) (by omega : b ≠ 0), bonus_add (by omega : a ≠ 0) (by omega : b ≠ 0)]
  rw [mul_assoc, show -((1+t)*(score a + score b)/2) = -(1+t)*((score a+score b)/2) by ring] at he
  exact le_of_mul_le_mul_left he (by positivity)

end Farhi.Kernel
