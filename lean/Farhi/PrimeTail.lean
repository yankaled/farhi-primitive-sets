import Farhi.ChebyshevTail

/-!
# Summation of the prime tail

Each weighted prime contribution is the integral of a function supported
above that prime. For a finite set, exchange sum and integral, use the
primorial estimate, and evaluate the last integral.
-/

noncomputable section
open Real Finset MeasureTheory
namespace Farhi
namespace ChebyshevTail

variable {p q : ℕ} {s x a : ℝ}

def contribution (s : ℝ) (q : ℕ) :=
  (Set.Ioi (q : ℝ)).indicator (fun x => Real.log q * K s x)

theorem contribution_integrable (hs : 0 < s) (hq : q.Prime) (a : ℝ) :
    IntegrableOn (contribution s q) (Set.Ioi a) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hi : IntegrableOn (fun x => Real.log q * K s x) (Set.Ioi (q : ℝ)) :=
    (K_integrable hs hq').const_mul _
  exact (hi.integrable_indicator measurableSet_Ioi).integrableOn

theorem contribution_integral (hs : 0 < s) (hq : q.Prime) (ha : a ≤ q) :
    (∫ x in Set.Ioi a, contribution s q x) = s / (q * (s + Real.log q)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlog := Real.log_pos hq'
  have hsub : Set.Ioi (q : ℝ) ⊆ Set.Ioi a := Set.Ioi_subset_Ioi ha
  unfold contribution
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub,
    integral_const_mul, K_integral hs hq']
  unfold D
  field_simp

theorem contribution_sum (hs : 200 ≤ s) (hx : 1 < x) (hl : s ≤ Real.log x)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    ∑ q ∈ S, contribution s q x ≤ Real.log 4 * 1.01 * D s x := by
  let T := S.filter (fun q : ℕ => (q : ℝ) < x)
  have hT : ∀ q ∈ T, Nat.Prime q ∧ (q : ℝ) ≤ x := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    exact ⟨hS _ h1, h2.le⟩
  have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ = (∑ q ∈ T, Real.log q) * K s x := by
      unfold T contribution
      rw [sum_mul, sum_filter]
      simp [Set.indicator]
    _ ≤ Real.log 4 * x * K s x :=
      mul_le_mul_of_nonneg_right (cutoff (by linarith) _ hT) (K_nonneg (by linarith) hx)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (K_bound hs hx hl) hpos

theorem finite_prime_tail (hp : p.Prime) (hbig : 200 ≤ Real.log p)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q ∧ p ≤ q) :
    ∑ q ∈ S, Real.log p / (q * (Real.log p + Real.log q)) ≤ (0.98 : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := Real.log_pos hp'
  have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  have hi : ∀ q ∈ S, IntegrableOn (contribution (Real.log p) q) (Set.Ioi (p : ℝ)) :=
    fun q hq => contribution_integrable hs (hS' _ hq) _
  have hh : H (Real.log p) p = Real.log 2 := by
    rw [H, div_self hs.ne', one_add_one_eq_two]
  calc
    _ = ∫ x in Set.Ioi (p : ℝ), ∑ q ∈ S, contribution (Real.log p) q x := by
      rw [integral_finset_sum S hi]
      refine sum_congr rfl fun q hq => ?_
      exact (contribution_integral hs (hS' _ hq) (by exact_mod_cast (hS q hq).2)).symm
    _ ≤ ∫ x in Set.Ioi (p : ℝ), Real.log 4 * 1.01 * D (Real.log p) x := by
      refine setIntegral_mono_on (integrable_finset_sum S hi)
        ((D_integrable hs hp').const_mul _) measurableSet_Ioi ?_
      intro x hx
      have hx' := Set.mem_Ioi.mp hx
      exact contribution_sum hbig (hp'.trans hx')
        (Real.log_le_log (zero_lt_one.trans hp') hx'.le) S hS'
    _ = Real.log 4 * 1.01 * Real.log 2 := by
      rw [integral_const_mul, D_integral hs hp', hh]
    _ ≤ _ := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end ChebyshevTail

/-- A weighted prime-tail bound strictly below one. -/
theorem primeTail : ∃ Y : ℕ, ∀ p ≥ Y, Nat.Prime p → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ p ≤ q) →
      ∑ q ∈ S, Real.log p / (q * (Real.log p + Real.log q)) ≤ (0.98 : ℝ) := by
  obtain ⟨Y, hY⟩ := exists_nat_gt (Real.exp 200)
  refine ⟨Y, fun p hp hprime => ChebyshevTail.finite_prime_tail hprime ?_⟩
  have h := hY.trans_le (show (Y : ℝ) ≤ p by exact_mod_cast hp)
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr h |>.le

end Farhi
