import Farhi.TailFlux

/-!
# Integrating the finite conservation equation

Odd-prime edges have the same integrable majorants as in the geometric
case. For the edge at two use the assumed integrability of the negative
derivative of the next exponent tail.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Tails
open Kernel Transform

variable {B D : ℕ → ℝ → ℝ} {Q : Finset ℕ} {n p : ℕ} {t : ℝ}

theorem flux_two_integrable (h : Tails B D) (hQ : valid Q) (hn : 0 < n) :
    IntegrableOn (flux B D Q n 2) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (raw Q n) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact fun _ ht => (raw_deriv hQ n (Set.mem_Ioi.mp ht).le).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun t => D (v₂ n + 1) t / 2) (Set.Ioi 0) :=
    (h.dintegrable _).div_const _
  unfold flux
  simp only [if_true]
  refine hi.mono' (hmeas.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := Set.mem_Ioi.mp ht
  have hd : 0 ≤ D (v₂ n + 1) t / 2 := div_nonneg (h.dnonneg _ _ ht') (by norm_num)
  rw [Real.norm_of_nonneg (mul_nonneg (raw_nonneg hQ _ ht'.le) hd)]
  exact mul_le_of_le_one_left hd (raw_le hQ hn ht'.le)

theorem flux_integrable (h : Tails B D) (hQ : valid Q) (hn : 0 < n) (hp : p.Prime) :
    IntegrableOn (flux B D Q n p) (Set.Ioi 0) := by
  by_cases hp2 : p = 2
  · subst p
    exact flux_two_integrable h hQ hn
  refine (bound_integrable n hp).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht' := Set.mem_Ioi.mp ht
    have hm := (raw_deriv hQ n ht'.le).continuousAt.mul (cell_deriv h (v₂ n) ht').continuousAt
    have hq := (q_deriv p t).continuousAt
    have hd := (one_sub_q_pos hp ht'.le).ne'
    unfold flux
    simp only [if_neg hp2]
    apply ContinuousAt.continuousWithinAt
    exact hm.mul ((continuousAt_const.mul hq).div (continuousAt_const.sub hq) hd)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := Set.mem_Ioi.mp ht
  have hq := q_pos hp t
  have hd := one_sub_q_pos hp ht'.le
  have ha := rate_pos hp
  have hnum : 0 ≤ ((n.factorization p : ℝ) + 1) * rate p * q p t := by positivity
  rw [Real.norm_of_nonneg (flux_nonneg h hQ n hp ht'), flux, if_neg hp2]
  refine (mul_le_of_le_one_left (by positivity) (state_le h hQ hn ht'.le)).trans ?_
  apply (div_le_iff₀ hd).mpr
  unfold bound
  nlinarith [mul_nonneg hnum (sub_nonneg.mpr (q_half hp ht'.le))]

theorem arrival_integral (h : Tails B D) (hQ : valid Q) (hn : 0 < n) :
    Integral (fun t => ∑ p ∈ n.primeFactors, flux B D Q (n / p) p t) (arrival B D Q n) := by
  have hi : ∀ p ∈ n.primeFactors, IntegrableOn (flux B D Q (n / p) p) (Set.Ioi 0) :=
    fun _ hp => flux_integrable h hQ (cofactor hn (Nat.mem_primeFactors.mp hp).2.1).1
      (Nat.mem_primeFactors.mp hp).1
  exact ⟨integrable_finset_sum _ hi, integral_finset_sum _ hi⟩

theorem finite_balance (h : Tails B D) (hQ : valid Q) (hn : 0 < n)
    (hs : n.primeFactors ⊆ insert 2 Q) :
    (∑ p ∈ insert 2 Q, cost B D Q n p) - arrival B D Q n =
      (if n = 1 then 1 else 0) - state B Q n 0 := by
  have ho : ∀ p ∈ insert 2 Q, IntegrableOn (flux B D Q n p) (Set.Ioi 0) :=
    fun p hp => flux_integrable h hQ hn (hQ.all_primes p hp)
  have hout := integrable_finset_sum _ ho
  have hi := arrival_integral h hQ hn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun t => (∑ p ∈ insert 2 Q, flux B D Q n p t) -
      ∑ p ∈ n.primeFactors, flux B D Q (n / p) p t)
    (state_cont h hQ n) (fun _ ht => balance h hQ hn hs (Set.mem_Ioi.mp ht))
    (hout.sub hi.ok) (state_limit h hQ hn)
  rw [integral_sub hout hi.ok, integral_finset_sum _ ho, hi.eq] at he
  exact he

theorem outgoing (h : Tails B D) (hQ : valid Q) (hn : 0 < n)
    (hs : n.primeFactors ⊆ insert 2 Q) :
    ∑ p ∈ insert 2 Q, cost B D Q n p ≤ arrival B D Q n + (if n = 1 then 1 else 0) := by
  linarith only [finite_balance h hQ hn hs, state_nonneg h hQ n (le_refl 0)]

end Farhi.Tails
