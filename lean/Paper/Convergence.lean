import Paper.LocalRate
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Convergence of both parts of (flux) for the laws in §§5–7.
Finite exceptional primes, including 2, have no effect on convergence. -/
noncomputable section
open Real Filter Topology MeasureTheory Finset
namespace Farhi.Paper
namespace Odd

theorem majorants {p t : ℝ} (hp : 3 ≤ p) (ht : 0 < t) :
    r p t = p ^ (-(1+t)) ∧
    4 * (r p t * log p) ≤ (8/t) * p ^ (-(1+t/2)) := by
  have hp' : 0 < p := by linarith
  have hl := Real.log_pos (show 1 < p by linarith)
  constructor
  · rw [r,rpow_def_of_pos hp',mul_comm]
  · have hh := add_one_le_exp (log p * (t/2))
    have hh' : t*log p ≤ 2*exp (log p * (t/2)) := by linarith
    have hi := mul_le_mul_of_nonneg_left hh' (show 0 ≤ r p t from (exp_pos _).le)
    rw [rpow_def_of_pos hp', show log p * -(1+t/2) = -(1+t)*log p + log p*(t/2) by ring,
      exp_add,← show r p t = exp (-(1+t)*log p) from rfl]
    rw [show log p * (t/2) = log p * t / 2 by ring] at hi
    field_simp
    linarith only [hi]

end Odd

def prob (T : Law) (n : ℕ) (t : ℝ) (p : ℕ) :=
  if p.Prime then cell T p (n.factorization p) t else 1
def velocity (T : Law) (n : ℕ) (t : ℝ) (p : ℕ) :=
  if p.Prime then rate T p (n.factorization p) t / cell T p (n.factorization p) t else 0
def Jlaw (T : Law) (n : ℕ) (t : ℝ) := (∏' p, prob T n t p) * (∑' p, velocity T n t p)

theorem convergence (B : ℕ → ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 (exp (-1000)) →
      Multipliable (prob (combine B) n t) ∧ Summable (velocity (combine B) n t) := by
  have ha : ∀ᵐ t : ℝ, ∀ p : ℕ, 3 ≤ p → t ∈ Set.Ioc 0 (exp (-1000)) →
      HasDerivAt (Odd.tail p 1) (-Odd.out p 1 t) t := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : 3 ≤ p
    · exact (Odd.tail_ae (show (3:ℝ) ≤ p by exact_mod_cast hp) 1).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [ha] with t hd ht
  have ht0 := ht.1
  have hm : ∀ᶠ p : ℕ in cofinite,
      ‖prob (combine B) n t p - 1‖ ≤ (p:ℝ) ^ (-(1+t)) ∧
      ‖velocity (combine B) n t p‖ ≤ (8/t) * (p:ℝ) ^ (-(1+t/2)) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop n] with p hp
    have h3 : 3 ≤ p := by omega
    have h3' : (3:ℝ) ≤ p := by exact_mod_cast h3
    have hn' : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hp.not_ge (Nat.le_of_dvd (by omega) h))
    by_cases hpr : p.Prime
    · have hd' := (hd p h3 ht).deriv
      have he (j : ℕ) : combine B p j = Odd.tail p j := by
        ext u
        simp [combine,show p ≠ 2 by omega]
      simp only [prob,velocity,if_pos hpr,hn',cell,rate,he,zero_add,hd',neg_neg]
      have hu := Odd.zero_bounds h3' ht0 ht.2
      have hv := Odd.majorants h3' ht0
      exact ⟨hu.1.trans_eq hv.1,hu.2.trans hv.2⟩
    · simp only [prob,velocity,if_neg hpr,sub_self,norm_zero]
      constructor <;> positivity
  have h1 : Summable (fun p : ℕ => (p:ℝ)^(-(1+t))) := summable_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun p : ℕ => (p:ℝ)^(-(1+t/2))) := summable_nat_rpow.mpr (by linarith)
  have hs : Summable (fun p => prob (combine B) n t p - 1) :=
    h1.of_norm_bounded_eventually (hm.mono fun _ h => h.1)
  refine ⟨?_,(h2.mul_left (8/t)).of_norm_bounded_eventually (hm.mono fun _ h => h.2)⟩
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hs

theorem law_limit (B : ℕ → ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ exp (-1000)) :
    FluxLimit (combine B) δ (Jlaw (combine B)) := by
  apply flux_of_product
  intro n hn
  filter_upwards [convergence B hn] with t ht ht'
  obtain ⟨hq,hr⟩ := ht ⟨ht'.1,ht'.2.le.trans hδ⟩
  have hd (N : ℕ) : Kernel.dirs N = (range (N+1)).filter Nat.Prime := by
    ext p
    simp only [Kernel.mem_dirs,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  have htend : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_add_atTop_nat 1
  constructor
  · refine (hq.hasProd.tendsto_prod_nat.comp htend).congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply,hd,prod_filter,prob]
  · refine (hr.hasSum.tendsto_sum_nat.comp htend).congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply,hd,sum_filter,velocity]
end Farhi.Paper
