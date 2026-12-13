import Farhi.BernsteinData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Endpoint values, differentiability and integrability of the finite exponential sums. -/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Cutoff
open Transform

private theorem c_first : ∀ j : Fin 36, j.val ≠ 0 → c 0 j.val = 0 := by decide +kernel

theorem B_zero (t : ℝ) : B 0 t = 1 := by
  rw [B_eq, sum_eq_single_of_mem 0 (by decide : 0 ∈ range 36)]
  · rw [show c 0 0 = 50000 by rfl]
    norm_num [decay]
  · intro j hj hne
    rw [c_first ⟨j,mem_range.mp hj⟩ hne]
    simp

private theorem c_total_fin :
    ∀ e : Fin 11, ∑ j ∈ range 36, c e.val j = 50000 := by decide +kernel

theorem c_total (e : ℕ) : ∑ j ∈ range 36, c e j = 50000 := by
  rcases le_or_gt 10 e with he | he
  · rw [c_cap e he]
    exact c_total_fin ⟨10,by decide⟩
  exact c_total_fin ⟨e,by omega⟩

theorem B_start (e : ℕ) : B e 0 = 1 := by
  rw [B_eq]
  have h : (∑ j ∈ range 36, (c e j : ℝ)) = 50000 := by exact_mod_cast c_total e
  simp [decay, h]

theorem B_deriv (e : ℕ) (t : ℝ) : HasDerivAt (B e) (-D e t) t := by
  have h (j : ℕ) : HasDerivAt (fun u => (c e j : ℝ) * decay (6*(j : ℝ)) u)
      (-((c e j : ℝ) * (6*(j : ℝ)) * decay (6*(j : ℝ)) t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-(6*(j : ℝ)))).exp).const_mul (c e j : ℝ)
      using 1
    unfold decay
    ring
  have hsum := (HasDerivAt.fun_sum (u := range 36) (fun j _ => h j)).div_const (50000 : ℝ)
  rw [sum_neg_distrib, neg_div] at hsum
  exact hsum

theorem D_zero (t : ℝ) : D 0 t = 0 := by
  have h := B_deriv 0 t
  rw [show B 0 = fun _ => (1 : ℝ) from funext B_zero] at h
  exact neg_eq_zero.mp (h.unique (hasDerivAt_const t (1 : ℝ)))

theorem B_cont (e : ℕ) : ContinuousOn (B e) (Set.Ici 0) :=
  fun t _ => (B_deriv e t).continuousAt.continuousWithinAt

theorem D_integrable (e : ℕ) : IntegrableOn (D e) (Set.Ioi 0) := by
  unfold D IntegrableOn
  apply Integrable.div_const
  apply integrable_finset_sum
  intro j _
  by_cases h : j = 0
  · simp [h]
  have hneg : -(6*(j : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  exact (integrableOn_exp_mul_Ioi hneg 0).const_mul _

theorem B_limit (e : ℕ) (he : 0 < e) : Tendsto (B e) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun t => (c e j : ℝ) * decay (6*(j : ℝ)) t) atTop (𝓝 0) := by
    by_cases hj : j = 0
    · simp [hj, c_zero e he]
    have hneg : -(6*(j : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
    have hzero : Tendsto (decay (6*(j : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    simpa only [mul_zero] using hzero.const_mul (c e j : ℝ)
  simpa only [B, sum_const_zero, zero_div] using
    (tendsto_finset_sum (range 36) (fun j _ => h j)).div_const (50000 : ℝ)

end Farhi.Cutoff
