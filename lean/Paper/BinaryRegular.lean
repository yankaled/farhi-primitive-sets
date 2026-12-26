import Paper.Monotone
import Paper.OddRegular
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Regularity of the binary tails, including the positive part. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper.Binary

theorem F_pos {x : ℝ} (hx : 0 ≤ x) : 0 < F x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [F_zero]
  have hf : IntegrableOn (fun u : ℝ => exp (-x*u)/u^2) (Ioi 1) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu' := zero_lt_one.trans hu1
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < exp (-x*u)/u^2)]
    exact div_le_self (exp_pos _).le (by nlinarith)
  unfold F
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u =>
    div_nonneg (exp_pos _).le (sq_nonneg _)) hf]
  apply lt_of_lt_of_le (b := volume (Ioi (1:ℝ))) (by simp)
  apply measure_mono
  intro u hu
  have hu' := zero_lt_one.trans (show 1 < u from hu)
  exact ⟨(show 0 < exp (-x*u)/u^2 by positivity).ne',hu⟩

theorem F_anti : AntitoneOn F (Ioi 0) := by
  have hf : DifferentiableOn ℝ F (Ioi 0) := fun _ hx =>
    (F_deriv hx).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hf.continuousOn (hf.mono interior_subset)
  intro x hx
  have hh : 0 < x := interior_subset hx
  rw [(F_deriv hh).deriv]
  exact neg_nonpos.mpr (E_bounds hh).1

theorem F_smooth : ContDiffOn ℝ 1 F (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hx => (F_deriv hx).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  have h : ContinuousOn (fun y => -E y) (Ioi 0) :=
    fun _ hx => (E_deriv hx).continuousAt.neg.continuousWithinAt
  exact h.congr fun _ hx => (F_deriv hx).deriv

theorem B_ac {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ exp (-10000))
    (α : ℝ) (j : ℕ) : AbsolutelyContinuousOnInterval (B α j) u v := by
  by_cases hz : j = 0
  · rw [hz,show B α 0 = fun _ => 1 from funext (B_zero α)]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hj : (0:ℝ) < j := by positivity
  have hb := b_pos
  have hs (t : ℝ) (ht : t ∈ uIcc u v) : 0 < t ∧ 0 < Odd.H t := by
    rw [uIcc_of_le huv] at ht
    exact ⟨hu.trans_le ht.1,by linarith [largeH (hu.trans_le ht.1) (ht.2.trans hv)]⟩
  have hH : ContDiffOn ℝ 1 Odd.H (uIcc u v) :=
    (contDiffOn_id.log (fun _ h => (hs _ h).1.ne')).neg
  have hx : ContDiffOn ℝ 1 (fun t => b*j*t) (uIcc u v) := by fun_prop
  have hf : ContDiffOn ℝ 1 (fun t => F (b*j*t)) (uIcc u v) := by
    refine F_smooth.comp hx ?_
    intro t ht
    have := (hs t ht).1
    exact (show 0 < b*j*t by positivity)
  have ha : ContDiffOn ℝ 1 (fun t => adjusted α j (Odd.H t)) (uIcc u v) := by
    have hk : ∀ t ∈ uIcc u v, 0 < Odd.H t := fun _ h => (hs _ h).2
    unfold adjusted G g
    fun_prop (disch := intros t ht; have := hk t ht; positivity)
  have he : ContDiffOn ℝ 1 (fun t => b*t*exp (-(b*j*t))) (uIcc u v) := by fun_prop
  obtain ⟨_,hl⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  obtain ⟨_,hm⟩ := ha.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  obtain ⟨_,hn⟩ := he.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval.add (hn.absolutelyContinuousOnInterval.fun_mul
    (((LipschitzWith.id (α := ℝ)).max_const 0).comp_lipschitzOnWith hm).absolutelyContinuousOnInterval)
end Farhi.Paper.Binary
