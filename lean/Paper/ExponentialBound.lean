import Paper.ExponentialIntegral
import Paper.Moments

/-! §5. The small-x constant for the exponential integral.
The limit is identified by integrating the derivative on [x,∞)
and using Γ'(1). -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper.Binary

theorem E_bounds {x : ℝ} (hx : 0 < x) : 0 ≤ E x ∧ E x ≤ exp (-x)/x := by
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro u hu
    have := hx.trans hu
    positivity
  · rw [← integral_exp_neg_Ioi x,← integral_div]
    apply integral_mono_ae (e_integrable hx) ((integrableOn_exp_neg_Ioi x).div_const x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact div_le_div_of_nonneg_left (exp_pos _).le hx (le_of_lt hu)

theorem E_top : Tendsto E atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
    tendsto_const_nhds (h.div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using (E_bounds hu).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using (E_bounds hu).2

theorem log_int : IntegrableOn (fun u : ℝ => log u * exp (-u)) (Ioi 0) := by
  by_contra hn
  have h : (∫ u : ℝ in Ioi 0, log u * exp (-u)) = 0 := integral_undef hn
  rw [moment_zero, γ] at h
  linarith [one_half_lt_eulerMascheroniConstant]

theorem tail_moment {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ in Ioi x, log u * exp (-u)) = log x * exp (-x) + E x := by
  have hl : Tendsto (fun y : ℝ => log y * exp (-y)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
      tendsto_const_nhds (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
      exact mul_nonneg (log_nonneg hu) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [pow_one]
      linarith [log_le_sub_one_of_pos (by linarith : 0 < u)]
  have ht : Tendsto (fun y : ℝ => -(log y * exp (-y) + E y)) atTop (𝓝 0) := by
    simpa using (hl.add E_top).neg
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun z => -(log z * exp (-z) + E z))
      (log y * exp (-y)) y := by
    intro y hy
    have hy' : 0 < y := hx.trans_le hy
    convert (((Real.hasDerivAt_log hy'.ne').mul (hasDerivAt_id' y).neg.exp).add (E_deriv hy')).neg using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (log_int.mono_set (Ioi_subset_Ioi hx.le)) ht,
    zero_sub,neg_neg]

def regular (x : ℝ) := exp x * E x + log x

theorem increasing : MonotoneOn regular (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt regular (exp x * E x) x := by
    intro x hx
    have hx' : 0 < x := hx
    convert ((hasDerivAt_exp x).mul (E_deriv hx')).add (Real.hasDerivAt_log hx'.ne') using 1
    rw [exp_neg]
    field_simp
    ring
  have hf : DifferentiableOn ℝ regular (Ioi 0) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hf.continuousOn (hf.mono interior_subset) ?_
  intro x hx
  have hh := interior_subset hx
  rw [(hd x hh).deriv]
  exact mul_nonneg (exp_pos _).le (E_bounds hh).1

theorem E_lower {x : ℝ} (hx : 0 < x) : -γ-log x ≤ exp x * E x := by
  let z := fun n : ℕ => 1/((n:ℝ)+1)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < z n := by unfold z; positivity
  have hm : Monotone (fun n => Ioi (z n)) := by
    intro i j hij
    apply Ioi_subset_Ioi
    unfold z
    gcongr
  have he : (⋃ i, Ioi (z i)) = Ioi 0 := by
    ext u
    rw [mem_iUnion,mem_Ioi]
    exact ⟨fun ⟨i,h⟩ => (hp i).trans h,fun h => (hz.eventually (gt_mem_nhds h)).exists⟩
  have hi := tendsto_setIntegral_of_monotone (μ := volume) (fun _ => measurableSet_Ioi) hm
    (show IntegrableOn (fun u => log u * exp (-u)) (⋃ i, Ioi (z i)) from he.symm ▸ log_int)
  rw [he,moment_zero] at hi
  have hr : Tendsto (fun n => regular (z n)) atTop (𝓝 (-γ)) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp hz).mul hi
    rw [exp_zero,one_mul] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,tail_moment (hp i),regular]
    rw [exp_neg]
    field_simp
    ring
  apply sub_le_iff_le_add.mpr
  apply le_of_tendsto hr
  filter_upwards [hz.eventually (gt_mem_nhds hx)] with i h
  exact increasing (hp i) hx h.le
end Farhi.Paper.Binary
