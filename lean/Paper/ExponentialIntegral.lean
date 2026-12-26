import Paper.Two
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §5. The bounded solution of F-xF'=exp(-x). -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper.Binary

def E (x : ℝ) := ∫ u in Ioi x, exp (-u) / u

theorem e_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => exp (-u) / u) (Ioi x) := by
  refine ((integrableOn_exp_neg_Ioi x).div_const x).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' := hx.trans hu
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < exp (-u)/u)]
  exact div_le_div_of_nonneg_left (exp_pos _).le hx hu.le

theorem E_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt E (-(exp (-x)/x)) x := by
  have h : HasDerivAt (fun y => E x - ∫ u in x..y, exp (-u)/u) (-(exp (-x)/x)) x :=
    (intervalIntegral.integral_hasDerivAt_right (by simp)
      (Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
      (by fun_prop (disch := positivity))).const_sub _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (e_integrable hx) (e_integrable hy)]
  unfold E
  ring

theorem E_change {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi (1:ℝ), exp (-x*u)/u) = E x := by
  have hi := integral_comp_mul_left_Ioi (fun u => exp (-u)/u) 1 hx
  rw [mul_one,smul_eq_mul] at hi
  calc
    _ = ∫ u in Ioi (1:ℝ), x * (exp (-(x*u))/(x*u)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' := zero_lt_one.trans (show 1 < u from hu)
      simp only [neg_mul]
      field_simp
    _ = E x := by rw [integral_const_mul,hi,mul_inv_cancel_left₀ hx.ne',E]

theorem F_identity {x : ℝ} (hx : 0 ≤ x) : F x + x * E x = exp (-x) := by
  let f := fun u => exp (-x*u)/u^2
  let g := fun u => x*(exp (-x*u)/u)
  have hd : ∀ u ∈ Ici (1:ℝ), HasDerivAt (fun z => -(exp (-x*z)/z)) (f u + g u) u := by
    intro u hu
    have hu' := zero_lt_one.trans_le (show 1 ≤ u from hu)
    convert (((((hasDerivAt_id' u).const_mul (-x)).exp).div (hasDerivAt_id' u) hu'.ne').neg)
      using 1
    unfold f g
    field_simp
    ring
  have hp : ∀ u ∈ Ioi (1:ℝ), 0 ≤ f u + g u := by
    intro u hu
    have hu' := zero_lt_one.trans (show 1 < u from hu)
    unfold f g
    positivity
  have htop : Tendsto (fun u => -(exp (-x*u)/u)) atTop (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => exp (-x*u)/u) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ => (0:ℝ)) (h := fun u => 1/u) tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
        exact div_nonneg (exp_pos _).le hu.le
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
        exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith)) hu.le
    simpa using ht.neg
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp htop
  rw [zero_sub, neg_neg,mul_one,div_one] at he
  rcases hx.eq_or_lt with rfl|hx
  · simpa [F,f,g] using he
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp htop
  have hf : IntegrableOn f (Ioi (1:ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1).mono' (Measurable.aestronglyMeasurable (by unfold f; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := zero_lt_one.trans (show 1 < u from hu)
    have hu1 : 1 < u := hu
    unfold f
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < exp (-x*u)/u^2)]
    exact div_le_self (exp_pos _).le (by nlinarith)
  have hg : IntegrableOn g (Ioi (1:ℝ)) := by
    convert hi.sub hf using 1
    ext u
    simp
  rw [integral_add hf hg] at he
  unfold g at he
  rw [integral_const_mul,E_change hx] at he
  exact he

theorem F_zero : F 0 = 1 := by simpa using F_identity (le_refl (0:ℝ))

theorem F_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (-E x) x := by
  have hh := (hasDerivAt_id' x).neg.exp.sub ((hasDerivAt_id' x).mul (E_deriv hx))
  have hd : HasDerivAt (fun z => exp (-z)-z*E z) (-E x) x := by
    convert hh using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact eq_sub_of_add_eq (F_identity hy.le)

theorem F_equation {x : ℝ} (hx : 0 < x) : F x - x * deriv F x = exp (-x) := by
  rw [(F_deriv hx).deriv,mul_neg,sub_neg_eq_add,F_identity hx.le]
end Farhi.Paper.Binary
