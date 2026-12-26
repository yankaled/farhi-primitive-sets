import SectorBounds

/- UnderIntegral -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

/-- Local uniform domination on compact disks justifies differentiation. -/
theorem under {U : Set ℂ} {S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (f : ℂ → ℝ → ℂ) (hc : ∀ z ∈ U, ContinuousOn (f z) S)
    (hd : ∀ t ∈ S, DifferentiableOn ℂ (fun z => f z t) U)
    (hb : ∀ z ∈ U, ∃ (ε : ℝ) (g : ℝ → ℝ), 0 < ε ∧ closedBall z ε ⊆ U ∧ IntegrableOn g S ∧
      ∀ w ∈ closedBall z ε, ∀ t ∈ S, ‖f w t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t in S, f z t) U ∧ ∀ z ∈ U, IntegrableOn (f z) S := by
  classical
  have hi (z) (hz : z ∈ U) : IntegrableOn (f z) S := by
    obtain ⟨ε,g,hε,_,hg,he⟩ := hb z hz
    refine hg.mono' ((hc z hz).aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    exact he z (mem_closedBall_self hε.le) t ht
  refine ⟨?_,hi⟩
  intro z hz
  obtain ⟨ε,g,hε,hs,hg,he⟩ := hb z hz
  have hp : 0 < ε/2 := by positivity
  let d := fun w t => deriv (fun v => f v t) w
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) (volume.restrict S) :=
    (eventually_mem_nhds_iff.mpr (hU.mem_nhds hz)).mono fun w hw => (hi w (mem_of_mem_nhds hw)).aestronglyMeasurable
  have ha : AEStronglyMeasurable (d z) (volume.restrict S) := by
    let F := fun w t => if w ∈ U then slope (fun v => f v t) z w else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := F)
    · intro w
      apply ContinuousOn.aestronglyMeasurable _ hS
      unfold F
      by_cases hw : w ∈ U
      · simp only [if_pos hw,slope_def_field]
        exact ((hc w hw).sub (hc z hz)).div_const _
      · simp only [if_neg hw]; exact continuousOn_const
    · filter_upwards [ae_restrict_mem hS] with t ht
      apply (hasDerivAt_iff_tendsto_slope.mp
        ((hd t ht).differentiableAt (hU.mem_nhds hz)).hasDerivAt).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw
      exact (if_pos (show w ∈ U from hw)).symm
  have hbound : ∀ᵐ t ∂volume.restrict S, ∀ w ∈ ball z (ε/2), ‖d w t‖ ≤ g t/(ε/2) := by
    filter_upwards [ae_restrict_mem hS] with t ht w hw
    have hv : closedBall w (ε/2) ⊆ closedBall z ε := by
      intro v h
      rw [mem_closedBall] at h ⊢
      rw [mem_ball] at hw
      linarith [dist_triangle v w z]
    rw [show d w t = deriv (fun v => f v t) w by rfl,
      ← Complex.cderiv_eq_deriv hU (hd t ht) hp (hv.trans hs)]
    apply Complex.norm_cderiv_le hp
    exact fun v h => he v (hv (le_of_eq h)) t ht
  have hdiff : ∀ᵐ t ∂volume.restrict S, ∀ w ∈ ball z (ε/2),
      HasDerivAt (fun v => f v t) (d w t) w := by
    filter_upwards [ae_restrict_mem hS] with t ht w hw
    have hw' : w ∈ closedBall z ε := ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    exact ((hd t ht).differentiableAt (hU.mem_nhds (hs hw'))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hp) hm
    (hi z hz) ha hbound (hg.div_const _) hdiff).2.differentiableAt.differentiableWithinAt
end Farhi.Paper.Wide
end

/- VHolomorphic -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

def vk (z : ℂ) (t : ℝ) := leading (z-1) t/(Odd.H t:ℂ)*(Disk.F z t-Disk.F z 0)
def rest (δ : ℝ) (z : ℂ) := ∫ t in Ioc (0:ℝ) δ, vk z t

theorem lead_norm (z : ℂ) (ht : 0 < t) : ‖leading z t‖ = t^(-z.re) := by
  rw [leading,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Odd.H,rpow_def_of_pos ht]
  congr 1; ring

theorem vk_bound (z : ℂ) (ht : 0 < t) (hv : 1 ≤ Odd.H t) :
    ‖vk z t‖ ≤ t^(1-z.re)*‖Disk.F z t-Disk.F z 0‖ := by
  rw [vk,norm_mul,norm_div,lead_norm _ ht,Complex.sub_re,Complex.one_re,neg_sub,
    Complex.norm_of_nonneg (by linarith : 0 ≤ Odd.H t)]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hv) (norm_nonneg _)

theorem holomorphic (hd : cutoff δ) :
    DifferentiableOn ℂ (rest δ) region ∧ ∀ z ∈ region, IntegrableOn (vk z) (Ioc 0 δ) := by
  apply under slit_open measurableSet_Ioc
  · intro z hz t ht
    obtain ⟨h1,h2,_⟩ := conditions hd.1 ht
    have hp := ht.1
    have hu := cont_F hz h1
    have hh : ContinuousAt Odd.H t := by unfold Odd.H; fun_prop (disch := positivity)
    have he : (Odd.H t:ℂ) ≠ 0 := by exact_mod_cast (show Odd.H t ≠ 0 by unfold Odd.H; linarith)
    apply ContinuousAt.continuousWithinAt
    unfold vk leading
    fun_prop (disch := exact he)
  · intro t ht
    exact (show DifferentiableOn ℂ (fun z => leading (z-1) t/(Odd.H t:ℂ)) region by
      unfold leading; fun_prop).mul ((analytic_F ht.1.le).sub (analytic_F le_rfl))
  · intro z hz
    obtain ⟨ε,M,hε,hM,hsub,hb⟩ := local_ratio hz
    have hi : IntervalIntegrable (fun t : ℝ => t^(-(1/2:ℝ))) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine ⟨ε,_,hε,hsub,hi.1.const_mul M,?_⟩
    intro w hw t ht
    have hp := ht.1
    have hs := (conditions hd.1 ht)
    have hv : 1 ≤ Odd.H t := by unfold Odd.H; linarith [hs.2.1]
    have hu := hb w hw t ⟨hp,hs.1.2.le⟩ ((mul_le_mul_of_nonneg_left ht.2 L_pos.le).trans hd.2)
    apply (vk_bound w hp hv).trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t^(1-w.re))).trans
    rw [← mul_assoc,mul_comm _ M,mul_assoc,← rpow_add_one hp.ne']
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hp hs.1.2.le
      (by linarith [(hsub hw).1,Complex.re_le_norm w])) hM.le
end Farhi.Paper.Wide
end

/- VEstimate -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

theorem power_small (hr : 0 < r) : r^(-r) ≤ 3 := by
  have he := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv,← one_div] at he
  rw [rpow_def_of_pos hr]
  apply le_trans _ exp_one_lt_three.le
  rw [exp_le_exp]
  linarith [(le_div_iff₀ hr).mp (by linarith : -log r ≤ 1/r)]

theorem vk_sector (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle)
    (hd : cutoff δ) (hd' : δ ≤ 1/2) (ht : t ∈ Ioc (0:ℝ) δ) :
    ‖vk (2-polar r θ) t‖ ≤ D₁/r*(t^(-r)/(r+t)) := by
  have hp := ht.1
  have hv := (conditions hd.1 ht).2.1
  have hm : 1 ≤ Odd.H t := by unfold Odd.H; linarith
  have hs := ratio_sector hr hu ha ⟨hp,ht.2.trans hd'⟩
    ((mul_le_mul_of_nonneg_left ht.2 L_pos.le).trans hd.2)
  apply (vk_bound _ hp hm).trans
  have he : 1-(2-polar r θ).re = (polar r θ).re-1 := by
    rw [Complex.sub_re,Complex.re_ofNat]; ring
  have hh := (abs_le.mp (Complex.abs_re_le_norm (polar r θ))).1
  rw [polar_norm hr.le] at hh
  rw [he]
  have hb := rpow_le_rpow_of_exponent_ge hp (conditions hd.1 ht).1.2.le
    (by linarith : -r-1 ≤ (polar r θ).re-1)
  apply (mul_le_mul hb hs (norm_nonneg _) (by positivity)).trans
  rw [rpow_sub_one hp.ne']
  exact le_of_eq (by field_simp)

theorem vk_low (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle)
    (hd : cutoff δ) (hd' : δ ≤ 1/2) (hh : r ≤ δ) :
    ‖∫ t in Ioc (0:ℝ) r, vk (2-polar r θ) t‖ ≤ D₁/r*6 := by
  obtain ⟨hi,he⟩ := Continued.monomial (show 0 < 1-r by linarith) hr
  have hm := D₁_pos
  apply (norm_integral_le_of_norm_le ((hi.div_const r).const_mul (D₁/r)) ?_).trans
  · rw [integral_const_mul,integral_div,he,
      show 1-r = -r+1 by ring,rpow_add_one hr.ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_right_comm,mul_div_cancel_right₀ _ hr.ne',div_le_iff₀ (by linarith : 0 < -r+1)]
    linarith [power_small hr]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply (vk_sector hr hu ha hd hd' (Ioc_subset_Ioc_right hh ht)).trans
    simp only [sub_right_comm 1 r 1,sub_self,zero_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (rpow_nonneg ht.1.le _) hr (by linarith [ht.1])
end Farhi.Paper.Wide
end

/- VRest -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

theorem rest_bound (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle)
    (hd : cutoff δ) (hd' : δ ≤ 1/2) (hh : r ≤ δ) :
    ‖rest δ (2-polar r θ)‖ ≤ 12*D₁*Rlog r/r := by
  have hm := D₁_pos
  have hp := hd.1.1
  have hl := (log_le_log hr hh).trans hd.1.2.1
  have hi := (holomorphic hd).2 _ (radius hr hu ha)
  have h1 := hi.mono_set (Ioc_subset_Ioc_right hh)
  have h2 := hi.mono_set (Ioc_subset_Ioc_left hr.le)
  have hj : Disjoint (Ioc 0 r) (Ioc r δ) := disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  rw [rest,← Ioc_union_Ioc_eq_Ioc hr.le hh,setIntegral_union hj measurableSet_Ioc h1 h2,Rlog,
    one_div,log_inv]
  have hv := vk_low hr hu ha hd hd' hh
  obtain ⟨hg,hg'⟩ := Finer.cost_log hr hp (by linarith)
  have hh' : ‖∫ t in Ioc r δ, vk (2-polar r θ) t‖ ≤ (D₁/r*3)*(b-log r) := by
    have ha' := hg.mono_set (Ioc_subset_Ioc_left hr.le)
    apply (norm_integral_le_of_norm_le (ha'.const_mul (D₁/r*3)) ?_).trans
    · rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ hg'
      refine setIntegral_mono_set hg ?_ (Eventually.of_forall (Ioc_subset_Ioc_left hr.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have := ht.1
      change (0:ℝ) ≤ 1/(r+t)
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h0 := hr.trans ht.1
      apply (vk_sector hr hu ha hd hd' ⟨h0,ht.2⟩).trans
      simp only [← mul_div_assoc,mul_one]
      have he := (rpow_le_rpow_of_nonpos hr ht.1.le (neg_nonpos.mpr hr.le)).trans (power_small hr)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
  apply ((norm_add_le _ _).trans (add_le_add hv hh')).trans
  field_simp
  nlinarith [Binary.b_one]
end Farhi.Paper.Wide
end

/- ExpInt -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

variable {A : ℝ}

def W (A x : ℝ) := ∫ y in Ioi A, exp ((x-2)*y)/y

theorem W_diff (hA : 1 ≤ A) (hx : x < 1) : HasDerivAt (W A) (exp ((x-2)*A)/(2-x)) x := by
  let f := fun x y : ℝ => exp ((x-2)*y)/y
  let g := fun x y : ℝ => exp ((x-2)*y)
  have hg : IntegrableOn (g x) (Ioi A) := integrableOn_exp_mul_Ioi (by linarith : x-2<0) A
  have hi : IntegrableOn (f x) (Ioi A) := by
    apply hg.mono' (by unfold f; apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 1 ≤ y := hA.trans (le_of_lt hy)
    have : 0 < y := by linarith
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (exp_pos _).le hp
  have hm : ∀ᶠ x in 𝓝 x, AEStronglyMeasurable (f x) (volume.restrict (Ioi A)) :=
    Eventually.of_forall fun x => by unfold f; apply Measurable.aestronglyMeasurable; fun_prop
  have hb : ∀ᵐ y ∂volume.restrict (Ioi A), ∀ v ∈ Iio (1:ℝ), ‖g v y‖ ≤ exp (-1*y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy v hv
    unfold g
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [show v < 1 from hv])
      (by linarith [show A < y from hy]))
  have hd : ∀ᵐ y ∂volume.restrict (Ioi A), ∀ v ∈ Iio (1:ℝ), HasDerivAt (fun v => f v y) (g v y) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy v _
    have hp : 0 < y := by linarith [show A < y from hy]
    convert ((((hasDerivAt_id' v).sub_const 2).mul_const y).exp.div_const y) using 1
    unfold g
    field_simp
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (gt_mem_nhds hx) hm hi
    hg.aestronglyMeasurable hb (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) A) hd).2
  unfold g at he
  rw [integral_exp_mul_Ioi (by linarith : x-2 < 0),neg_div,← div_neg_eq_neg_div,neg_sub] at he
  exact he
end Farhi.Paper.Wide
end

/- LogPart -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

variable {A : ℝ}

def gen (A : ℝ) (z : ℂ) := Complex.exp (z*A)
def reg (A : ℝ) (z : ℂ) := prim (dslope (gen A) 0) (z-2)
def constE (A : ℝ) := (W A 0:ℂ)-Principal.l 0+reg A 0
def logPart (A : ℝ) (z : ℂ) := constE A+Principal.l z-reg A z

theorem reg_diff (A : ℝ) (hz : z-2 ∈ slit 5) :
    HasDerivAt (reg A) (dslope (gen A) 0 (z-2)) z := by
  have hg : DifferentiableOn ℂ (gen A) (slit 5) := by unfold gen; fun_prop
  have h := has_prim ((Complex.differentiableOn_dslope
    (slit_open.mem_nhds (slit_zero (by norm_num : (0:ℝ)<5)))).mpr hg) hz
  simpa only [mul_one] using h.comp z ((hasDerivAt_id' z).sub_const 2)

theorem logPart_diff (A : ℝ) (hz : z ∈ region) :
    HasDerivAt (logPart A) (gen A (z-2)/(2-z)) z := by
  have hm : z-2 ∈ slit 5 := by
    rw [slit_iff]
    refine ⟨by linarith [norm_sub_le z 2,hz.1,show ‖(2:ℂ)‖ = 2 by norm_num],?_⟩
    left
    rw [Complex.sub_re,Complex.re_ofNat]
    linarith [Complex.re_le_norm z,hz.1]
  have hl : HasDerivAt Principal.l (1/(2-z)) z := by
    convert (((hasDerivAt_id' z).const_sub 2).clog hz.2).neg using 1
    rw [neg_div,neg_neg]
  have hn := Complex.slitPlane_ne_zero hz.2
  have hv : z-2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hn
  convert (hl.const_add (constE A)).sub (reg_diff A hm) using 1
  rw [dslope_zero _ hv,show gen A 0 = 1 by simp [gen]]
  rw [show z-2 = -(2-z) by ring,div_neg]
  ring

theorem logPart_real (hA : 1 ≤ A) (hx : x ∈ Ioo (0:ℝ) 1) :
    logPart A x = (W A x:ℂ) := by
  let f := fun y : ℝ => logPart A y-(W A y:ℂ)
  have hh (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt f 0 y := by
    have hu := hy.2.trans_lt hx.2
    have hz : (y:ℂ) ∈ region := by
      rw [region,slit_iff,Complex.norm_of_nonneg hy.1,Complex.ofReal_re]
      exact ⟨by linarith,Or.inl (by linarith)⟩
    convert (logPart_diff A hz).comp_ofReal.sub (W_diff hA hu).ofReal_comp using 1
    simp [gen,Complex.ofReal_exp]
  have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (fun y hy => (hh y hy).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le)
  have h0 : f 0 = 0 := by simp [f,logPart,constE]; ring
  rw [h0,sub_zero,zero_mul,norm_le_zero_iff] at he
  exact sub_eq_zero.mp he
end Farhi.Paper.Wide
end

/- VSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer
open scoped ArithmeticFunction.Omega

def vReal (x t : ℝ) := dirichlet x t*(t/Odd.H t)
theorem vReal_int (hx : x ∈ Ioo (0:ℝ) 2) (hd : cutoff δ) :
    IntegrableOn (vReal x) (Ioc 0 δ) ∧
    (∫ t in Ioc (0:ℝ) δ, vReal x t) =
      (∫ t in Ioc (0:ℝ) δ, Finer.addInt 0 x t)-(∫ t in Ioc (0:ℝ) δ, Finer.addInt 1 x t) := by
  have h0 := Finer.add_integrable 0 hx hd.1
  have h1 := Finer.add_integrable 1 hx hd.1
  have he : EqOn (vReal x) (fun t => Finer.addInt 0 x t-Finer.addInt 1 x t) (Ioc (0:ℝ) δ) := by
    intro t _
    simp only [vReal,Finer.addInt,Finer.bump,AtEquality.term]
    ring
  exact ⟨(h0.sub h1).congr_fun he.symm measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc he).trans (integral_sub h0 h1)⟩

theorem coeff_real (x : ℝ) (hd : cutoff δ) (n : ℕ) :
    Transfer.V δ n*x^Ω n = (∫ t in Ioc (0:ℝ) δ, Finer.inc 0 x n t) -
      (∫ t in Ioc (0:ℝ) δ, Finer.inc 1 x n t) := by
  by_cases hn : n = 0
  · rw [Finer.inc_int _ _ hd.1,Finer.inc_int _ _ hd.1]
    simp [Transfer.V,hn,Finer.change,test]
  have hp : (0:ℝ) < n := by positivity
  have hi (K : ℝ) : IntegrableOn (Finer.inc K x n) (Ioc 0 δ) := by
    apply IntegrableOn.congr_fun
      ((((Finer.integrable_one (K := K) n hd.1).2.div_const (n:ℝ))).mul_const (x^Ω n))
      _ measurableSet_Ioc
    intro t _
    have he : (n:ℝ)^(-(1+t)) = exp (-(Paper.L n)*t)/n := by
      rw [rpow_def_of_pos hp,Paper.L,show log n * -(1+t) = -log n*t+ -log n by ring,
        exp_add,exp_neg (log n),exp_log hp,div_eq_mul_inv]
    simp only [Finer.inc,dTerm,he]
    ring
  rw [Transfer.V,← integral_Ioc_eq_integral_Ioo,← integral_div,← integral_mul_const,← integral_sub (hi 0) (hi 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have he : (n:ℝ)^(-(1+t)) = exp (-(Paper.L n)*t)/n := by
    rw [rpow_def_of_pos hp,Paper.L,show log n * -(1+t) = -log n*t+ -log n by ring,
      exp_add,exp_neg (log n),exp_log hp,div_eq_mul_inv]
  simp only [integrand,Finer.inc,Finer.bump,AtEquality.term,dTerm,he]
  ring

theorem v_series (hx : x ∈ Ioo (0:ℝ) 2) (hd : cutoff δ) :
    HasSum (fun k => value (Transfer.V δ) (layer k)*x^k) (∫ t in Ioc (0:ℝ) δ, vReal x t) := by
  have h : HasSum (fun n => Transfer.V δ n*x^Ω n) (∫ t in Ioc (0:ℝ) δ, vReal x t) := by
    rw [(vReal_int hx hd).2]
    exact ((Finer.add_sum 0 hx hd.1).sub (Finer.add_sum 1 hx hd.1)).congr_fun (coeff_real x hd)
  apply (h.tsum_fiberwise (fun n => Ω n)).congr_fun
  intro k
  rw [value,← tsum_mul_right]
  change _ = ∑' n : layer k, Transfer.V δ n.val*x^Ω n.val
  apply tsum_congr
  intro n
  rw [show Ω n.val = k from n.property]
end Farhi.Paper.Wide
end

/- VEq -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

def vp (x t : ℝ) := t^(2-x-1)/Odd.H t

theorem vp_eq (x : ℝ) (hr : 0 < r) :
    (∫ t in Ioc (0:ℝ) r, vp x t) = W (-log r) x := by
  have hd : ∀ t ∈ Ioo (0:ℝ) r, HasDerivWithinAt Odd.H (-t⁻¹) (Ioo 0 r) t :=
    fun t ht => (hasDerivAt_log ht.1.ne').neg.hasDerivWithinAt
  have hu : InjOn Odd.H (Ioo 0 r) := by
    intro x hx y hy h
    exact log_injOn_pos hx.1 hy.1 (neg_injective h)
  have he : Odd.H '' Ioo 0 r = Ioi (-log r) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact neg_lt_neg (log_lt_log ht.1 ht.2)
    · intro hx
      have h : -log r < x := hx
      exact ⟨exp (-x),⟨exp_pos _,(lt_log_iff_exp_lt hr).mp (by linarith)⟩,
        by rw [Odd.H,log_exp,neg_neg]⟩
  rw [W,← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hu,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hp := ht.1
  dsimp only [vp]
  rw [smul_eq_mul,abs_neg,abs_of_pos (inv_pos.mpr hp),rpow_sub_one hp.ne',rpow_def_of_pos hp,
    show (x-2)*Odd.H t = log t*(2-x) by unfold Odd.H; ring]
  ring


theorem vp_int (hx : x < 2) (hd : cutoff δ) : IntegrableOn (vp x) (Ioc 0 δ) := by
  have hi := (Continued.monomial (sub_pos.mpr hx) hd.1.1).1
  apply hi.mono' (by unfold vp Odd.H; apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : 1 ≤ Odd.H t := by unfold Odd.H; linarith [(conditions hd.1 ht).2.1]
  have hp := ht.1
  have hn : 0 < Odd.H t := by linarith
  rw [vp,Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) hh

theorem real_vk (hx : x ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    vk x t = ((vReal x t-vp x t*realF x 0:ℝ):ℂ) := by
  have hp := ht.1
  have he : leading ((x:ℂ)-1) t = ((t^(2-x-1):ℝ):ℂ) := by
    rw [leading,Odd.H,rpow_def_of_pos hp,Complex.ofReal_exp]
    push_cast; congr 1; ring
  rw [vk,he,real_F hx.2.le hp.le,real_F hx.2.le le_rfl,← Complex.ofReal_sub,
    ← Complex.ofReal_div,← Complex.ofReal_mul,vReal,dirichlet_wide hx ht,vp,
    show 2-x-1 = -x+1 by ring,rpow_add_one hp.ne']
  congr 1; ring

def vGen (δ : ℝ) (z : ℂ) := rest δ z + Disk.F z 0*logPart (-log δ) z

theorem real_vGen (hx : x ∈ Ioo (0:ℝ) 1) (hd : cutoff δ) :
    vGen δ x = ((∫ t in Ioc (0:ℝ) δ, vReal x t : ℝ):ℂ) := by
  have hx' : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,by linarith [hx.2]⟩
  have he : EqOn (vk x) (fun t => ((vReal x t-vp x t*realF x 0:ℝ):ℂ)) (Ioc (0:ℝ) δ) :=
    fun _ ht => real_vk hx' ⟨ht.1,(conditions hd.1 ht).1.2.le⟩
  rw [vGen,rest,setIntegral_congr_fun measurableSet_Ioc he,integral_complex_ofReal,
    integral_sub (vReal_int hx' hd).1 ((vp_int hx'.2 hd).mul_const _),
    integral_mul_const,vp_eq _ hd.1.1,real_F hx'.2.le le_rfl,
    logPart_real (by linarith [hd.1.2.1]) hx]
  push_cast; ring
end Farhi.Paper.Wide
end

/- VLog -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

theorem log_size (hr : 0 < r) (hl : log r ≤ -1) (θ : ℝ) :
    ‖Principal.l (2-polar r θ)‖ ≤ (1+π)*Rlog r := by
  rw [Principal.l,sub_sub_cancel,norm_neg,Complex.log,polar_norm hr.le,Rlog,one_div,log_inv]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (by linarith : log r < 0),Complex.norm_real,Real.norm_eq_abs]
  have hn := Complex.neg_pi_lt_arg (polar r θ)
  have hp := Complex.arg_le_pi (polar r θ)
  linarith [abs_le.mpr ⟨hn.le,hp⟩,mul_le_mul_of_nonneg_left (by linarith : 1 ≤ -log r) pi_pos.le]

theorem logPart_bound (A : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → log r ≤ -1 → ∀ θ : ℝ,
      ‖logPart A (2-polar r θ)‖ ≤ M*Rlog r := by
  have hc : ContinuousOn (reg A) (closedBall (2:ℂ) 1) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    have hh : z-2 ∈ slit 5 := by
      rw [slit_iff]
      exact ⟨by linarith,Or.inl (by linarith [Complex.re_le_norm (z-2)])⟩
    exact (reg_diff A hh).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (2:ℂ) 1).exists_bound_of_continuousOn hc
  refine ⟨‖constE A‖+(1+π)+|B|,by positivity,?_⟩
  intro r hr hl θ
  have h1 : 1 ≤ Rlog r := by rw [Rlog,one_div,log_inv]; linarith
  have ht : 2-polar r θ ∈ closedBall (2:ℂ) 1 := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,polar_norm hr.le]
    exact ((log_neg_iff hr).mp (by linarith : log r < 0)).le
  rw [logPart]
  apply (norm_sub_le _ _).trans
  linarith only [norm_add_le (constE A) (Principal.l (2-polar r θ)),hB _ ht,
    le_abs_self B,log_size hr hl θ,le_mul_of_one_le_right (norm_nonneg (constE A)) h1,
    le_mul_of_one_le_right (abs_nonneg B) h1]
end Farhi.Paper.Wide
end

/- AuxDone -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

theorem auxiliary_expansion (hd : cutoff δ) :
    Principal.Scaled (fun z => vGen δ z/(P2:ℂ)) (auxiliary δ) := by
  intro x hx
  have hx' : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,by linarith [hx.2]⟩
  dsimp only
  rw [real_vGen hx hd]
  apply ((Complex.hasSum_ofReal.mpr (v_series hx' hd)).div_const (P2:ℂ)).congr_fun
  intro n
  unfold auxiliary
  push_cast
  have hp : (P2:ℂ) ≠ 0 := by exact_mod_cast euler_two.2.ne'
  field_simp

theorem auxiliary_continues (hd : cutoff δ) (hd' : δ < 1/2) :
    Cauchy.Continuation (auxiliary δ) 0 := by
  obtain ⟨M,hM,hm⟩ := logPart_bound (-log δ)
  have hp := euler_two.2
  have hb := bound_pos
  have hh := D₁_pos
  refine ⟨fun z => vGen δ z/(P2:ℂ),5/2,δ,(12*D₁+2*bound*M)/P2,hd.1.1,hd.1.2.1,
    by linarith,by positivity,?_,auxiliary_expansion hd,?_⟩
  · have hl : DifferentiableOn ℂ (logPart (-log δ)) region :=
      fun _ hz => (logPart_diff _ hz).differentiableAt.differentiableWithinAt
    exact ((holomorphic hd).1.add ((analytic_F le_rfl).mul hl)).div_const _
  · intro r hr hv θ ha
    have hu := hv.trans_lt hd'
    have hl := (log_le_log hr hv).trans hd.1.2.1
    rw [atTwo,norm_div,Complex.norm_of_nonneg hp.le,Transfer.factor,zero_mul,add_zero,mul_one,vGen]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) hp.le).trans
    rw [norm_mul]
    apply (div_le_div_of_nonneg_right (add_le_add (rest_bound hr hu ha hd hd'.le hv)
      (mul_le_mul (initial hr hu ha) (hm r hr hl θ) (norm_nonneg _) (by positivity))) hp.le).trans
    exact le_of_eq (by ring)

theorem auxiliary_bound (hd : cutoff δ) (hd' : δ < 1/2) :
    auxiliary δ =O[atTop] Layers.logk :=
  transfer_zero (deform (auxiliary_continues hd hd'))

theorem theorem14 (hd : cutoff δ) (hd' : δ < 1/2)
    (hp : Principal.Continued (truncatedPlain δ) (Principal.ordinary (deriv P 2/P2)) 0)
    (hw : ∀ C, Principal.Continued (truncatedWeight δ C) (Principal.weightedPart C) 1) :
    Theorem14 :=
  Principal.theorem14 hd.1.1 hd.1.2.1 hp hw (auxiliary_continues hd hd')
end Farhi.Paper.Wide
end

#print axioms Farhi.Paper.Wide.under
#print axioms Farhi.Paper.Wide.lead_norm
#print axioms Farhi.Paper.Wide.vk_bound
#print axioms Farhi.Paper.Wide.holomorphic
#print axioms Farhi.Paper.Wide.power_small
#print axioms Farhi.Paper.Wide.vk_sector
#print axioms Farhi.Paper.Wide.vk_low
#print axioms Farhi.Paper.Wide.rest_bound
#print axioms Farhi.Paper.Wide.W_diff
#print axioms Farhi.Paper.Wide.reg_diff
#print axioms Farhi.Paper.Wide.logPart_diff
#print axioms Farhi.Paper.Wide.logPart_real
#print axioms Farhi.Paper.Wide.vReal_int
#print axioms Farhi.Paper.Wide.coeff_real
#print axioms Farhi.Paper.Wide.v_series
#print axioms Farhi.Paper.Wide.vp_eq
#print axioms Farhi.Paper.Wide.vp_int
#print axioms Farhi.Paper.Wide.real_vk
#print axioms Farhi.Paper.Wide.real_vGen
#print axioms Farhi.Paper.Wide.log_size
#print axioms Farhi.Paper.Wide.logPart_bound
#print axioms Farhi.Paper.Wide.auxiliary_expansion
#print axioms Farhi.Paper.Wide.auxiliary_continues
#print axioms Farhi.Paper.Wide.auxiliary_bound
#print axioms Farhi.Paper.Wide.theorem14
