import EqualityTerms

/- JError -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def J (β ℓ t : ℝ) := q ℓ*t^ℓ*G β ℓ t/lin ℓ t
def C₂ (β : ℝ) := 3*(1+(2+|β|))
def env (β ℓ t : ℝ) := 8*size β*cost2 ℓ (ℓ/2) t +
    64*C₂ β*cost1 ℓ (ℓ/2) t + shiftC*t^(ℓ-1)

theorem numerator (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : RegularEuler.B*t ≤ 1) :
    |N β ℓ t| ≤ C₂ β := by
  have hp := ht.1
  have he : exp (RegularEuler.delta (2-ℓ) t) ≤ 3 :=
    (exp_le_exp.mpr ((le_abs_self _).trans ((RegularEuler.delta_size ht
      ⟨by linarith,by linarith⟩).trans hs))).trans exp_one_lt_three.le
  have hw := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,← one_div] at hw
  have hh := (le_div_iff₀ hp).mp (by linarith : 1-log t ≤ 1/t)
  rw [N,abs_mul,abs_of_pos (exp_pos _),C₂]
  apply mul_le_mul he _ (abs_nonneg _) (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_one,abs_mul,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left (T_bound β hp hv) hp.le,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ 2+|β| by positivity)]

theorem division (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : RegularEuler.B*t ≤ 1) :
    let d := ℓ/2
    |N β ℓ t / den ℓ t - 1/lin ℓ t - t/d*(T β t+Xi2) + t^2/d*q ℓ*G β ℓ t/lin ℓ t| ≤
      8*size β*t^2*(1-log t)/(d+t) + 64*C₂ β*t^2/(d+t)^2 + shiftC*t := by
  let d := ℓ/2
  let a := den ℓ t
  let y := lin ℓ t
  have hp := ht.1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ha,hy,he,_⟩ := den_bounds hl hu ht
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have heq : N β ℓ t / a - 1/y - t/d*(T β t+Xi2) + t^2/d*q ℓ*G β ℓ t/y =
      (N β ℓ t-1-t*G β ℓ t)/y + N β ℓ t*(y-a)/(a*y) +
        t*(RegularEuler.Xi (2-ℓ)-Xi2)/d := by
    unfold G
    field_simp
    unfold y lin d
    ring
  have hn := N_bound β hl hu ht hv hs
  have h1 : |(N β ℓ t-1-t*G β ℓ t)/y| ≤ 8*size β*t^2*(1-log t)/(d+t) := by
    rw [abs_div,abs_of_pos hy']
    apply (div_le_div₀ ((abs_nonneg _).trans hn) hn (by positivity) hy).trans
    change _/((d+t)/8) ≤ _
    exact le_of_eq (by field_simp)
  have h2 : |N β ℓ t*(y-a)/(a*y)| ≤ 64*C₂ β*t^2/(d+t)^2 := by
    rw [abs_div,abs_of_pos (mul_pos ha' hy'),abs_mul,abs_sub_comm]
    have h := mul_le_mul (numerator β hl hu ht hv hs) he (abs_nonneg _) (by unfold C₂; positivity)
    apply (div_le_div₀ (by unfold C₂; positivity) h (by positivity) (mul_le_mul ha hy (by positivity) ha'.le)).trans
    change _/(((d+t)/8)*((d+t)/8)) ≤ _
    exact le_of_eq (by field_simp; ring)
  have h4 : |t*(RegularEuler.Xi (2-ℓ)-Xi2)/d| ≤ shiftC*t := by
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hp,div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left (xi_bound hl hu).1 hp.le).trans_eq (by unfold d; ring)
  change |N β ℓ t / a - 1/y - t/d*(T β t+Xi2) + t^2/d*q ℓ*G β ℓ t/y| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h4)
end Farhi.Paper.Finer
end

/- JKernel -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem kernel_error (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : RegularEuler.B*t ≤ 1) :
    |main β ℓ t - simple ℓ t - linearized β ℓ t + 1/(ℓ/2)*J β ℓ t| ≤ env β ℓ t := by
  have hp := ht.1
  have hd : 0 < ℓ/2 := by positivity
  have hq : 0 < q ℓ := by linarith [(q_bounds hl hu).1]
  have hr : t^(ℓ-1) = t^(ℓ-2)*t := by
    rw [← rpow_add_one hp.ne',show ℓ-2+1 = ℓ-1 by ring]
  have hr' : t^ℓ = t^(ℓ-2)*t^2 := by
    rw [show t^2 = t^(2:ℝ) by norm_cast,← rpow_add hp,sub_add_cancel]
  have hi : simple ℓ t = t^(ℓ-2)*(1/lin ℓ t-1/(ℓ/2)) := by
    rw [simple,lin,hr,show 1+q ℓ*t/(ℓ/2) = (ℓ/2+q ℓ*t)/(ℓ/2) by field_simp]
    field_simp
    ring
  have he : main β ℓ t - simple ℓ t - linearized β ℓ t + 1/(ℓ/2)*J β ℓ t =
      t^(ℓ-2)*(N β ℓ t / den ℓ t - 1/lin ℓ t - t/(ℓ/2)*(T β t+Xi2) + t^2/(ℓ/2)*q ℓ*G β ℓ t/lin ℓ t) := by
    rw [hi,main,linearized,hr,N,J,hr']
    ring
  rw [he,abs_mul,abs_of_pos (rpow_pos_of_pos hp _)]
  apply (mul_le_mul_of_nonneg_left (division β hl hu ht hv hs) (by positivity : 0 ≤ t^(ℓ-2))).trans
  unfold env cost1 cost2
  rw [hr,hr']
  exact le_of_eq (by ring)
end Farhi.Paper.Finer
end

/- JIntegral -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def payJ (β : ℝ) := 8*size β*5+64*C₂ β+shiftC
theorem pay_pos (β : ℝ) : 0 < payJ β := by
  obtain ⟨_,ha,hb⟩ := Continued.pos β
  unfold payJ C₂; positivity

theorem second_est (hl : 0 < ℓ) (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1)
    (hv : d*(-log d)^2 ≤ 1) (hh : 1 ≤ -log d) :
    |∫ t in Ioc 0 r, cost2 ℓ d t| ≤ 5*(1/d) := by
  obtain ⟨hi,hi'⟩ := second_low hl hd (hr.trans hr')
  obtain ⟨hj,hj'⟩ := second_high hl hd hr hr'
  have he : Disjoint (Ioc 0 d) (Ioc d r) := disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.1
  rw [← Ioc_union_Ioc_eq_Ioc hd.le hr,setIntegral_union he measurableSet_Ioc hi hj]
  apply ((abs_add_le _ _).trans (add_le_add hi' hj')).trans
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [hv,mul_le_mul_of_nonneg_right (by nlinarith : 2-log d+(1-log d)*(-log d)
    ≤ 5*(-log d)^2) hd.le]

theorem env_bound (β : ℝ) (hl : 0 < ℓ) (hr : ℓ/2 ≤ r) (hr' : r ≤ 1)
    (hv : ℓ/2*(-log (ℓ/2))^2 ≤ 1) (hh : 1 ≤ -log (ℓ/2)) :
    IntegrableOn (env β ℓ) (Ioc (0:ℝ) r) ∧
    (∫ t in Ioc (0:ℝ) r, env β ℓ t) ≤ payJ β * (1/(ℓ/2)) := by
  have hd : 0 < ℓ/2 := by positivity
  have hp := hd.trans_le hr
  obtain ⟨ha,hb⟩ := cost_integrable hl hd hr hr'
  obtain ⟨hc,hc'⟩ := monomial hl hp
  have h1 := hb.const_mul (8*size β)
  have h2 := ha.const_mul (64*C₂ β)
  have h3 := hc.const_mul shiftC
  have ha1 : Integrable (fun t => 8*size β*cost2 ℓ (ℓ/2) t+64*C₂ β*cost1 ℓ (ℓ/2) t)
      (volume.restrict (Ioc 0 r)) := h1.add h2
  refine ⟨ha1.add h3,?_⟩
  unfold env payJ
  rw [integral_add ha1 h3,integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul,hc']
  have hj : r^ℓ/ℓ ≤ 1/(ℓ/2) :=
    div_le_div₀ zero_le_one (rpow_le_one hp.le hr' hl.le) hd (by linarith)
  obtain ⟨_,hs,hk⟩ := Continued.pos β
  have h4 := (le_abs_self _).trans (second_est hl hd hr hr' hv hh)
  have h5 := (le_abs_self _).trans (first_cost hl hd hp hr')
  linarith only [mul_le_mul_of_nonneg_left h4 hs.le,
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ C₂ β by unfold C₂; positivity),
    mul_le_mul_of_nonneg_left hj hk.le]
end Farhi.Paper.Finer
end

/- JRem -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def budgetJ (β r : ℝ) := payJ β+2/r+penalty β r
theorem rem (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1/2)
    (hr : ℓ/2 ≤ r) (hr' : log r ≤ -1) (hs : RegularEuler.B*r ≤ 1)
    (hv1 : ℓ/2*(-log (ℓ/2))^2 ≤ 1) (hh1 : 1 ≤ -log (ℓ/2))
    (hj : IntegrableOn (J β ℓ) (Ioc 0 r)) (hi : IntegrableOn (main β ℓ) (Ioc 0 r)) :
    |(∫ t in Ioc (0:ℝ) r, main β ℓ t) - extended β ℓ + 1/(ℓ/2)*(∫ t in Ioc (0:ℝ) r, J β ℓ t)| ≤
      budgetJ β r * (1/(ℓ/2)) := by
  have hd : 0 < ℓ/2 := by positivity
  have hp := hd.trans_le hr
  have h1 := ((log_neg_iff hp).mp (show log r < 0 by linarith)).le
  obtain ⟨hE,hE'⟩ := env_bound β hl hr h1 hv1 hh1
  have he : |∫ t in Ioc (0:ℝ) r, main β ℓ t - simple ℓ t - linearized β ℓ t + 1/(ℓ/2)*J β ℓ t| ≤
      payJ β * (1/(ℓ/2)) := by
    rw [← Real.norm_eq_abs]
    apply le_trans _ hE'
    apply norm_integral_le_of_norm_le hE
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact kernel_error β hl (by linarith) ⟨ht.1,ht.2.trans h1⟩
      ((log_le_log ht.1 ht.2).trans hr') ((mul_le_mul_of_nonneg_left ht.2 RegularEuler.B_pos.le).trans hs)
  obtain ⟨hv,hv'⟩ := changeH β hl hp hr'
  have hu' := simple_int hl hu
  have hu'' := hu'.mono_set (show Ioc 0 r ⊆ Ioi (0:ℝ) from Ioc_subset_Ioi_self)
  have hi' : IntegrableOn (fun t => main β ℓ t - simple ℓ t) (Ioc 0 r) := hi.sub hu''
  have hi'' : IntegrableOn (fun t => main β ℓ t - simple ℓ t - linearized β ℓ t) (Ioc 0 r) := hi'.sub hv
  rw [integral_add hi'' (hj.const_mul _),integral_const_mul,integral_sub hi' hv,integral_sub hi hu'',hv'] at he
  have hh : extended β ℓ = (∫ t in Ioi (0:ℝ), simple ℓ t) +
      1/(ℓ/2)*(∫ x in Ioi (0:ℝ), linear β ℓ x) := by
    rw [extended]; unfold simple; rw [integral_const_mul]
  rw [hh,split hp hu',split (by linarith : 0 < -log r) (linear_int β hl)]
  have ht := tail_one hl hu hp h1
  have hg := penalty_bound β r hl
  have hb := mul_le_mul hg (le_refl (1/(ℓ/2))) (by positivity) ((abs_nonneg _).trans hg)
  rw [mul_comm _ (1/(ℓ/2)),← abs_of_pos (by positivity : 0 < 1/(ℓ/2)),← abs_mul,abs_of_pos (by positivity : 0 < 1/(ℓ/2))] at hb
  unfold budgetJ
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp ht).1,
    (abs_le.mp ht).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
end Farhi.Paper.Finer
end

/- JLow -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem J_le (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (hp : 0 < t) (hv : log t ≤ -1) :
    ‖J β ℓ t‖ ≤ scale β * cost2 ℓ (ℓ/2) t := by
  obtain ⟨ha,hb⟩ := q_bounds hl hu
  have hn : 0 < q ℓ := by linarith
  have hd : 0 < lin ℓ t := by unfold lin; positivity
  have hc := (Continued.pos β).1
  rw [J,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_mul,abs_of_pos (by positivity : 0 < q ℓ*t^ℓ)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (G_bound β hl hu hp hv)
    (by positivity)) hd.le).trans ?_
  rw [cost2,← mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
  have he : q ℓ*(ℓ/2+t) ≤ lin ℓ t := by unfold lin; nlinarith
  have ht' : 0 < 1-log t := by linarith
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ scale β*t^ℓ*(1-log t)) using 1 <;> ring

theorem J_low (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1) (hr : ℓ/2 ≤ r) (hr' : log r ≤ -1) :
    IntegrableOn (J β ℓ) (Ioc 0 r) ∧
    |∫ t in Ioc 0 (ℓ/2), J β ℓ t| ≤ scale β*(2-log (ℓ/2)) := by
  have hd : 0 < ℓ/2 := by positivity
  have h1 := ((log_neg_iff (hd.trans_le hr)).mp (show log r < 0 by linarith)).le
  have hc := (Continued.pos β).1
  have hg : ∀ᵐ t ∂volume.restrict (Ioc 0 r), ‖J β ℓ t‖ ≤ scale β * cost2 ℓ (ℓ/2) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact J_le β hl hu ht.1 ((log_le_log ht.1 ht.2).trans hr')
  constructor
  · refine (((cost_integrable hl hd hr h1).2).const_mul (scale β)).mono' ?_ hg
    unfold J G T Odd.H lin
    apply Measurable.aestronglyMeasurable
    fun_prop
  · obtain ⟨hi,hh⟩ := second_low hl hd (hr.trans h1)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (scale β))
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hr) le_rfl) hg)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hc.le
end Farhi.Paper.Finer
end

/- JReplace -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def jCost (β ℓ d t : ℝ) := scale β*(1-log d)*(4*d*(1/t^2)+(ℓ*(-log d))*(1/t))

theorem J_replace (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (hd : ℓ/2 ≤ t) (hv : log t ≤ -1) :
    ‖J β ℓ t-G β ℓ t/t‖ ≤ jCost β ℓ (ℓ/2) t := by
  have hp : 0 < t := by linarith
  have hg := log_le_log (by positivity : 0 < ℓ/2) hd
  have h1 := ((log_neg_iff hp).mp (show log t < 0 by linarith)).le
  have hc := (Continued.pos β).1
  have hq := (q_bounds hl hu).1
  have hn : t/4 ≤ lin ℓ t := by unfold lin; nlinarith
  have hL : 0 < lin ℓ t := by linarith
  have h0 : 0 ≤ 1-t^ℓ := sub_nonneg.mpr (rpow_le_one hp.le h1 hl.le)
  have he : 1-t^ℓ ≤ ℓ*(-log (ℓ/2)) := by
    rw [rpow_def_of_pos hp]
    nlinarith [add_one_le_exp (log t*ℓ)]
  have h2 : |q ℓ*t^ℓ/lin ℓ t-1/t| ≤ 4*(ℓ/2)*(1/t^2)+(ℓ*(-log (ℓ/2)))*(1/t) := by
    rw [show q ℓ*t^ℓ/lin ℓ t-1/t = -(t^ℓ*((ℓ/2)/(lin ℓ t*t))+(1-t^ℓ)*(1/t)) by
      field_simp; unfold lin; ring, abs_neg,abs_of_nonneg (by positivity)]
    apply add_le_add _ (mul_le_mul_of_nonneg_right he (by positivity))
    apply (mul_le_of_le_one_left (by positivity) (rpow_le_one hp.le h1 hl.le)).trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ ℓ*t)]
  rw [show J β ℓ t-G β ℓ t/t = G β ℓ t*(q ℓ*t^ℓ/lin ℓ t-1/t) by unfold J; ring,
    Real.norm_eq_abs,abs_mul,jCost]
  exact mul_le_mul ((G_bound β hl hu hp hv).trans
    (mul_le_mul_of_nonneg_left (by linarith) hc.le)) h2 (abs_nonneg _) (by
      have : 0 < 1-log (ℓ/2) := by linarith
      positivity)
end Farhi.Paper.Finer
end

/- JPay -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem jCost_bound (β : ℝ) (hd : 0 < d) (hr : d ≤ r)
    (hv : log r ≤ -1) (hs : d*(-log d)^2 ≤ 1) :
    IntegrableOn (jCost β (2*d) d) (Ioc d r) ∧
    (∫ t in Ioc d r, jCost β (2*d) d t) ≤ 12*scale β*(-log d) := by
  have hp := hd.trans_le hr
  have hc := (Continued.pos β).1
  have hl := (log_le_log hd hr).trans hv
  have hf : ContinuousOn (fun t : ℝ => 1/t^2) (uIcc d r) := by
    rw [uIcc_of_le hr]
    intro t ht
    have := hd.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hg : IntegrableOn (fun t : ℝ => 1/t) (Ioc d r) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    intro t ht
    have := hd.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have he : (∫ t in Ioc d r, (1:ℝ)/t^2) = -r⁻¹ - -d⁻¹ := by
    rw [← intervalIntegral.integral_of_le hr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹) _
      hf.intervalIntegrable
    rw [uIcc_of_le hr]
    intro t ht
    have h := hd.trans_le ht.1
    convert ((hasDerivAt_id' t).inv h.ne').neg using 1
    field_simp
  have hi := (hf.intervalIntegrable (μ := volume)).1.const_mul (4*d)
  have hj := hg.const_mul (2*d*(-log d))
  refine ⟨(hi.add hj).const_mul (scale β*(1-log d)),?_⟩
  unfold jCost
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul,he,
    ← intervalIntegral.integral_of_le hr,integral_one_div_of_pos hd hp,log_div hp.ne' hd.ne']
  have hh : 0 < 1-log d := by linarith
  have h1 : 4*d*(-r⁻¹ - -d⁻¹) ≤ 4 := by
    rw [show 4*d*(-r⁻¹ - -d⁻¹) = 4-4*d/r by field_simp; ring]
    exact sub_le_self _ (by positivity)
  have h2 : 2*d*(-log d)*(log r-log d) ≤ 2 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d*(-log d) from
      mul_nonneg hd.le (by linarith)) (by linarith : log r ≤ 0)]
  apply (mul_le_mul_of_nonneg_left (by linarith only [h1,h2] :
    4*d*(-r⁻¹ - -d⁻¹)+2*d*(-log d)*(log r-log d) ≤ 6) (by positivity : 0 ≤ scale β*(1-log d))).trans
  nlinarith
end Farhi.Paper.Finer
end

/- JPrimitive -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def co (β ℓ : ℝ) := 2*b+β+RegularEuler.Xi (2-ℓ)
def lead (y : ℝ) := b*y^2-2*b*y*log y
def ant (β ℓ y : ℝ) := lead y+co β ℓ*y

theorem primitive (β ℓ : ℝ) (hd : 0 < d) (hr : d ≤ r) (hv : log r ≤ -1) :
    IntegrableOn (fun t => G β ℓ t/t) (Ioc d r) ∧
    (∫ t in Ioc d r, G β ℓ t/t) = ant β ℓ (-log d)-ant β ℓ (-log r) := by
  have hc : ContinuousOn (fun t => G β ℓ t/t) (uIcc d r) := by
    rw [uIcc_of_le hr]
    intro t ht
    have hp := hd.trans_le ht.1
    have hl : 0 < -log t := by linarith [(log_le_log hp ht.2).trans hv]
    unfold G T Odd.H
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact hl.ne' | exact hp.ne' | linarith)
  refine ⟨hc.intervalIntegrable.1,?_⟩
  rw [← intervalIntegral.integral_of_le hr,show ant β ℓ (-log d)-ant β ℓ (-log r) =
    -ant β ℓ (-log r) - -ant β ℓ (-log d) by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -ant β ℓ (-log t)) _
    hc.intervalIntegrable
  rw [uIcc_of_le hr]
  intro t ht
  have hp := hd.trans_le ht.1
  have hl : 0 < -log t := by linarith [(log_le_log hp ht.2).trans hv]
  have h := (hasDerivAt_log hp.ne').neg
  convert (((((h.pow 2).const_mul b).sub ((h.const_mul (2*b)).mul
    (h.log hl.ne'))).add (h.const_mul (co β ℓ))).neg) using 1
  unfold G T Odd.H co
  have hn : log t ≠ 0 := by linarith
  simp only [Pi.neg_apply]
  field_simp
  ring
end Farhi.Paper.Finer
end

/- JDiff -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem lead_diff {y : ℝ} (hx : 1 ≤ x) (he : y = x+b) :
    |lead y-lead x| ≤ 9*x := by
  have hb := b_pos
  have hb' := Binary.b_one
  have hp : 0 < x := by linarith
  have hy : x ≤ y := by linarith
  have hq := hp.trans_le hy
  have hs : y ≤ 2*x := by linarith
  have hl : log y-log x ≤ 1 := by
    rw [← log_div hq.ne' hp.ne']
    exact (log_le_sub_one_of_pos (by positivity)).trans
      (by linarith [(div_le_iff₀ hp).mpr hs])
  have ha : 0 ≤ y^2-x^2 := by nlinarith
  have ha' : y^2-x^2 ≤ 3*x := by nlinarith
  have hg := log_nonneg hx
  have hh := log_le_log hp hy
  have hj : 0 ≤ y*log y-x*log x := sub_nonneg.mpr (mul_le_mul hy hh hg hq.le)
  have hj' : y*log y-x*log x ≤ 3*x := by
    nlinarith [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_left hl hq.le,
      mul_le_mul_of_nonneg_right (by linarith : y-x ≤ 1) hg]
  unfold lead
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hb.le ha,mul_nonneg hb.le hj,
    mul_le_of_le_one_left ha hb',mul_le_of_le_one_left hj hb']

def coC (β : ℝ) := 2+|β|+RegularEuler.B
def tailC (β r : ℝ) := |lead (-log r)|+coC β*(-log r)
def jC (β r : ℝ) := 30*scale β+9+2*coC β+tailC β r

theorem eval_ant (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1) (hr' : log r ≤ -1)
    (hR : 1 ≤ -log ℓ) :
    |ant β ℓ (-log (ℓ/2))-ant β ℓ (-log r)-lead (-log ℓ)| ≤
      (9+2*coC β+tailC β r)*(-log ℓ) := by
  have hb : |co β ℓ| ≤ coC β := by
    unfold co coC
    apply (abs_add_le _ _).trans
    apply add_le_add _ (xi_bound hl hu).2
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by linarith [b_pos] : 0 < 2*b)]
    linarith [Binary.b_one]
  have hc := (abs_nonneg _).trans hb
  have he : -log (ℓ/2) = -log ℓ+b := by rw [log_div hl.ne' (by norm_num),b]; ring
  have hh := lead_diff hR he
  have h1 : |co β ℓ*(-log (ℓ/2))| ≤ coC β*(2*(-log ℓ)) := by
    rw [abs_mul,abs_of_pos (by linarith [b_pos] : 0 < -log (ℓ/2))]
    exact mul_le_mul hb (by linarith [Binary.b_one]) (by linarith [b_pos]) hc
  have h2 : |ant β ℓ (-log r)| ≤ tailC β r := by
    apply (abs_add_le _ _).trans
    rw [tailC,abs_mul,abs_of_pos (by linarith : 0 < -log r)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by linarith))
  have h3 := h2.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h2) hR)
  rw [show ant β ℓ (-log (ℓ/2)) = lead (-log (ℓ/2))+co β ℓ*(-log (ℓ/2)) by rfl]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h3).1,(abs_le.mp h3).2]
end Farhi.Paper.Finer
end

/- JEnd -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

/-- Keep both logarithmic terms from the paper's J₁, before multiplying by -1/d. -/
theorem J_expansion (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1) (hr : ℓ/2 ≤ r)
    (hr' : log r ≤ -1) (hs : ℓ/2*(-log (ℓ/2))^2 ≤ 1) (hR : 1 ≤ -log ℓ) :
    IntegrableOn (J β ℓ) (Ioc 0 r) ∧
    |(∫ t in Ioc 0 r, J β ℓ t)-lead (-log ℓ)| ≤ jC β r*(-log ℓ) := by
  have hd : 0 < ℓ/2 := by positivity
  have hp := (Continued.pos β).1
  obtain ⟨hi,ha⟩ := J_low β hl hu hr hr'
  have hi' := hi.mono_set (Ioc_subset_Ioc_right hr)
  have hi'' := hi.mono_set (Ioc_subset_Ioc_left hd.le)
  obtain ⟨hj,hj'⟩ := primitive β ℓ hd hr hr'
  obtain ⟨hc,hc'⟩ := jCost_bound β hd hr hr' hs
  rw [show 2*(ℓ/2) = ℓ by ring] at hc hc'
  have he : |(∫ t in Ioc (ℓ/2) r, J β ℓ t) -
      (ant β ℓ (-log (ℓ/2))-ant β ℓ (-log r))| ≤ 12*scale β*(-log (ℓ/2)) := by
    rw [← hj',← integral_sub hi'' hj,← Real.norm_eq_abs]
    apply le_trans _ hc'
    apply norm_integral_le_of_norm_le hc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact J_replace β hl hu ht.1.le ((log_le_log (hd.trans ht.1) ht.2).trans hr')
  refine ⟨hi,?_⟩
  have hg := eval_ant β hl hu hr' hR
  have hX : -log (ℓ/2) ≤ 2*(-log ℓ) := by
    rw [log_div hl.ne' (by norm_num)]
    linarith [log_two_lt_d9]
  have hx := mul_le_mul_of_nonneg_left hX hp.le
  have ht := mul_le_mul_of_nonneg_left hR hp.le
  have hdj : Disjoint (Ioc 0 (ℓ/2)) (Ioc (ℓ/2) r) := disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  rw [← Ioc_union_Ioc_eq_Ioc hd.le hr,setIntegral_union hdj measurableSet_Ioc hi' hi'',jC]
  apply abs_le.mpr
  constructor <;> linarith only [hx,ht,(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hg).1,(abs_le.mp hg).2]
end Farhi.Paper.Finer
end

#print axioms Farhi.Paper.Finer.numerator
#print axioms Farhi.Paper.Finer.division
#print axioms Farhi.Paper.Finer.kernel_error
#print axioms Farhi.Paper.Finer.pay_pos
#print axioms Farhi.Paper.Finer.second_est
#print axioms Farhi.Paper.Finer.env_bound
#print axioms Farhi.Paper.Finer.rem
#print axioms Farhi.Paper.Finer.J_le
#print axioms Farhi.Paper.Finer.J_low
#print axioms Farhi.Paper.Finer.J_replace
#print axioms Farhi.Paper.Finer.jCost_bound
#print axioms Farhi.Paper.Finer.primitive
#print axioms Farhi.Paper.Finer.lead_diff
#print axioms Farhi.Paper.Finer.eval_ant
#print axioms Farhi.Paper.Finer.J_expansion
