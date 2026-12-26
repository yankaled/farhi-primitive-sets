import AbelKernel

/- Integrate -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

theorem cost_integrable (hl : 0 < ℓ) (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1) :
    IntegrableOn (cost1 ℓ d) (Ioc 0 r) ∧ IntegrableOn (cost2 ℓ d) (Ioc 0 r) := by
  have hv := hd.trans_le hr
  have h : ContinuousOn (cost1 ℓ d) (Icc 0 r) := by
    intro t ht
    have : 0 < d+t := by linarith [ht.1]
    unfold cost1
    exact ((continuousAt_id.rpow_const (Or.inr hl.le)).div
      (by fun_prop) (by positivity)).continuousWithinAt
  refine ⟨h.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc hd.le hr]
  exact (second_low hl hd (hr.trans hr')).1.union (second_high hl hd hr hr').1

theorem monomial (hl : 0 < ℓ) (hr : 0 < r) :
    IntegrableOn (fun t => t^(ℓ-1)) (Ioc (0:ℝ) r) ∧
    (∫ t in Ioc (0:ℝ) r, t^(ℓ-1)) = r^ℓ/ℓ := by
  have h : IntervalIntegrable (fun t : ℝ => t^(ℓ-1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨h.1,?_⟩
  rw [← intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,zero_rpow hl.ne',sub_zero]

def pay (β : ℝ) := 8*size β+64+8*scale β+shiftC

theorem bill_pos (r : ℝ) (hl : 0 < ℓ) : 1/(ℓ/2) ≤ bill r ℓ (ℓ/2) := by
  unfold bill
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans
    (le_add_of_nonneg_right (by positivity))

theorem integrate (β : ℝ) (hl : 0 < ℓ) (hr : ℓ/2 ≤ r) (hr' : r ≤ 1) :
    IntegrableOn (envelope β ℓ) (Ioc (0:ℝ) r) ∧
    (∫ t in Ioc (0:ℝ) r, envelope β ℓ t) ≤ pay β * bill r ℓ (ℓ/2) := by
  have hd : 0 < ℓ/2 := by positivity
  have hp := hd.trans_le hr
  obtain ⟨ha,hb⟩ := cost_integrable hl hd hr hr'
  obtain ⟨hc,hc'⟩ := monomial hl hp
  have h1 := hb.const_mul (8*size β)
  have h2 := ha.const_mul (64:ℝ)
  have h3 := hb.const_mul (8*scale β/(ℓ/2))
  have h4 := hc.const_mul shiftC
  refine ⟨((h1.add h2).add h3).add h4,?_⟩
  unfold envelope pay
  have ha1 : Integrable (fun t => 8*size β*cost2 ℓ (ℓ/2) t+64*cost1 ℓ (ℓ/2) t)
      (volume.restrict (Ioc 0 r)) := h1.add h2
  have ha2 : Integrable (fun t => 8*size β*cost2 ℓ (ℓ/2) t+64*cost1 ℓ (ℓ/2) t+
      8*scale β/(ℓ/2)*cost2 ℓ (ℓ/2) t) (volume.restrict (Ioc 0 r)) := ha1.add h3
  rw [integral_add ha2 h4,integral_add ha1 h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,hc']
  let A := ∫ t in Ioc (0:ℝ) r, cost1 ℓ (ℓ/2) t
  let B' := ∫ t in Ioc (0:ℝ) r, cost2 ℓ (ℓ/2) t
  let D := bill r ℓ (ℓ/2)
  have h0 : 0 ≤ |B'| / (ℓ/2) := by positivity
  have ha' : A ≤ D := by
    change A ≤ 1/(ℓ/2)+|A|+|B'|+|B'|/(ℓ/2)
    linarith [le_abs_self A,abs_nonneg B',show 0 < 1/(ℓ/2) by positivity]
  have hb' : B' ≤ D := by
    change B' ≤ 1/(ℓ/2)+|A|+|B'|+|B'|/(ℓ/2)
    linarith [le_abs_self B',abs_nonneg A,show 0 < 1/(ℓ/2) by positivity]
  have hi : B'/(ℓ/2) ≤ D := by
    apply (div_le_div_of_nonneg_right (le_abs_self B') hd.le).trans
    exact le_add_of_nonneg_left (by positivity)
  have hj : r^ℓ/ℓ ≤ D := by
    apply le_trans _ (bill_pos r hl)
    exact div_le_div₀ zero_le_one (rpow_le_one hp.le hr' hl.le) hd (by linarith)
  obtain ⟨hs,hv,hk⟩ := pos β
  change 8*size β*B'+64*A+8*scale β/(ℓ/2)*B'+shiftC*(r^ℓ/ℓ) ≤ _*D
  rw [show 8*scale β/(ℓ/2)*B' = 8*scale β*(B'/(ℓ/2)) by ring]
  linarith only [ha',mul_le_mul_of_nonneg_left hb' hv.le,mul_le_mul_of_nonneg_left hi hs.le,
    mul_le_mul_of_nonneg_left hj hk.le]
end Farhi.Paper.Continued
end

/- Tail -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

theorem split {f : ℝ → ℝ} (hr : 0 < r) (hi : IntegrableOn f (Ioi (0:ℝ))) :
    (∫ t in Ioi (0:ℝ), f t) = (∫ t in Ioc (0:ℝ) r, f t) + ∫ t in Ioi r, f t := by
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  have hd : Disjoint (Ioc (0:ℝ) r) (Ioi r) := disjoint_left.mpr (fun _ h1 h2 => h1.2.not_gt h2)
  exact setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hr.le))

theorem simple_int (hl : 0 < ℓ) (hu : ℓ ≤ 1/2) : IntegrableOn (simple ℓ) (Ioi (0:ℝ)) := by
  have hq : 0 < q ℓ := by linarith [(q_bounds hl (by linarith)).1]
  let a := ℓ/(2*q ℓ)
  have ha : 0 < a := by unfold a; positivity
  have he : ∀ t : ℝ, q ℓ*t/(ℓ/2) = t/a := by intro t; unfold a; field_simp
  have hs : 0 < sin (π*ℓ) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hi : IntegrableOn (fun t : ℝ => t^(ℓ-1)/(1+t/a)) (Ioi 0) := by
    by_contra hn
    have hv := beta_change ha hl (by linarith)
    rw [integral_undef hn] at hv
    exact (show 0 < a^ℓ*(π/sin (π*ℓ)) by positivity).ne hv
  unfold simple
  simp_rw [he]
  exact hi.const_mul _

theorem tail_one (hl : 0 < ℓ) (hu : ℓ ≤ 1/2) (hr : 0 < r) (hr' : r ≤ 1) :
    |∫ t in Ioi r, simple ℓ t| ≤ (2/r)*(1/(ℓ/2)) := by
  have hq : 0 < q ℓ := by linarith [(q_bounds hl (by linarith)).1]
  have hx : ℓ-2 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hx hr).mul_const (1/(ℓ/2))
  have hb : ∀ᵐ t ∂volume.restrict (Ioi r), ‖simple ℓ t‖ ≤ t^(ℓ-2)*(1/(ℓ/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := hr.trans ht
    have ha : 0 < 1+q ℓ*t/(ℓ/2) := by positivity
    rw [simple,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_pos hq,
      abs_of_pos (by positivity : 0 < (ℓ/2)^2),abs_of_pos (by positivity : 0 < t^(ℓ-1)/(1+q ℓ*t/(ℓ/2))),
      show t^(ℓ-1) = t^(ℓ-2)*t by rw [← rpow_add_one hp.ne',show ℓ-2+1 = ℓ-1 by ring]]
    field_simp
    linarith
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi hb).trans
  rw [integral_mul_const,integral_Ioi_rpow_of_lt hx hr]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := rpow_le_rpow_of_exponent_ge hr hr' (by linarith : (-1:ℝ) ≤ ℓ-2+1)
  rw [rpow_neg_one,← one_div] at he
  rw [neg_div,← div_neg]
  exact (div_le_div₀ (by positivity) he (by norm_num : (0:ℝ)<1/2) (by linarith)).trans_eq (by ring)
end Farhi.Paper.Continued
end

/- LinearEnd -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

theorem linear_int (β : ℝ) (hl : 0 < ℓ) : IntegrableOn (linear β ℓ) (Ioi (0:ℝ)) := by
  let A := 2*b*log ℓ+β+Xi2
  let g := fun u => exp (-u)*u*(2*b/ℓ) - log u*exp (-u)*(2*b) + exp (-u)*A
  have hi : IntegrableOn g (Ioi (0:ℝ)) :=
    ((Laplace.exp_int.mul_const _).sub (log_moment.mul_const _)).add
      ((integrableOn_exp_neg_Ioi 0).mul_const A)
  have he : IntegrableOn g ((fun x : ℝ => ℓ*x) '' Ioi 0) :=
    hi.mono_set (by rintro _ ⟨x,hx,rfl⟩; exact mul_pos hl hx)
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun y => ℓ*y) ℓ (Ioi 0) x :=
    fun x _ => by simpa using ((hasDerivAt_id' x).const_mul ℓ).hasDerivWithinAt (s := Ioi 0)
  have hu : InjOn (fun x : ℝ => ℓ*x) (Ioi (0:ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hl.ne' h
  have ha := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hu g).mp he
  apply (IntegrableOn.congr_fun (ha.div_const ℓ)) _ measurableSet_Ioi
  intro x hx
  have hp : 0 < x := hx
  dsimp only [g,linear,A]
  rw [smul_eq_mul,abs_of_pos hl,neg_mul,log_mul hl.ne' hp.ne']
  field_simp
  ring

def penalty (β r : ℝ) :=
  ∫ x in Ioc (0:ℝ) (-log r), |2*b*(x-log x)+β+Xi2|

theorem penalty_bound (β r : ℝ) (hl : 0 < ℓ) :
    |∫ x in Ioc (0:ℝ) (-log r), linear β ℓ x| ≤ penalty β r := by
  have hi : IntervalIntegrable (fun x => 2*b*(x-log x)+β+Xi2) volume (0:ℝ) (-log r) := by
    have hx : IntervalIntegrable (fun x => x) volume (0:ℝ) (-log r) :=
      continuous_id.intervalIntegrable _ _
    exact (((hx.sub intervalIntegral.intervalIntegrable_log').const_mul _).add
      intervalIntegrable_const).add intervalIntegrable_const
  rw [← Real.norm_eq_abs]
  unfold penalty
  apply norm_integral_le_of_norm_le hi.1.abs
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := hx.1
  rw [linear,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith))

theorem changeH (β : ℝ) (hl : 0 < ℓ) (hr : 0 < r) (hr' : log r ≤ -1) :
    IntegrableOn (linearized β ℓ) (Ioc (0:ℝ) r) ∧
    (∫ t in Ioc (0:ℝ) r, linearized β ℓ t) = 1/(ℓ/2)*(∫ x in Ioi (-log r), linear β ℓ x) := by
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
  have hf : EqOn (fun t : ℝ => (1/(ℓ/2))*(|-t⁻¹| • linear β ℓ (Odd.H t)))
      (linearized β ℓ) (Ioo 0 r) := by
    intro t ht
    have hp := ht.1
    dsimp only [linear,linearized,T]
    rw [smul_eq_mul,abs_neg,abs_of_pos (inv_pos.mpr hp),rpow_sub_one hp.ne',rpow_def_of_pos hp,
      show -ℓ*Odd.H t = log t*ℓ by unfold Odd.H; ring]
    ring
  have hi : IntegrableOn (linear β ℓ) (Odd.H '' Ioo 0 r) := by
    rw [he]
    exact (linear_int β hl).mono_set (Ioi_subset_Ioi (by linarith))
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,integral_Ioc_eq_integral_Ioo,← he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hu,← integral_const_mul]
  exact ⟨IntegrableOn.congr_fun (((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hu _).mp hi).const_mul
    (1/(ℓ/2))) hf measurableSet_Ioo,(setIntegral_congr_fun measurableSet_Ioo hf).symm⟩
end Farhi.Paper.Continued
end

/- Remainder -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

def budget (β r : ℝ) := pay β+2/r+penalty β r
theorem budget_pos (β : ℝ) (hr : 0 < r) : 0 < budget β r := by
  obtain ⟨ha,hb,hc⟩ := pos β
  have he : 0 ≤ penalty β r := integral_nonneg fun _ => abs_nonneg _
  unfold budget pay
  positivity

theorem remainder (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1/2)
    (hr : ℓ/2 ≤ r) (hr' : log r ≤ -1) (hs : B*r ≤ 1)
    (hi : IntegrableOn (main β ℓ) (Ioc 0 r)) :
    |(∫ t in Ioc (0:ℝ) r, main β ℓ t) - extended β ℓ| ≤
      budget β r * bill r ℓ (ℓ/2) := by
  have hd : 0 < ℓ/2 := by positivity
  have hp := hd.trans_le hr
  have h1 := ((log_neg_iff hp).mp (show log r < 0 by linarith)).le
  obtain ⟨hE,hE'⟩ := integrate β hl hr h1
  have he : |∫ t in Ioc (0:ℝ) r, main β ℓ t - simple ℓ t - linearized β ℓ t| ≤
      pay β * bill r ℓ (ℓ/2) := by
    rw [← Real.norm_eq_abs]
    apply le_trans _ hE'
    apply norm_integral_le_of_norm_le hE
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact kernel_error β hl (by linarith) ⟨ht.1,ht.2.trans h1⟩
      ((log_le_log ht.1 ht.2).trans hr') ((mul_le_mul_of_nonneg_left ht.2 B_pos.le).trans hs)
  obtain ⟨hv,hv'⟩ := changeH β hl hp hr'
  have hu' := simple_int hl hu
  have hu'' := hu'.mono_set (show Ioc 0 r ⊆ Ioi (0:ℝ) from Ioc_subset_Ioi_self)
  have hi' : IntegrableOn (fun t => main β ℓ t - simple ℓ t) (Ioc 0 r) := hi.sub hu''
  rw [integral_sub hi' hv,integral_sub hi hu'',hv'] at he
  have hh : extended β ℓ = (∫ t in Ioi (0:ℝ), simple ℓ t) +
      1/(ℓ/2)*(∫ x in Ioi (0:ℝ), linear β ℓ x) := by
    rw [extended]; unfold simple; rw [integral_const_mul]
  rw [hh,split hp hu',split (by linarith : 0 < -log r) (linear_int β hl)]
  have ht := (tail_one hl hu hp h1).trans (mul_le_mul_of_nonneg_left (bill_pos r hl)
    (by positivity : 0 ≤ 2/r))
  have hg := penalty_bound β r hl
  have hb := mul_le_mul hg (bill_pos r hl) (by positivity) ((abs_nonneg _).trans hg)
  rw [mul_comm _ (1/(ℓ/2)),← abs_of_pos (by positivity : 0 < 1/(ℓ/2)),← abs_mul] at hb
  unfold budget
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp ht).1,
    (abs_le.mp ht).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
end Farhi.Paper.Continued
end

/- Cont -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

def kernel (β z t : ℝ) :=
  t^(-z)*(reg z t*(1+t*T β t)/(1-(z/2)*exp (-(b*t)))-P z/(1-z/2))
def correction (r z : ℝ) := (P z*r^(1-z)/(1-z/2)-1)/(1-z)
def D (r β z : ℝ) := (∫ t in Ioc (0:ℝ) r, kernel β z t)+correction r z

/-- Equation (cont), for the actual layer series near 2 on the real axis. -/
def Formula (β r : ℝ) :=
  ∀ᶠ z in 𝓝[<] (2:ℝ), IntegrableOn (kernel β z) (Ioc 0 r) ∧
    abelSum (sequence (test r β 0 0)) z = D r β z

def Continuation (β : ℝ) := ∀ᶠ r in 𝓝[>] (0:ℝ), Formula β r
def cap := |P2|+1

theorem cap_pos : 0 < cap := by unfold cap; positivity

theorem cap_near : ∀ᶠ z in 𝓝[<] (2:ℝ), |P z| ≤ cap := by
  have ht : Tendsto P (𝓝[<] (2:ℝ)) (𝓝 P2) :=
    AtEquality.P_derivative.continuousAt.continuousWithinAt
  exact (ht.abs.eventually (gt_mem_nhds (by unfold cap; linarith : |P2| < cap))).mono
    fun _ h => le_of_lt h

theorem kernel_eq (β : ℝ) (hz : z ∈ Icc (1:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    kernel β z t = P z * main β (2-z) t := by
  unfold kernel main den
  rw [representation ht hz,sub_sub_cancel,show 2-z-2 = -z by ring,
    show 1-(2-z)/2 = z/2 by ring,show (2-z)/2 = 1-z/2 by ring]
  ring

theorem normalize_integral (β : ℝ) (hz : z ∈ Icc (1:ℝ) 2) (hr : r ≤ 1)
    (hi : IntegrableOn (kernel β z) (Ioc 0 r)) :
    IntegrableOn (main β (2-z)) (Ioc 0 r) ∧
    D r β z = P z*(∫ t in Ioc (0:ℝ) r, main β (2-z) t)+correction r z := by
  have he : EqOn (kernel β z) (fun t => P z * main β (2-z) t) (Ioc (0:ℝ) r) :=
    fun _ h => kernel_eq β hz ⟨h.1,h.2.trans hr⟩
  constructor
  · refine IntegrableOn.congr_fun (hi.div_const (P z)) ?_ measurableSet_Ioc
    intro t ht
    simp only [he ht,mul_div_cancel_left₀ _ (P_pos hz).ne']
  · rw [D,setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul]

theorem correction_bound (hz : z ∈ Ico (3/2:ℝ) 2) (hp : |P z| ≤ cap) (hr : 0 < r) (hr' : r ≤ 1) :
    |correction r z| ≤ 2*(cap/r+1)*bill r (2-z) ((2-z)/2) := by
  have hv := cap_pos
  have h1 := hz.1
  have h2 := hz.2
  have hd : 0 < 1-z/2 := by linarith
  have ht : 1/2 ≤ |1-z| := by linarith [neg_le_abs (1-z)]
  have ha := rpow_le_rpow_of_exponent_ge hr hr' (by linarith : (-1:ℝ) ≤ 1-z)
  rw [rpow_neg_one,← one_div] at ha
  have hb := mul_le_mul hp ha (by positivity) hv.le
  have hc : |P z*r^(1-z)/(1-z/2)-1| ≤ (cap/r+1)*(1/(1-z/2)) := by
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (rpow_pos_of_pos hr _),abs_one]
    apply (add_le_add (div_le_div_of_nonneg_right hb hd.le) le_rfl).trans
    have hm := (one_le_div hd).mpr (by linarith : 1-z/2 ≤ 1)
    linarith only [hm,show cap*(1/r)/(1-z/2) = cap/r*(1/(1-z/2)) by ring]
  rw [correction,abs_div]
  have he := div_le_div₀ ((abs_nonneg _).trans hc) hc (by norm_num : (0:ℝ)<1/2) ht
  apply he.trans
  rw [show 1-z/2 = (2-z)/2 by ring,show (cap/r+1)*(1/((2-z)/2))/(1/2) =
      2*(cap/r+1)*(1/((2-z)/2)) by ring]
  exact mul_le_mul_of_nonneg_left (bill_pos r (by linarith)) (by positivity)
end Farhi.Paper.Continued
end

/- OnlyCont -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

theorem replacement (h : Continuation β) : Replacement β := by
  have hb := B_pos
  have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), Formula β r ∧ 0 < r ∧ r < exp (-1) ∧ r < 1/B := by
    filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-1))),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < 1/B))] with r hf hr h1 h2
    exact ⟨hf,hr,h1,h2⟩
  obtain ⟨r,hf,hr0,hr1,hr2⟩ := hg.exists
  have hr : 0 < r := hr0
  have hlog : log r ≤ -1 := (log_le_iff_le_exp hr).mpr (show r < exp (-1) from hr1).le
  have hs : B*r ≤ 1 := by linarith [(le_div_iff₀ hb).mp (show r < 1/B from hr2).le]
  have h1 := ((log_neg_iff hr).mp (by linarith : log r < 0)).le
  have hv := cap_pos
  have hu := budget_pos β hr
  refine ⟨r,cap*budget β r+2*(cap/r+1),hr,hlog,by positivity,?_⟩
  filter_upwards [hf,cap_near,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (3/2:ℝ) < 2)),mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by linarith : 2-2*r < 2))] with z hz hp h2 h3 h4
  have hz2 : z < 2 := h2
  have hz1 : 3/2 < z := h3
  have hz0 : 2-2*r < z := h4
  have hl : 0 < 2-z := by linarith
  have hδ : (2-z)/2 ≤ r := by linarith
  obtain ⟨hi,hd⟩ := normalize_integral β ⟨by linarith,hz2.le⟩ h1 hz.1
  have he := remainder β hl (by linarith) hδ hlog hs hi
  have hc := correction_bound ⟨hz1.le,hz2⟩ hp hr h1
  rw [hz.2,hd,add_sub_right_comm,← mul_sub,add_mul (cap*budget β r) _ (bill _ _ _)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,mul_assoc cap]
  exact add_le_add (mul_le_mul hp he (abs_nonneg _) hv.le) hc

theorem lemma13_real (h : Continuation β) : Laplace.Pole β := pole (replacement h)

theorem theorem2 (h : ∀ β > betaStar, Continuation β) : Theorem2 ∧ WeightedCorollary3 :=
  OddProof.theorem2 (fun _ hb => replacement (h _ hb))
end Farhi.Paper.Continued
end

#print axioms Farhi.Paper.Continued.cost_integrable
#print axioms Farhi.Paper.Continued.monomial
#print axioms Farhi.Paper.Continued.bill_pos
#print axioms Farhi.Paper.Continued.integrate
#print axioms Farhi.Paper.Continued.split
#print axioms Farhi.Paper.Continued.simple_int
#print axioms Farhi.Paper.Continued.tail_one
#print axioms Farhi.Paper.Continued.linear_int
#print axioms Farhi.Paper.Continued.penalty_bound
#print axioms Farhi.Paper.Continued.changeH
#print axioms Farhi.Paper.Continued.budget_pos
#print axioms Farhi.Paper.Continued.remainder
#print axioms Farhi.Paper.Continued.cap_pos
#print axioms Farhi.Paper.Continued.cap_near
#print axioms Farhi.Paper.Continued.kernel_eq
#print axioms Farhi.Paper.Continued.normalize_integral
#print axioms Farhi.Paper.Continued.correction_bound
#print axioms Farhi.Paper.Continued.replacement
#print axioms Farhi.Paper.Continued.lemma13_real
#print axioms Farhi.Paper.Continued.theorem2
