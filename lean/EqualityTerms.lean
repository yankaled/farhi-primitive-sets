import SharpConstant

/- AddedBound -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def bump (K t : ℝ) := AtEquality.term K (Odd.H t)
def cK (K : ℝ) := 4*b+|K|
def C₀ := 2*Disk.L*Disk.bound
def C₁ := 16*(C₀+Disk.bound)

theorem cK_pos (K : ℝ) : 0 < cK K := by unfold cK; have := b_pos; positivity
theorem C₀_pos : 0 < C₀ := by unfold C₀; have := L_pos; have := bound_pos; positivity
theorem C₁_pos : 0 < C₁ := by unfold C₁; have := C₀_pos; have := bound_pos; positivity

theorem bump_bound (K : ℝ) (hh : log t ≤ -1) : |bump K t| ≤ cK K := by
  have h : 1 ≤ Odd.H t := by unfold Odd.H; linarith
  have hp := zero_lt_one.trans_le h
  unfold bump AtEquality.term cK
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (by have := b_pos; positivity) (log_nonneg h))]
  linarith only [mul_le_mul_of_nonneg_left (show log (Odd.H t) ≤ Odd.H t by
    linarith [log_le_sub_one_of_pos hp]) b_pos.le,mul_le_mul_of_nonneg_left h (abs_nonneg K)]

theorem dyad_eq (z t : ℝ) : 1-z*dyad t = den (2-z) t := by unfold dyad den; ring

theorem ratio_estimate (hz : z ∈ Ioo (1:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) (hs : Disk.L*t ≤ 1) :
    |(2-z)*realF z t-2*P z| ≤ C₁*t/((2-z)/2+t) := by
  let d := (2-z)/2
  have h1 := hz.1
  have h2 := hz.2
  have hd : 0 < d := by unfold d; linarith
  have hz0 : 0 < z := by linarith
  have hp := ht.1
  have h3 := Ioo_subset_Icc_self hz
  have h4 : ‖(z:ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz0]; exact h2.le
  obtain ⟨h5,_,h6⟩ := exp_bounds h4 ht hs
  rw [real_e h2.le le_rfl,real_start h3,Complex.norm_real,Real.norm_eq_abs] at h5
  rw [real_e h2.le hp.le,real_e h2.le le_rfl,real_start h3,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h6
  obtain ⟨ha,_,_,he⟩ := den_bounds (by linarith : 0 < 2-z) (by linarith) ht
  let a := den (2-z) t
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have ht' : d ≤ 1 := by unfold d; linarith
  have heq : (2-z)*realF z t-2*P z =
      2*(d*(exp (logP z t)-P z) + P z*(d-a))/a := by
    rw [realF,dyad_eq]
    change (2-z)*(exp (logP z t)/a)-2*P z = _
    field_simp
    unfold d; ring
  have hv := mul_le_of_le_one_left (abs_nonneg (exp (logP z t)-P z)) ht'
  have hw : |d-a| ≤ t := (abs_sub_comm _ _).le.trans he
  rw [heq,abs_div,abs_of_pos ha',abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h7 := abs_add_le (d*(exp (logP z t)-P z)) (P z*(d-a))
  rw [abs_mul,abs_mul,abs_of_pos hd] at h7
  have h8 := h7.trans (add_le_add (hv.trans h6) (mul_le_mul h5 hw (abs_nonneg _) bound_pos.le))
  have hi := mul_le_mul_of_nonneg_left h8 (by norm_num : (0:ℝ)≤2)
  apply (div_le_div₀ ((by positivity : 0 ≤ 2*|d*(exp (logP z t)-P z) + P z*(d-a)|).trans hi)
    hi (by positivity) ha).trans
  unfold C₁ C₀
  exact le_of_eq (by field_simp; ring)
end Farhi.Paper.Finer
end

/- Bump -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

def pure (K ℓ t : ℝ) := t^(ℓ-1)*bump K t
def addInt (K z t : ℝ) := dirichlet z t*(t*bump K t)

theorem pure_int (K : ℝ) (hr : admissible r) (hl : 0 < ℓ) :
    IntegrableOn (pure K ℓ) (Ioc 0 r) := by
  apply ((monomial hl hr.1).1.mul_const (cK K)).mono'
  · unfold pure bump AtEquality.term Odd.H; fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [pure,Real.norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos ht.1 _)]
  exact mul_le_mul_of_nonneg_left (bump_bound K (conditions hr ht).2.1)
    (rpow_nonneg ht.1.le _)

theorem pure_eq (K ℓ : ℝ) (hr : 0 < r) :
    (∫ t in Ioc (0:ℝ) r, pure K ℓ t) = AtEquality.extraIntegral (-log r) K ℓ := by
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
  rw [AtEquality.extraIntegral,← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hu,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hp := ht.1
  dsimp only [pure,bump,AtEquality.damp]
  rw [smul_eq_mul,abs_neg,abs_of_pos (inv_pos.mpr hp),rpow_sub_one hp.ne',rpow_def_of_pos hp,
    show -ℓ*Odd.H t = log t*ℓ by unfold Odd.H; ring]
  ring

theorem add_eq (K : ℝ) (hz : z ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    addInt K z t = pure K (2-z) t * realF z t := by
  rw [addInt,dirichlet_wide hz ht,pure,show 2-z-1 = -z+1 by ring,rpow_add_one ht.1.ne']
  ring

theorem add_integrable (K : ℝ) (hz : z ∈ Ioo (0:ℝ) 2) (hr : admissible r) :
    IntegrableOn (addInt K z) (Ioc 0 r) := by
  have hw : ‖(z:ℂ)‖ < 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1]; exact hz.2
  have hi := pure_int K hr (sub_pos.mpr hz.2)
  have hu : ContinuousOn (realF z) (Ioc 0 r) := by
    have hc : ContinuousOn (fun t => (Disk.F z t).re) (Ioc 0 r) :=
      fun t ht => (Complex.continuous_re.continuousAt.comp (F_cont hw (conditions hr ht).1)).continuousWithinAt
    apply hc.congr
    intro t ht
    exact (congrArg Complex.re (real_F hz.2.le ht.1.le)).symm
  have he : IntegrableOn (fun t => pure K (2-z) t*realF z t) (Ioc 0 r) := by
    apply (hi.norm.mul_const (3*Disk.bound/lo ‖(z:ℂ)‖)).mono'
      (hi.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Ioc))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ha,_,hb⟩ := conditions hr ht
    have he := (F_bounds le_rfl hw (Ioo_subset_Ioc_self ha) hb).1
    rw [real_F hz.2.le ht.1.le,Complex.norm_real] at he
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  apply he.congr_fun _ measurableSet_Ioc
  intro t ht
  exact (add_eq K hz (Ioo_subset_Ioc_self (conditions hr ht).1)).symm
end Farhi.Paper.Finer
end

/- BumpSum -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

open scoped ArithmeticFunction.Omega

def inc (K z : ℝ) (n : ℕ) (t : ℝ) := dTerm z t n*(t*bump K t)
theorem add_sum (K : ℝ) (hz : z ∈ Ioo (0:ℝ) 2) (hr : admissible r) :
    HasSum (fun n => ∫ t in Ioc (0:ℝ) r, inc K z n t)
      (∫ t in Ioc (0:ℝ) r, addInt K z t) := by
  let f := fun n t => dTerm z t n * |t*bump K t|
  have hi := add_integrable K hz hr
  apply hasSum_integral_of_dominated_convergence f
  · intro n
    unfold inc dTerm bump AtEquality.term Odd.H; fun_prop
  · intro n
    apply ae_of_all
    intro t
    rw [inc,Real.norm_eq_abs,abs_mul,abs_of_nonneg (dTerm_nonneg hz.1.le t n)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (sum_wide hz ht.1).mul_right _
  · apply IntegrableOn.congr_fun hi.abs _ measurableSet_Ioc
    intro t ht
    change |addInt K z t| = ∑' n, dTerm z t n*|t*bump K t|
    rw [tsum_mul_right,addInt,abs_mul,abs_of_nonneg (show 0 ≤ dirichlet z t from
      tsum_nonneg fun n => dTerm_nonneg hz.1.le _ _)]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (sum_wide hz ht.1).hasSum.mul_right _

theorem integrable_one (n : ℕ) (hr : admissible r) :
    IntegrableOn (fun t => exp (-Paper.L n*t)*(1+t*Continued.T betaStar t)) (Ioc 0 r) ∧
    IntegrableOn (fun t => exp (-Paper.L n*t)*(t*bump K t)) (Ioc 0 r) := by
  have he : 0 ≤ Paper.L n := by
    by_cases hn : n = 0
    · simp [Paper.L,hn]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hx (t : ℝ) (ht : t ∈ Ioc (0:ℝ) r) : |exp (-Paper.L n*t)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le
  constructor
  · apply (integrableOn_const (C := 1+2*(2+|betaStar|)) (measure_Ioc_lt_top (μ := volume) (a := 0) (b := r)).ne).mono'
    · unfold Continued.T Odd.H; fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := ht.1
    have hh := (conditions hr ht).2.1
    have hv := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv,← one_div] at hv
    have hu : t*(1-log t) ≤ 2 := by linarith [(le_div_iff₀ hp).mp (by linarith : 1-log t ≤ 1/t)]
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hx t ht)).trans
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left (T_bound betaStar hp hh) hp.le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ 2+|betaStar| by positivity)]
  · apply (integrableOn_const (C := cK K) (measure_Ioc_lt_top (μ := volume) (a := 0) (b := r)).ne).mono'
    · unfold bump AtEquality.term Odd.H; fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (mul_nonneg ht.1.le (abs_nonneg _)) (hx t ht)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (conditions hr ht).1.2.le).trans
        (bump_bound K (conditions hr ht).2.1))
end Farhi.Paper.Finer
end

/- BumpLayer -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

open scoped ArithmeticFunction.Omega
def change (r K : ℝ) (n : ℕ) := test r betaStar (4*b) K n - test r betaStar 0 0 n

theorem inc_int (K z : ℝ) (hr : admissible r) (n : ℕ) :
    (∫ t in Ioc (0:ℝ) r, inc K z n t) = change r K n * z^Ω n := by
  by_cases hn : n = 0
  · subst n
    have he : EqOn (inc K z 0) (fun _ => (0:ℝ)) (Ioc 0 r) := fun t ht => by
      simp [inc,dTerm_zero z ht.1]
    rw [setIntegral_congr_fun measurableSet_Ioc he]
    simp [change,test]
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨ha,hb⟩ := integrable_one (K := K) n hr
  have hf : (∫ t in Ioc (0:ℝ) r, exp (-Paper.L n*t)*
      (1+t*(Continued.T betaStar t + bump K t))) =
      (∫ t in Ioc (0:ℝ) r, exp (-Paper.L n*t)*(1+t*Continued.T betaStar t)) +
      (∫ t in Ioc (0:ℝ) r, exp (-Paper.L n*t)*(t*bump K t)) := by
    rw [← integral_add ha hb]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    ring
  have h : change r K n = (∫ t in Ioc (0:ℝ) r, exp (-Paper.L n*t)*(t*bump K t))/n := by
    unfold change test
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo]
    simp only [zero_mul,sub_zero,zero_div,add_zero]
    unfold Continued.T bump AtEquality.term at hf
    rw [hf,add_div,add_sub_cancel_left]
    rfl
  rw [h,← integral_div,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have he : (n:ℝ)^(-(1+t)) = exp (-(Paper.L n)*t)/n := by
    rw [rpow_def_of_pos hp,Paper.L,show log n * -(1+t) = -log n*t+ -log n by ring,
      exp_add,exp_neg (log n),exp_log hp,div_eq_mul_inv]
  simp only [inc,dTerm,he]
  ring

theorem diff_sum (K : ℝ) (hz : z ∈ Ioo (0:ℝ) 2) (hr : admissible r) :
    HasSum (fun k => (sequence (test r betaStar (4*b) K) k -
      sequence (test r betaStar 0 0) k)*z^k) (∫ t in Ioc (0:ℝ) r, addInt K z t) := by
  have hi : HasSum (fun n => change r K n*z^Ω n) (∫ t in Ioc (0:ℝ) r, addInt K z t) :=
    (add_sum K hz hr).congr_fun fun n => (inc_int K z hr n).symm
  have ho := series_int betaStar (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) hr
  apply (hi.tsum_fiberwise (fun n => Ω n)).congr_fun
  intro k
  have hb : Summable (fun n : layer k => test r betaStar 0 0 n.val) := by
    have ho' := (ho.summable.subtype (layer k)).div_const ((1/2:ℝ)^k)
    apply ho'.congr
    intro n
    simp only [Function.comp_apply,part_int betaStar _ hr,show Ω n.val = k from n.property]
    field_simp
  have hg : Summable (fun n : layer k => change r K n.val) := by
    have hi' := (hi.summable.subtype (layer k)).div_const (z^k)
    apply hi'.congr
    intro n
    simp only [Function.comp_apply,show Ω n.val = k from n.property]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hz.1.ne')
  have hf : Summable (fun n : layer k => test r betaStar (4*b) K n.val) :=
    (hg.add hb).congr fun n => sub_add_cancel _ _
  rw [sequence,sequence,value,value,← hf.tsum_sub hb,← tsum_mul_right]
  change _ = ∑' n : layer k, change r K n.val*z^Ω n.val
  apply tsum_congr
  intro n
  rw [show Ω n.val = k from n.property]
  rfl
end Farhi.Paper.Finer
end

/- AddCost -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem start_sum (hr : admissible r) (hz : z ∈ Ioo (1:ℝ) 2) :
    HasSum (fun k => co r betaStar k*z^k) (baseSeries r z) := by
  have hw : ‖(z:ℂ)‖ < 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hz.1] : 0 < z)]
    exact hz.2
  have h := disk_series betaStar hr hw
  rw [(agreement betaStar hr hz).2] at h
  have hu : HasSum (fun k => co r betaStar k*z^k) (Continued.D r betaStar z) := by
    apply Complex.hasSum_ofReal.mp
    exact h.congr_fun fun n => by push_cast; rfl
  exact hu.summable.hasSum

theorem diff_identity (K : ℝ) (hr : admissible r) (hz : z ∈ Ioo (1:ℝ) 2) :
    finalSeries r K z - baseSeries r z = ∫ t in Ioc (0:ℝ) r, addInt K z t := by
  have he := (diff_sum K ⟨by linarith [hz.1],hz.2⟩ hr).add (start_sum hr hz)
  have hh : HasSum (fun k => (sequence (test r betaStar (4*b) K) k-1)*z^k)
      ((∫ t in Ioc (0:ℝ) r, addInt K z t)+baseSeries r z) := by
    apply he.congr_fun
    intro n; unfold co; ring
  exact sub_eq_iff_eq_add.mpr hh.tsum_eq

theorem cost_log (hd : 0 < d) (hr : 0 < r) (hr' : d+r ≤ 2) :
    IntegrableOn (fun t => 1/(d+t)) (Ioc (0:ℝ) r) ∧
    (∫ t in Ioc (0:ℝ) r, 1/(d+t)) ≤ b-log d := by
  have hi : ContinuousOn (fun t => 1/(d+t)) (Icc (0:ℝ) r) := by
    intro t ht
    have : 0 < d+t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity)
  have hi' : IntervalIntegrable (fun t => 1/(d+t)) volume 0 r := hi.intervalIntegrable_of_Icc hr.le
  refine ⟨hi'.1,?_⟩
  have he : (∫ t in (0:ℝ)..r, 1/(d+t)) = log (d+r)-log (d+0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (d+t)) _ hi'
    rw [uIcc_of_le hr.le]
    intro t ht
    exact ((hasDerivAt_id' t).const_add d).log (by linarith [ht.1])
  rw [← intervalIntegral.integral_of_le hr.le,he,add_zero]
  unfold b; linarith [log_le_log (by positivity) hr']

theorem added_point (K : ℝ) (hr : admissible r) (hz : z ∈ Ioo (1:ℝ) 2)
    (ht : t ∈ Ioc (0:ℝ) r) :
    |(2-z)*addInt K z t-2*P z*pure K (2-z) t| ≤
      C₁*cK K*(1/((2-z)/2+t)) := by
  obtain ⟨hi,hh,hs⟩ := conditions hr ht
  have ht' := Ioo_subset_Ioc_self hi
  have hp := ht.1
  have hd := sub_pos.mpr hz.2
  have hc := C₁_pos
  have hk := cK_pos K
  rw [add_eq K ⟨by linarith [hz.1],hz.2⟩ ht',mul_comm (pure _ _ _),← mul_assoc,
    ← sub_mul,abs_mul,pure,abs_mul,abs_of_pos (rpow_pos_of_pos hp _)]
  apply (mul_le_mul (ratio_estimate hz ht' hs)
    (mul_le_mul_of_nonneg_left (bump_bound K hh) (rpow_nonneg hp.le _)) (by positivity) (by positivity)).trans
  rw [rpow_sub_one hp.ne']
  have he : C₁*t/((2-z)/2+t)*(t^(2-z)/t*cK K) = C₁*cK K*(1/((2-z)/2+t))*t^(2-z) := by
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (by positivity) (rpow_le_one hp.le hi.2.le hd.le)
end Farhi.Paper.Finer
end

/- Added -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem added (K : ℝ) (hr : admissible r) : AtEquality.Added r K := by
  apply IsBigO.of_bound (C₁*cK K*3)
  filter_upwards [R_top.eventually (eventually_ge_atTop 1),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)<2))] with z hR h2 h1
  have hz : z ∈ Ioo (1:ℝ) 2 := ⟨h1,h2⟩
  have h0 := sub_pos.mpr hz.2
  have hd : 0 < (2-z)/2 := by positivity
  have hv := (log_neg_iff hr.1).mp (by linarith [hr.2.1] : log r < 0)
  obtain ⟨hf,hg⟩ := cost_log hd hr.1 (by linarith [hz.1])
  have hi := (add_integrable K ⟨by linarith [hz.1],hz.2⟩ hr).const_mul (2-z)
  have hj := (pure_int K hr h0).const_mul (2*P z)
  rw [diff_identity K hr hz,← pure_eq K _ hr.1,← integral_const_mul,← integral_const_mul,
    ← integral_sub hi hj,Real.norm_of_nonneg (by linarith : 0 ≤ R z)]
  have hb : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) r),
      ‖(2-z)*addInt K z t-2*P z*pure K (2-z) t‖ ≤ C₁*cK K*(1/((2-z)/2+t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact added_point K hr hz ht
  apply (norm_integral_le_of_norm_le (hf.const_mul (C₁*cK K)) hb).trans
  rw [integral_const_mul]
  have hc := C₁_pos
  have hk := cK_pos K
  have h : b-log ((2-z)/2) ≤ 3*R z := by
    rw [log_div h0.ne' (by norm_num)]
    unfold R at *
    rw [one_div,log_inv] at hR ⊢
    unfold b
    linarith [log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left (hg.trans h) (mul_pos hc hk).le]
end Farhi.Paper.Finer
end

/- BetaFine -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem sine_error (hl : 0 < ℓ) (hu : π*ℓ ≤ 1) :
    |π/sin (π*ℓ)-1/ℓ| ≤ π^2 * ℓ := by
  have hp := mul_pos pi_pos hl
  have h1 := sin_gt_sub_cube hp hu
  have h2 := pow_le_pow_left₀ hp.le hu 2
  have h3 : π*ℓ/2 ≤ sin (π*ℓ) := by nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  have hs : 0 < sin (π*ℓ) := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hl hs).mpr (by linarith [sin_le hp.le]))),
    div_sub_div _ _ hs.ne' hl.ne',div_le_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_right h3 (show 0 ≤ π^2*ℓ^2 by positivity),
    show 0 < π^3*ℓ^3 by positivity]

theorem beta_fine (hl : 0 < ℓ) (hu : ℓ ≤ 1) (hp : π*ℓ ≤ 1)
    (hs : |ℓ*lg ℓ| ≤ 1) (hv : ℓ*|lg ℓ|^3 ≤ 1) :
    |betaTerm ℓ - (1/ℓ+lg ℓ+ℓ*(lg ℓ)^2/2)| ≤ (3*π^2+1)*ℓ := by
  have hq : 0 < q ℓ := by linarith [(q_bounds hl hu).1]
  have hr := Real.exp_bound hs (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hr
  have he : |exp (ℓ*lg ℓ)-(1+ℓ*lg ℓ+(ℓ*lg ℓ)^2/2)| ≤ ℓ^2 := by
    rw [abs_of_pos hl,mul_pow] at hr
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,
      mul_le_mul_of_nonneg_left hv (sq_nonneg ℓ),sq_nonneg ℓ]
  have hw : |exp (ℓ*lg ℓ)| ≤ 3 := by
    rw [abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (le_abs_self _ |>.trans hs)).trans exp_one_lt_three.le
  have hi := mul_le_mul hw (sine_error hl hp) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hi
  rw [betaTerm,rpow_def_of_pos (by positivity : 0 < ℓ/(2*q ℓ)),
    ← show lg ℓ = log (ℓ/(2*q ℓ)) from rfl,mul_comm (lg ℓ) ℓ]
  have hi' : |(exp (ℓ*lg ℓ)*(π/sin (π*ℓ)-1/ℓ))*ℓ| ≤ 3*(π^2*ℓ)*ℓ := by
    rw [abs_mul,abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right hi hl.le
  rw [abs_le]
  have hid : exp (ℓ*lg ℓ)*(π/sin (π*ℓ)-1/ℓ)*ℓ =
      exp (ℓ*lg ℓ)*(π/sin (π*ℓ))*ℓ-exp (ℓ*lg ℓ) := by field_simp
  rw [hid] at hi'
  constructor <;> apply le_of_mul_le_mul_right _ hl <;>
    linarith only [(abs_le.mp hi').1,(abs_le.mp hi').2,(abs_le.mp he).1,(abs_le.mp he).2,div_mul_cancel₀ (1:ℝ) hl.ne']
end Farhi.Paper.Finer
end

/- BetaShift -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem log_q (hl : 0 < ℓ) (hu : ℓ ≤ 1) :
    |log (2*q ℓ)| ≤ 1 ∧ 0 ≤ log (2*b)-log (2*q ℓ) ∧ log (2*b)-log (2*q ℓ) ≤ ℓ := by
  obtain ⟨h1,h2⟩ := q_bounds hl hu
  have hq : 0 < q ℓ := by linarith
  have hb := b_pos
  have hm : q ℓ ≤ b := by unfold q; nlinarith
  have h3 := log_le_log (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2 ≤ 2*q ℓ)
  rw [one_div,log_inv] at h3
  have h4 := log_le_log (by positivity : 0 < 2*q ℓ) (show 2*q ℓ ≤ 2 by linarith)
  refine ⟨abs_le.mpr ⟨by linarith [log_two_lt_d9],by linarith [log_two_lt_d9]⟩,
    sub_nonneg.mpr (log_le_log (by positivity) (by linarith)),?_⟩
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),q]
  nlinarith [mul_le_mul_of_nonneg_left (show ℓ^2 ≤ ℓ by nlinarith) hb.le]

theorem fine_eventually :
    ∀ᶠ ℓ in 𝓝[>] (0:ℝ),
    |betaTerm ℓ - (1/ℓ+lg ℓ+ℓ*(lg ℓ)^2/2)| ≤ (3*π^2+1)*ℓ := by
  have h := (small_log 3).abs
  have hh := (side.const_mul π)
  have hs := lsmall.abs
  simp only [abs_zero,mul_zero] at h hh hs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),lg_split,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    hh.eventually (gt_mem_nhds zero_lt_one),hs.eventually (gt_mem_nhds zero_lt_one),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with ℓ hl hu he h3 hp hs' hv
  have h0 : 0 < ℓ := hl
  have h1 : ℓ ≤ 1 := (show ℓ < 1 from hu).le
  apply beta_fine h0 h1 (le_of_lt hp) (le_of_lt hs')
  have hg : |lg ℓ| ≤ 2*|log ℓ| := by
    rw [he]
    apply (abs_sub _ _).trans
    linarith [(log_q h0 h1).1,neg_le_abs (log ℓ)]
  have hh' : |ℓ*(log ℓ)^3| < 1/8 := h3
  rw [abs_mul,abs_of_pos h0,abs_pow] at hh'
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg 3) h0.le).trans
  linarith only [hh']

def βC := 40+12*π^2
theorem beta_scale (hl : 0 < ℓ) (hu : ℓ < 1) (hR : 1 ≤ -log ℓ)
    (hs : ℓ*(-log ℓ) ≤ 1) (he : lg ℓ = log ℓ-log (2*q ℓ))
    (hb : |betaTerm ℓ - (1/ℓ+lg ℓ+ℓ*(lg ℓ)^2/2)| ≤ (3*π^2+1)*ℓ) :
    |ℓ*extended betaStar ℓ + 2*b*(-log ℓ)^2| ≤ βC*(-log ℓ) := by
  obtain ⟨hq',hq⟩ := q_bounds hl hu.le
  have hp : 0 ≤ q ℓ := by linarith
  obtain ⟨ha,hc,hd⟩ := log_q hl hu.le
  have hw := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (show q ℓ ≤ b by
    unfold q; nlinarith [b_pos])) (sq_nonneg (log ℓ))
  have h1 : |(lg ℓ)^2-(-log ℓ)^2| ≤ 3*(-log ℓ) := by
    rw [he]
    have hi := (abs_le.mp ha).1
    have hj := (abs_le.mp ha).2
    apply abs_le.mpr
    constructor <;> nlinarith
  have h2 := (mul_le_of_le_one_left (abs_nonneg _) hq).trans hb
  have h3 := (mul_le_of_le_one_left (abs_nonneg _) hq).trans h1
  rw [← abs_of_nonneg hp,← abs_mul] at h2 h3
  have h4 : |log (2*b)| ≤ 1 := by
    have h5 := log_nonneg (show 1 ≤ 2*b by linarith [Binary.b_half])
    rw [abs_of_nonneg h5]; linarith [log_le_sub_one_of_pos (show 0 < 2*b by have := b_pos; positivity),Binary.b_one]
  have hd' := mul_le_mul_of_nonneg_left hd hp
  have hc' := mul_nonneg hp hc
  have hh : 0 ≤ b-q ℓ ∧ b-q ℓ ≤ ℓ/2 := by
    unfold q; constructor <;> nlinarith [b_pos,Binary.b_one]
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp h4).1 hh.1
  have h6 := mul_le_mul_of_nonneg_left (abs_le.mp h4).2 hh.1
  have hi : (b-q ℓ)*(log ℓ)^2 ≤ (-log ℓ)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh.2 (sq_nonneg (log ℓ)),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ -log ℓ by linarith)]
  have hj := abel_coefficient betaStar
  have he' := cancellations betaStar hl
  rw [he] at h2 h3
  have h8 := mul_le_mul_of_nonneg_right hq hl.le
  have h9 := mul_le_mul_of_nonneg_right Binary.b_one (mul_nonneg hl.le (show 0 ≤ -log ℓ by linarith))
  have h10 := mul_nonneg b_pos.le (mul_nonneg hl.le (show 0 ≤ -log ℓ by linarith))
  rw [evaluate betaStar hl hu,abs_le]
  unfold βC
  have ho := mul_le_mul_of_nonneg_left hR (show 0 ≤ (12*π^2+20)*ℓ by positivity)
  constructor <;> apply le_of_mul_le_mul_right _ hl <;>
    linarith only [hj,he',h5,h6,hh.2,mul_le_mul_of_nonneg_left hi hl.le,mul_le_mul_of_nonneg_left hw hl.le,hd',hc',h8,h9,h10,ho,hl,
      (abs_le.mp h2).1,(abs_le.mp h2).2,mul_le_mul_of_nonneg_left (abs_le.mp h3).1 hl.le,
      mul_le_mul_of_nonneg_left (abs_le.mp h3).2 hl.le]
end Farhi.Paper.Finer
end

#print axioms Farhi.Paper.Finer.cK_pos
#print axioms Farhi.Paper.Finer.C₀_pos
#print axioms Farhi.Paper.Finer.C₁_pos
#print axioms Farhi.Paper.Finer.bump_bound
#print axioms Farhi.Paper.Finer.dyad_eq
#print axioms Farhi.Paper.Finer.ratio_estimate
#print axioms Farhi.Paper.Finer.pure_int
#print axioms Farhi.Paper.Finer.pure_eq
#print axioms Farhi.Paper.Finer.add_eq
#print axioms Farhi.Paper.Finer.add_integrable
#print axioms Farhi.Paper.Finer.add_sum
#print axioms Farhi.Paper.Finer.integrable_one
#print axioms Farhi.Paper.Finer.inc_int
#print axioms Farhi.Paper.Finer.diff_sum
#print axioms Farhi.Paper.Finer.start_sum
#print axioms Farhi.Paper.Finer.diff_identity
#print axioms Farhi.Paper.Finer.cost_log
#print axioms Farhi.Paper.Finer.added_point
#print axioms Farhi.Paper.Finer.added
#print axioms Farhi.Paper.Finer.sine_error
#print axioms Farhi.Paper.Finer.beta_fine
#print axioms Farhi.Paper.Finer.log_q
#print axioms Farhi.Paper.Finer.fine_eventually
#print axioms Farhi.Paper.Finer.beta_scale
