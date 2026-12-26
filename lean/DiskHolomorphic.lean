import RealPole
import LayerTransfer
import Mathlib.Analysis.Complex.LocallyUniformLimit

/- CLocal -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def single (z y : ℂ) := z*Complex.log (1-y)-Complex.log (1-z*y)
def atom (p : OddPrime) (t : ℝ) (z : ℂ) := single z (Odd.r p.val t)
def series (z : ℂ) (t : ℝ) := ∑' p, atom p t z

theorem sep (h : ‖w‖ ≤ 2/3) :
    1/3 ≤ ‖1-w‖ ∧ 1-w ∈ Complex.slitPlane ∧ 1-w ≠ 0 := by
  have hl := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at hl
  have hi : 1/3 ≤ ‖1-w‖ := by linarith
  refine ⟨hi,Complex.mem_slitPlane_iff.mpr (Or.inl ?_),norm_pos_iff.mp (by linarith)⟩
  simp only [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm w]

theorem mul_bound (hz : ‖z‖ ≤ 2) (hy : y ∈ Icc (0:ℝ) (1/3)) :
    ‖z*(y:ℂ)‖ ≤ 2/3 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
  nlinarith [hy.1,hy.2]

theorem single_deriv (hz : ‖z‖ ≤ 2) (hy : y ∈ Icc (0:ℝ) (1/3)) :
    HasDerivAt (fun v : ℝ => single z v)
      (z*(z-1)*y/((1-(y:ℂ))*(1-z*y))) y := by
  obtain ⟨_,h1,h1'⟩ := sep (w := (y:ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]; linarith [hy.2])
  obtain ⟨_,h2,h2'⟩ := sep (mul_bound hz hy)
  have h := hasDerivAt_id' (y:ℂ)
  have hg := ((((h.const_sub 1).clog h1).const_mul z).sub
    (((h.const_mul z).const_sub 1).clog h2)).comp_ofReal
  convert hg using 1
  field_simp
  ring

theorem single_lip (hz : ‖z‖ ≤ 2) (ha : 0 ≤ a) (ha' : a ≤ 1/3)
    (hx : x ∈ Icc (0:ℝ) a) (hy : y ∈ Icc (0:ℝ) a) :
    ‖single z y-single z x‖ ≤ 54*a*‖y-x‖ := by
  have hh (v) (hv : v ∈ Icc (0:ℝ) a) : v ∈ Icc (0:ℝ) (1/3) := ⟨hv.1,hv.2.trans ha'⟩
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun v : ℝ => single z v) _
    _ (convex_Icc _ _) hx hy
  · exact fun v hv => (single_deriv hz (hh v hv)).differentiableAt
  · intro v hv
    have hv' := hh v hv
    have h1 := (sep (w := (v:ℂ)) (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]; linarith [hv'.2])).1
    have h2 := (sep (mul_bound hz hv')).1
    have hb : ‖z-1‖ ≤ 3 := by linarith [norm_sub_le z 1,show ‖(1:ℂ)‖ = 1 by simp]
    rw [(single_deriv hz hv').deriv,norm_div,norm_mul,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]
    have hn := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
    have hu := mul_le_mul (mul_le_mul hz hb (norm_nonneg _) (by norm_num)) hv.2 hv.1 (by norm_num)
    exact (div_le_div₀ (by positivity) hu (by norm_num) hn).trans_eq (by ring)
end Farhi.Paper.Disk
end

/- CSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

theorem small (p : OddPrime) (ht : 0 ≤ t) :
    Odd.r p.val t ∈ Icc (0:ℝ) (1/p.val) ∧ 1/(p.val:ℝ) ≤ 1/3 := by
  obtain ⟨hr,hu,_⟩ := RegularEuler.size_r (p3 p) ht
  have hp : (0:ℝ) < p.val := by linarith [p3 p]
  exact ⟨⟨hr.le,(le_div_iff₀ hp).mpr (by linarith)⟩,
    one_div_le_one_div_of_le (by norm_num) (p3 p)⟩

theorem atom_bound (p : OddPrime) (ht : 0 ≤ t) (hz : ‖z‖ ≤ 2) :
    ‖atom p t z‖ ≤ 54*square p ∧ ‖atom p t z-atom p 0 z‖ ≤ 54*t*square p := by
  obtain ⟨hr,hu⟩ := small p ht
  have hp : (0:ℝ) < p.val := by linarith [p3 p]
  have hl := lp (p3 p)
  have he : Odd.r p.val 0 = 1/(p.val:ℝ) := by simp [Odd.r,exp_neg,exp_log hp]
  have hh : 1/(p.val:ℝ)-Odd.r p.val t ≤ t*log p.val/p.val := by
    rw [div_sub' hp.ne',div_le_div_iff_of_pos_right hp]
    linarith [(RegularEuler.size_r (p3 p) ht).2.2]
  have h0 : 0 ≤ 1/(p.val:ℝ) := by positivity
  have h1 := single_lip hz h0 hu (left_mem_Icc.mpr h0) hr
  have h2 := single_lip hz h0 hu (right_mem_Icc.mpr h0) hr
  rw [Complex.ofReal_zero,show single z 0 = 0 by simp [single],sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hr.1] at h1
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub] at h2
  unfold atom square
  rw [he]
  constructor
  · apply h1.trans
    apply (mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 54*(1/(p.val:ℝ)))).trans
    field_simp
    nlinarith
  · apply h2.trans
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 54*(1/(p.val:ℝ)))).trans
    field_simp
    nlinarith

theorem atom_diff (p : OddPrime) (ht : 0 ≤ t) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ (atom p t) z := by
  have h := small p ht
  have hs := (sep (mul_bound hz ⟨h.1.1,h.1.2.trans h.2⟩)).2.1
  unfold atom single
  fun_prop (disch := exact hs)

theorem series_sum (ht : 0 ≤ t) (hz : ‖z‖ ≤ 2) : Summable (fun p => atom p t z) :=
  (square_sum.mul_left 54).of_norm_bounded (fun p => (atom_bound p ht hz).1)

theorem series_diff (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => series z t) (ball (0:ℂ) 2) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun p => atom p t) (square_sum.mul_left 54)
  · intro p z hz
    exact (atom_diff p ht (by simpa [mem_ball] using (le_of_lt (show dist z 0 < 2 from hz)))).differentiableWithinAt
  · exact isOpen_ball
  · intro p z hz
    exact (atom_bound p ht (by simpa using (le_of_lt (show dist z 0 < 2 from hz)))).1

def totalC := 54 * ∑' p, square p
theorem total_nn : 0 ≤ totalC := mul_nonneg (by norm_num) (tsum_nonneg fun p => by unfold square; positivity)

theorem series_bounds (ht : 0 ≤ t) (hz : ‖z‖ ≤ 2) :
    ‖series z t‖ ≤ totalC ∧ ‖series z t-series z 0‖ ≤ totalC*t := by
  have h1 := series_sum ht hz
  have h2 := series_sum le_rfl hz
  have h3 := (square_sum.mul_left (54:ℝ)).of_nonneg_of_le (fun p => norm_nonneg (atom p t z)) (fun p => (atom_bound p ht hz).1)
  have h4 := (square_sum.mul_left (54*t)).of_nonneg_of_le (fun p => norm_nonneg (atom p t z-atom p 0 z)) (fun p => (atom_bound p ht hz).2)
  unfold series totalC
  rw [← h1.tsum_sub h2]
  constructor
  · apply (norm_tsum_le_tsum_norm h3).trans
    rw [← tsum_mul_left]
    exact h3.tsum_le_tsum (fun p => (atom_bound p ht hz).1) (square_sum.mul_left _)
  · apply (norm_tsum_le_tsum_norm h4).trans
    rw [mul_right_comm,← tsum_mul_left]
    exact h4.tsum_le_tsum (fun p => (atom_bound p ht hz).2) (square_sum.mul_left _)
end Farhi.Paper.Disk
end

/- CRegular -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def g (z : ℂ) (t : ℝ) := z*((log (Normalizer.denom t)-b:ℝ):ℂ)+series z t
def e (z : ℂ) (t : ℝ) := Complex.exp (g z t)
def dyad (t : ℝ) := exp (-(b*t))/2
def divi (z : ℂ) (t : ℝ) := 1-z*dyad t
def F (z : ℂ) (t : ℝ) := e z t / divi z t
def L := 2*(κ+Normalizer.errorC)+totalC
def bound := exp (2+totalC)
theorem L_pos : 0 < L := by
  have := Normalizer.error_pos
  have := Normalizer.kappa_pos
  have := total_nn
  unfold L; positivity
theorem bound_pos : 0 < bound := exp_pos _

theorem shift (hz : ‖z‖ ≤ 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖e z 0‖ ≤ bound ∧ ‖g z t - g z 0‖ ≤ L*t := by
  have he : Normalizer.denom 0 = 1 := by norm_num [Normalizer.denom]
  have hg : g z 0 = z*(-(b:ℂ))+series z 0 := by simp [g,he]
  have hp := ht.1
  constructor
  · rw [e,Complex.norm_exp,bound]
    apply exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [hg]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b_pos]
    exact add_le_add (by nlinarith [Binary.b_one,b_pos]) (series_bounds le_rfl hz).1
  have hd : |log (Normalizer.denom t)| ≤ (κ+Normalizer.errorC)*t := by
    obtain ⟨h1,h2⟩ := Normalizer.denom_bounds ht
    rw [abs_of_nonneg (log_nonneg h1)]
    have hu := log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
    linarith [mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith [ht.2]) Normalizer.error_pos.le]
  rw [hg,g,add_sub_add_comm,← mul_sub,Complex.ofReal_sub,sub_neg_eq_add,sub_add_cancel]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul hz hd (abs_nonneg _) (by norm_num)) (series_bounds hp.le hz).2).trans
  unfold L; exact le_of_eq (by ring)

theorem exp_bounds (hz : ‖z‖ ≤ 2) (ht : t ∈ Ioc (0:ℝ) 1) (hs : L*t ≤ 1) :
    ‖e z 0‖ ≤ bound ∧ ‖e z t‖ ≤ 3*bound ∧ ‖e z t-e z 0‖ ≤ (2*L*bound)*t := by
  obtain ⟨h0,h1⟩ := shift hz ht
  have he : e z t - e z 0 = (Complex.exp (g z t-g z 0)-1)*e z 0 := by
    rw [sub_mul,one_mul,e,e,← Complex.exp_add,sub_add_cancel]
  have ht' := ht.1
  have := L_pos
  have hi : ‖e z t-e z 0‖ ≤ (2*L*bound)*t := by
    rw [he,norm_mul]
    apply (mul_le_mul ((Complex.norm_exp_sub_one_le (h1.trans hs)).trans
      (mul_le_mul_of_nonneg_left h1 (by norm_num))) h0 (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  exact ⟨h0,by linarith [norm_sub_norm_le (e z t) (e z 0),
    mul_le_mul_of_nonneg_right hs bound_pos.le],hi⟩

theorem divi_bound (hz : ‖z‖ ≤ a) (ht : 0 ≤ t) : 1-a/2 ≤ ‖divi z t‖ := by
  have h : dyad t ≤ 1/2 := div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b_pos.le ht))) (by norm_num)
  have h0 : 0 ≤ dyad t := by unfold dyad; positivity
  have hi := norm_sub_norm_le (1:ℂ) (z*dyad t)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0] at hi
  unfold divi
  linarith only [hi,mul_le_mul hz h h0 ((norm_nonneg _).trans hz)]

theorem diff_F (ht : 0 ≤ t) : DifferentiableOn ℂ (fun z => F z t) (ball (0:ℂ) 2) := by
  intro z hz
  have h : ‖z‖ < 2 := by simpa [mem_ball] using hz
  have hi := (series_diff ht) z hz
  have hd : divi z t ≠ 0 := norm_pos_iff.mp (by linarith [divi_bound (le_refl ‖z‖) ht])
  unfold F e g
  exact (((differentiableWithinAt_id.mul_const _).add hi).cexp).div
    (by unfold divi; fun_prop) hd
end Farhi.Paper.Disk
end

/- CDifference -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def lo (a : ℝ) := 1-a/2
def constF (a : ℝ) := 2*L*bound/lo a+bound/(lo a)^2
def constG (β a : ℝ) := constF a+3*bound/lo a*(2+|β|)
def leading (z : ℂ) (t : ℝ) := Complex.exp (z*(Odd.H t:ℂ))
def full (β : ℝ) (z : ℂ) (t : ℝ) :=
  leading z t * (F z t*((1+t*Continued.T β t:ℝ):ℂ))
def kernel (β : ℝ) (z : ℂ) (t : ℝ) :=
  leading z t * (F z t*((1+t*Continued.T β t:ℝ):ℂ)-F z 0)

theorem lo_pos (ha : a < 2) : 0 < lo a := by unfold lo; linarith

theorem const_pos (β : ℝ) (ha : a < 2) : 0 < constF a ∧ 0 < constG β a := by
  have := lo_pos ha
  have := bound_pos
  have := L_pos
  unfold constG constF; exact ⟨by positivity,by positivity⟩

theorem den_diff (hz : ‖z‖ ≤ 2) (ht : 0 ≤ t) : ‖divi z 0 - divi z t‖ ≤ t := by
  have hd : |dyad t-dyad 0| ≤ t/2 := by
    unfold dyad
    rw [mul_zero,neg_zero,exp_zero,abs_of_nonpos (by
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b_pos.le ht))])]
    linarith [add_one_le_exp (-(b*t)),mul_le_of_le_one_left ht Binary.b_one]
  rw [divi,divi,sub_sub_sub_cancel_left,← mul_sub,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hz hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem F_bounds (hz : ‖z‖ ≤ a) (ha : a < 2) (ht : t ∈ Ioc (0:ℝ) 1) (hs : L*t ≤ 1) :
    ‖F z t‖ ≤ 3*bound/lo a ∧ ‖F z t-F z 0‖ ≤ constF a*t := by
  have hp := ht.1
  have hl := lo_pos ha
  have hh := bound_pos
  have hL := L_pos
  obtain ⟨h0,h1,h2⟩ := exp_bounds (hz.trans ha.le) ht hs
  have hd : lo a ≤ ‖divi z t‖ := divi_bound hz hp.le
  have hd' : lo a ≤ ‖divi z 0‖ := divi_bound hz le_rfl
  have hv := norm_pos_iff.mp (hl.trans_le hd)
  have hv' := norm_pos_iff.mp (hl.trans_le hd')
  have he : F z t-F z 0 = (e z t-e z 0)/divi z t +
      e z 0*(divi z 0-divi z t)/(divi z t*divi z 0) := by
    unfold F; field_simp; ring
  rw [he,F,norm_div]
  refine ⟨div_le_div₀ (by positivity) h1 hl hd,?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_mul,norm_mul]
  have hu := mul_le_mul h0 (den_diff (hz.trans ha.le) hp.le) (norm_nonneg _) hh.le
  apply (add_le_add (div_le_div₀ (by positivity) h2 hl hd)
    (div_le_div₀ (by positivity) hu (mul_pos hl hl) (mul_le_mul hd hd' hl.le (norm_nonneg _)))).trans
  unfold constF
  rw [← sq]
  exact le_of_eq (by ring)

theorem kernel_bound (β : ℝ) (hz : ‖z‖ ≤ a) (ha : a < 2) (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : L*t ≤ 1) (hr : log t ≤ -1) :
    ‖kernel β z t‖ ≤ constG β a * (t^(1-a)*(1-log t)) := by
  have hp := ht.1
  have hL : 0 ≤ Odd.H t := by unfold Odd.H; linarith
  have he : ‖leading z t‖ ≤ t^(-a) := by
    rw [leading,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,rpow_def_of_pos hp,exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans hz) hL
    unfold Odd.H at hh ⊢
    linarith
  have heq : F z t*((1+t*Continued.T β t:ℝ):ℂ)-F z 0 =
      F z t-F z 0+F z t*((t*Continued.T β t:ℝ):ℂ) := by push_cast; ring
  obtain ⟨h1,h2⟩ := F_bounds hz ha ht hs
  rw [kernel,norm_mul,heq]
  apply (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  have h3 := mul_le_mul h1 (mul_le_mul_of_nonneg_left (Continued.T_bound β hp hr) hp.le)
    (by positivity) ((norm_nonneg _).trans h1)
  apply (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : 0 ≤ t^(-a))).trans
  rw [show t^(1-a) = t^(-a)*t by rw [← rpow_add_one hp.ne',show -a+1=1-a by ring]]
  unfold constG
  have h4 := (const_pos β ha).1
  linarith only [mul_nonpos_of_nonpos_of_nonneg (by linarith : log t ≤ 0)
    (show 0 ≤ t^(-a)*constF a*t by positivity)]
end Farhi.Paper.Disk
end

/- CMeas -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def admissible (r : ℝ) := 0 < r ∧ log r ≤ -1 ∧ L*r ≤ 1

theorem conditions (hr : admissible r) (ht : t ∈ Ioc (0:ℝ) r) :
    t ∈ Ioo (0:ℝ) 1 ∧ log t ≤ -1 ∧ L*t ≤ 1 := by
  have hh := (log_le_log ht.1 ht.2).trans hr.2.1
  exact ⟨⟨ht.1,(log_neg_iff ht.1).mp (by linarith)⟩,hh,
    (mul_le_mul_of_nonneg_left ht.2 L_pos.le).trans hr.2.2⟩

theorem eventually_admissible : ∀ᶠ r in 𝓝[>] (0:ℝ), admissible r := by
  have := L_pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-1))),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < 1/L))] with r hr h1 h2
  have hp : 0 < r := hr
  exact ⟨hp,(log_le_iff_le_exp hp).mpr (show r < exp (-1) from h1).le,
    by linarith [(le_div_iff₀ L_pos).mp (show r < 1/L from h2).le]⟩

theorem series_cont (hz : ‖z‖ ≤ 2) : ContinuousOn (series z) (Ioi (0:ℝ)) := by
  apply continuousOn_tsum (f := fun p t => atom p t z) _ (square_sum.mul_left 54)
  · exact fun p t ht => (atom_bound p (le_of_lt ht) hz).1
  · intro p t ht
    obtain ⟨h1,h2⟩ := small p (show 0 ≤ t from le_of_lt ht)
    have hd := (single_deriv hz (show Odd.r p.val t ∈ Icc (0:ℝ) (1/3)
      from ⟨h1.1,h1.2.trans h2⟩)).continuousAt
    exact (hd.comp (f := Odd.r p.val) (by unfold Odd.r; fun_prop)).continuousWithinAt

theorem F_cont (hz : ‖z‖ < 2) (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (F z) t := by
  have hd : 0 < Normalizer.denom t :=
    zero_lt_one.trans_le (Normalizer.denom_bounds (Ioo_subset_Ioc_self ht)).1
  have hg := (Normalizer.ddenom ht).continuousAt.log hd.ne'
  have hi := (series_cont hz.le).continuousAt (lt_mem_nhds ht.1)
  have he : divi z t ≠ 0 := norm_pos_iff.mp (by linarith [divi_bound (le_refl ‖z‖) ht.1.le])
  have hu : ContinuousAt (g z) t :=
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hg.sub continuousAt_const))).add hi
  exact hu.cexp.div (by unfold divi dyad; fun_prop) he

theorem kernel_cont (β : ℝ) (hr : admissible r) (hz : ‖z‖ < 2) :
    ContinuousOn (kernel β z) (Ioc (0:ℝ) r) := by
  intro t ht
  obtain ⟨hs,hh,_⟩ := conditions hr ht
  have hH : 0 < Odd.H t := by unfold Odd.H; linarith
  have hp := ht.1
  have hc : ContinuousAt Odd.H t := by unfold Odd.H; fun_prop (disch := positivity)
  have hd : ContinuousAt (Continued.T β) t :=
    (continuousAt_const.mul (hc.sub (hc.log hH.ne'))).add continuousAt_const
  have hf := F_cont hz hs
  apply ContinuousAt.continuousWithinAt
  unfold kernel leading
  fun_prop

theorem kernel_diff (β : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => kernel β z t) (ball (0:ℂ) 2) := by
  have hi := diff_F ht
  have hh := diff_F le_rfl
  exact (by unfold leading; fun_prop : DifferentiableOn ℂ (fun z => leading z t)
    (ball (0:ℂ) 2)).mul ((hi.mul_const _).sub hh)
end Farhi.Paper.Disk
end

/- CMajor -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def majorant (β a t : ℝ) := constG β a*(t^(1-a)*(1-log t))

theorem major_int (β : ℝ) (ha : a < 2) (hr : admissible r) :
    IntegrableOn (majorant β a) (Ioc 0 r) := by
  let s := (2-a)/2
  have hs : 0 < s := by unfold s; linarith
  have hi : IntervalIntegrable (fun t : ℝ => t^(1-a-s)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by unfold s; linarith)
  have hg := hi.1.mul_const (1+1/s)
  unfold majorant
  apply Integrable.const_mul
  apply hg.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp := ht.1
  have hv := (conditions hr ht).1.2
  have he := log_le_rpow_div (inv_nonneg.mpr hp.le) hs
  rw [log_inv,Real.inv_rpow hp.le,← Real.rpow_neg hp.le] at he
  have hn := one_le_rpow_of_pos_of_le_one_of_nonpos hp hv.le (neg_nonpos.mpr hs.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hp.le _) (by linarith [(conditions hr ht).2.1])),
    sub_eq_add_neg (1-a) s,rpow_add hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_one,mul_one_div]
  linarith

theorem bound_on (hr : admissible r) (hz : ‖z‖ ≤ a) (ha : a < 2) (ht : t ∈ Ioc (0:ℝ) r) :
    ‖kernel β z t‖ ≤ majorant β a t := by
  obtain ⟨h1,h2,h3⟩ := conditions hr ht
  exact kernel_bound β hz ha (Ioo_subset_Ioc_self h1) h3 h2

theorem kernel_int (β : ℝ) (hr : admissible r) (hz : ‖z‖ < 2) :
    IntegrableOn (kernel β z) (Ioc 0 r) := by
  refine (major_int β hz hr).mono' ((kernel_cont β hr hz).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact bound_on hr le_rfl hz ht

def dk (β : ℝ) (z : ℂ) (t : ℝ) := deriv (fun w => kernel β w t) z
theorem has_deriv (β : ℝ) (hz : ‖z‖ < 2) (ht : 0 < t) :
    HasDerivAt (fun w => kernel β w t) (dk β z t) z :=
  ((kernel_diff β ht.le).differentiableAt
    (isOpen_ball.mem_nhds (by simpa [mem_ball] using hz))).hasDerivAt

theorem dk_meas (β : ℝ) (hr : admissible r) (hz : ‖z‖ < 2) :
    AEStronglyMeasurable (dk β z) (volume.restrict (Ioc (0:ℝ) r)) := by
  let f := fun (w : ℂ) (t : ℝ) => if ‖w‖ < 2 then slope (fun v => kernel β v t) z w else 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := f)
  · intro w
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    unfold f
    by_cases hw : ‖w‖ < 2
    · simp only [if_pos hw,slope_def_field]
      exact ((kernel_cont β hr hw).sub (kernel_cont β hr hz)).div_const _
    · simp only [if_neg hw]; exact continuousOn_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply (hasDerivAt_iff_tendsto_slope.mp (has_deriv β hz ht.1)).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt
      (gt_mem_nhds hz))] with w hw
    exact (if_pos (show ‖w‖ < 2 from hw)).symm
end Farhi.Paper.Disk
end

/- CHolo -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def integral (r β : ℝ) (z : ℂ) := ∫ t in Ioc (0:ℝ) r, kernel β z t

theorem holomorphic (β : ℝ) (hr : admissible r) :
    DifferentiableOn ℂ (integral r β) (ball (0:ℂ) 2) := by
  intro z hz
  have hz' : ‖z‖ < 2 := by simpa [mem_ball] using hz
  let h := (2-‖z‖)/3
  let a := ‖z‖+2*h
  have hp : 0 < h := by unfold h; linarith
  have ha : a < 2 := by unfold a h; linarith
  have hw (w : ℂ) (hw : w ∈ ball z h) : ‖w‖ < ‖z‖+h := by
    rw [mem_ball,dist_eq_norm] at hw
    linarith [norm_sub_norm_le w z]
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (kernel β w) (volume.restrict (Ioc (0:ℝ) r)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w he
    exact (kernel_int β hr (by simpa [mem_ball] using he)).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) r), ∀ w ∈ ball z h,
      ‖dk β w t‖ ≤ majorant β a t/h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw'
    have hv (v : ℂ) (he : dist v w ≤ h) : ‖v‖ ≤ a := by
      rw [dist_eq_norm] at he
      unfold a
      linarith [norm_sub_norm_le v w,hw w hw']
    have hu : closedBall w h ⊆ ball (0:ℂ) 2 := by
      intro v he
      simpa [mem_ball] using (hv v he).trans_lt ha
    rw [dk,← Complex.cderiv_eq_deriv isOpen_ball (kernel_diff β ht.1.le) hp hu]
    apply Complex.norm_cderiv_le hp
    exact fun v he => bound_on hr (hv v (le_of_eq he)) ha ht
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) r), ∀ w ∈ ball z h,
      HasDerivAt (fun w => kernel β w t) (dk β w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw'
    exact has_deriv β (by unfold a at ha; linarith [hw w hw']) ht.1
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hp) hm
    (kernel_int β hr hz') (dk_meas β hr hz') hbound ((major_int β ha hr).div_const h) hdiff
  exact hi.2.differentiableAt.differentiableWithinAt
end Farhi.Paper.Disk
end

#print axioms Farhi.Paper.Disk.sep
#print axioms Farhi.Paper.Disk.mul_bound
#print axioms Farhi.Paper.Disk.single_deriv
#print axioms Farhi.Paper.Disk.single_lip
#print axioms Farhi.Paper.Disk.small
#print axioms Farhi.Paper.Disk.atom_bound
#print axioms Farhi.Paper.Disk.atom_diff
#print axioms Farhi.Paper.Disk.series_sum
#print axioms Farhi.Paper.Disk.series_diff
#print axioms Farhi.Paper.Disk.total_nn
#print axioms Farhi.Paper.Disk.series_bounds
#print axioms Farhi.Paper.Disk.L_pos
#print axioms Farhi.Paper.Disk.bound_pos
#print axioms Farhi.Paper.Disk.shift
#print axioms Farhi.Paper.Disk.exp_bounds
#print axioms Farhi.Paper.Disk.divi_bound
#print axioms Farhi.Paper.Disk.diff_F
#print axioms Farhi.Paper.Disk.lo_pos
#print axioms Farhi.Paper.Disk.const_pos
#print axioms Farhi.Paper.Disk.den_diff
#print axioms Farhi.Paper.Disk.F_bounds
#print axioms Farhi.Paper.Disk.kernel_bound
#print axioms Farhi.Paper.Disk.conditions
#print axioms Farhi.Paper.Disk.eventually_admissible
#print axioms Farhi.Paper.Disk.series_cont
#print axioms Farhi.Paper.Disk.F_cont
#print axioms Farhi.Paper.Disk.kernel_cont
#print axioms Farhi.Paper.Disk.kernel_diff
#print axioms Farhi.Paper.Disk.major_int
#print axioms Farhi.Paper.Disk.bound_on
#print axioms Farhi.Paper.Disk.kernel_int
#print axioms Farhi.Paper.Disk.has_deriv
#print axioms Farhi.Paper.Disk.dk_meas
#print axioms Farhi.Paper.Disk.holomorphic
