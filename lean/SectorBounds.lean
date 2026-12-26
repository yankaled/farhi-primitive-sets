import PrincipalParts

/- WideLocal -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

theorem sep (h : ‖w‖ ≤ 5/6) :
    1/6 ≤ ‖1-w‖ ∧ 1-w ∈ Complex.slitPlane ∧ 1-w ≠ 0 := by
  have hl := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at hl
  have hi : 1/6 ≤ ‖1-w‖ := by linarith
  refine ⟨hi,Complex.mem_slitPlane_iff.mpr (Or.inl ?_),norm_pos_iff.mp (by linarith)⟩
  simp only [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm w]

theorem mul_bound (hz : ‖z‖ ≤ 5/2) (hy : y ∈ Icc (0:ℝ) (1/3)) :
    ‖z*(y:ℂ)‖ ≤ 5/6 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
  nlinarith [hy.1,hy.2]

theorem single_deriv (hz : ‖z‖ ≤ 5/2) (hy : y ∈ Icc (0:ℝ) (1/3)) :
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

theorem single_lip (hz : ‖z‖ ≤ 5/2) (ha : 0 ≤ a) (ha' : a ≤ 1/3)
    (hx : x ∈ Icc (0:ℝ) a) (hy : y ∈ Icc (0:ℝ) a) :
    ‖single z y-single z x‖ ≤ 315*a*‖y-x‖ := by
  have hh (v) (hv : v ∈ Icc (0:ℝ) a) : v ∈ Icc (0:ℝ) (1/3) := ⟨hv.1,hv.2.trans ha'⟩
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun v : ℝ => single z v) _
    _ (convex_Icc _ _) hx hy
  · exact fun v hv => (single_deriv hz (hh v hv)).differentiableAt
  · intro v hv
    have hv' := hh v hv
    have h1 := (sep (w := (v:ℂ)) (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]; linarith [hv'.2])).1
    have h2 := (sep (mul_bound hz hv')).1
    have hb : ‖z-1‖ ≤ 7/2 := by linarith [norm_sub_le z 1,show ‖(1:ℂ)‖ = 1 by simp]
    rw [(single_deriv hz hv').deriv,norm_div,norm_mul,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]
    have hn := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
    have hu := mul_le_mul (mul_le_mul hz hb (norm_nonneg _) (by norm_num)) hv.2 hv.1 (by norm_num)
    exact (div_le_div₀ (by positivity) hu (by norm_num) hn).trans_eq (by ring)

end Farhi.Paper.Wide
end

/- WideSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

theorem atom_bound (p : OddPrime) (ht : 0 ≤ t) (hz : ‖z‖ ≤ 5/2) :
    ‖atom p t z‖ ≤ 315*square p ∧ ‖atom p t z-atom p 0 z‖ ≤ 315*t*square p := by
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
    apply (mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 315*(1/(p.val:ℝ)))).trans
    field_simp
    nlinarith
  · apply h2.trans
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 315*(1/(p.val:ℝ)))).trans
    field_simp
    nlinarith

theorem atom_diff (p : OddPrime) (ht : 0 ≤ t) (hz : ‖z‖ ≤ 5/2) :
    DifferentiableAt ℂ (atom p t) z := by
  have h := small p ht
  have hs := (sep (mul_bound hz ⟨h.1.1,h.1.2.trans h.2⟩)).2.1
  unfold atom single
  fun_prop (disch := exact hs)

theorem series_sum (ht : 0 ≤ t) (hz : ‖z‖ ≤ 5/2) : Summable (fun p => atom p t z) :=
  (square_sum.mul_left 315).of_norm_bounded (fun p => (atom_bound p ht hz).1)

theorem series_diff (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => series z t) (ball (0:ℂ) (5/2)) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun p => atom p t) (square_sum.mul_left 315)
  · intro p z hz
    exact (atom_diff p ht (by simpa [mem_ball] using (le_of_lt (show dist z 0 < 5/2 from hz)))).differentiableWithinAt
  · exact isOpen_ball
  · intro p z hz
    exact (atom_bound p ht (by simpa using (le_of_lt (show dist z 0 < 5/2 from hz)))).1

def totalC := 315 * ∑' p, square p
theorem total_nn : 0 ≤ totalC := mul_nonneg (by norm_num) (tsum_nonneg fun p => by unfold square; positivity)

theorem series_bounds (ht : 0 ≤ t) (hz : ‖z‖ ≤ 5/2) :
    ‖series z t‖ ≤ totalC ∧ ‖series z t-series z 0‖ ≤ totalC*t := by
  have h1 := series_sum ht hz
  have h2 := series_sum le_rfl hz
  have h3 := (square_sum.mul_left (315:ℝ)).of_nonneg_of_le (fun p => norm_nonneg (atom p t z)) (fun p => (atom_bound p ht hz).1)
  have h4 := (square_sum.mul_left (315*t)).of_nonneg_of_le (fun p => norm_nonneg (atom p t z-atom p 0 z)) (fun p => (atom_bound p ht hz).2)
  unfold series totalC
  rw [← h1.tsum_sub h2]
  constructor
  · apply (norm_tsum_le_tsum_norm h3).trans
    rw [← tsum_mul_left]
    exact h3.tsum_le_tsum (fun p => (atom_bound p ht hz).1) (square_sum.mul_left _)
  · apply (norm_tsum_le_tsum_norm h4).trans
    rw [mul_right_comm,← tsum_mul_left]
    exact h4.tsum_le_tsum (fun p => (atom_bound p ht hz).2) (square_sum.mul_left _)

end Farhi.Paper.Wide
end

/- WideBound -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

def L := 5/2*(κ+Normalizer.errorC)+totalC
def bound := exp (5/2+totalC)
theorem L_pos : 0 < L := by
  have := Normalizer.error_pos
  have := Normalizer.kappa_pos
  have := total_nn
  unfold L; positivity
theorem bound_pos : 0 < bound := exp_pos _

theorem shift (hz : ‖z‖ ≤ 5/2) (ht : t ∈ Ioc (0:ℝ) 1) :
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

theorem exp_bounds (hz : ‖z‖ ≤ 5/2) (ht : t ∈ Ioc (0:ℝ) 1) (hs : L*t ≤ 1) :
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

theorem series_cont (hz : ‖z‖ ≤ 5/2) : ContinuousOn (series z) (Ioi (0:ℝ)) := by
  apply continuousOn_tsum (f := fun p t => atom p t z) _ (square_sum.mul_left 315)
  · exact fun p t ht => (atom_bound p (le_of_lt ht) hz).1
  · intro p t ht
    obtain ⟨h1,h2⟩ := small p (show 0 ≤ t from le_of_lt ht)
    have hd := (single_deriv hz (show Odd.r p.val t ∈ Icc (0:ℝ) (1/3)
      from ⟨h1.1,h1.2.trans h2⟩)).continuousAt
    exact (hd.comp (f := Odd.r p.val) (by unfold Odd.r; fun_prop)).continuousWithinAt


end Farhi.Paper.Wide
end

/- WideRatio -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

def region := slit (5/2)
def cutoff (r : ℝ) := Disk.admissible r ∧ L*r ≤ 1

theorem small_cut : ∀ᶠ r in 𝓝[>] (0:ℝ), cutoff r := by
  have hl := L_pos
  filter_upwards [eventually_admissible,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < 1/L))] with r hr hh
  exact ⟨hr,by linarith [(le_div_iff₀ hl).mp (show r < 1/L from hh).le]⟩

theorem no_zero (hz : z ∈ region) (ht : 0 ≤ t) : divi z t ≠ 0 := by
  have hn : 0 < dyad t := by unfold dyad; positivity
  have hb : dyad t ≤ 1/2 := div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b_pos.le ht))) (by norm_num)
  intro he
  have hi := (sub_eq_zero.mp he).symm
  have hu := congrArg Complex.im hi
  have hv := congrArg Complex.re hi
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.one_im,
    Complex.one_re,mul_zero,zero_add,sub_zero] at hu hv
  rcases (slit_iff.mp hz).2 with h|h
  · nlinarith
  · exact mul_ne_zero h hn.ne' hu

theorem analytic_F (ht : 0 ≤ t) : DifferentiableOn ℂ (fun z => Disk.F z t) region := by
  have hi : DifferentiableOn ℂ (fun z => series z t) region :=
    (series_diff ht).mono fun _ hz => by simpa [mem_ball] using hz.1
  exact (((differentiableOn_id.mul_const ((log (Normalizer.denom t)-b:ℝ):ℂ)).add hi).cexp).div
    (by unfold divi; fun_prop : DifferentiableOn ℂ (fun z => divi z t) region) (fun _ hz => no_zero hz ht)

theorem cont_F (hz : z ∈ region) (ht : t ∈ Ioo (0:ℝ) 1) : ContinuousAt (Disk.F z) t := by
  have hd : 0 < Normalizer.denom t :=
    zero_lt_one.trans_le (Normalizer.denom_bounds (Ioo_subset_Ioc_self ht)).1
  have hg := (Normalizer.ddenom ht).continuousAt.log hd.ne'
  have hi := (series_cont hz.1.le).continuousAt (lt_mem_nhds ht.1)
  have hu : ContinuousAt (g z) t :=
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hg.sub continuousAt_const))).add hi
  exact hu.cexp.div (by unfold divi dyad; fun_prop) (no_zero hz ht.1.le)
end Farhi.Paper.Wide
end

/- LocalEstimate -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

def D₀ := 2*L*bound
theorem D₀_pos : 0 < D₀ := by have := L_pos; have := bound_pos; unfold D₀; positivity

theorem divi_diff (hz : z ∈ region) (ht : 0 ≤ t) :
    ‖divi z t-divi z 0‖ ≤ 2*t := by
  have he : 0 ≤ 1-exp (-(b*t)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b_pos.le ht)))
  have hh : 1-exp (-(b*t)) ≤ t := by nlinarith [add_one_le_exp (-(b*t)),Binary.b_one]
  rw [show divi z t-divi z 0 = z*((1-exp (-(b*t)):ℝ):ℂ)/2 by
    simp [divi,dyad]; ring,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg he]
  nlinarith [hz.1]

theorem ratio (hz : z ∈ region) (ht : t ∈ Ioc (0:ℝ) 1) (hs : L*t ≤ 1) :
    ‖Disk.F z t-Disk.F z 0‖*‖divi z t‖ ≤ (D₀+2*‖Disk.F z 0‖)*t := by
  have he : (Disk.F z t-Disk.F z 0)*divi z t =
      (e z t-e z 0)-Disk.F z 0*(divi z t-divi z 0) := by
    rw [Disk.F,Disk.F,sub_mul,div_mul_cancel₀ _ (no_zero hz ht.1.le),
      mul_sub,div_mul_cancel₀ _ (no_zero hz le_rfl)]
    ring
  rw [← norm_mul,he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,add_mul]
  apply add_le_add (exp_bounds hz.1.le ht hs).2.2
  apply (mul_le_mul_of_nonneg_left (divi_diff hz ht.1.le) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

theorem local_ratio (hz : z ∈ region) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ closedBall z ε ⊆ region ∧
    ∀ w ∈ closedBall z ε, ∀ t ∈ Ioc (0:ℝ) 1, L*t ≤ 1 →
      ‖Disk.F w t-Disk.F w 0‖ ≤ M*t := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (slit_open.mem_nhds hz)
  have hm : ContinuousOn (fun p : ℂ × ℝ => (divi p.1 p.2)⁻¹) (closedBall z ε ×ˢ Icc (0:ℝ) 1) :=
    (show ContinuousOn (fun p : ℂ × ℝ => divi p.1 p.2) _ by unfold divi dyad; fun_prop).inv₀
      fun _ h => no_zero (hsub h.1) h.2.1
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z ε).prod isCompact_Icc).exists_bound_of_continuousOn hm
  obtain ⟨A,hA⟩ := (isCompact_closedBall z ε).exists_bound_of_continuousOn
    ((analytic_F le_rfl).continuousOn.mono hsub)
  have hp := D₀_pos
  refine ⟨ε,(D₀+2*|A|)*(|B|+1),hε,by positivity,hsub,?_⟩
  intro w hw t ht hs
  have h₀ := ht.1
  have h₁ := (ratio (hsub hw) ht hs).trans (mul_le_mul_of_nonneg_right
    (by linarith [hA w hw,le_abs_self A] : D₀+2*‖Disk.F w 0‖ ≤ D₀+2*|A|) ht.1.le)
  have h₂ : ‖divi w t‖⁻¹ ≤ |B|+1 := by
    rw [← norm_inv]
    exact (hB (w,t) ⟨hw,ht.1.le,ht.2⟩).trans (by linarith [le_abs_self B])
  have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr (no_zero (hsub hw) ht.1.le)),
    mul_right_comm (D₀+2*|A|)] at hh
  exact hh
end Farhi.Paper.Wide
end

/- SectorDen -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

theorem cos_bound (ht : θ ∈ Icc (-angle) angle) : -(3/4:ℝ) ≤ cos θ := by
  have hh : |θ| ≤ angle := abs_le.mpr ht
  have hg := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by unfold angle; linarith [pi_pos] :
    angle ≤ π) hh
  rw [cos_abs,show angle = π-π/4 by unfold angle; ring,cos_pi_sub,cos_pi_div_four] at hg
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem cone_sum (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : θ ∈ Icc (-angle) angle) :
    (a+r)/16 ≤ ‖(a:ℂ)+polar r θ‖ := by
  have h1 := Complex.re_le_norm ((a:ℂ)+polar r θ)
  simp only [polar,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re] at h1
  have h2 := norm_sub_norm_le (polar r θ) (-(a:ℂ))
  rw [sub_neg_eq_add,norm_neg,Complex.norm_of_nonneg ha,polar_norm hr,add_comm (polar r θ)] at h2
  unfold polar at *
  nlinarith [mul_le_mul_of_nonneg_left (cos_bound ht) hr]

theorem den_cone (hr : 0 ≤ r) (ht : θ ∈ Icc (-angle) angle)
    (hx : t ∈ Ioc (0:ℝ) (1/2)) {u : ℝ} (hu : 1/2 ≤ u) (hv : t/4 ≤ 1-u) :
    (r+t)/64 ≤ ‖1-(2-polar r θ)*(u:ℂ)/2‖ := by
  have he := cone_sum (show 0 ≤ 1-u by linarith [hx.1])
    (show 0 ≤ r*u/2 by have : 0 ≤ u := le_trans (by norm_num) hu; positivity) ht
  rw [show 1-(2-polar r θ)*(u:ℂ)/2 = ((1-u:ℝ):ℂ)+polar (r*u/2) θ by
    unfold polar; push_cast; ring]
  exact le_trans (by nlinarith) he

def linear (z : ℂ) (t : ℝ) := 1-z*((1-b*t:ℝ):ℂ)/2

theorem den_bounds (hr : 0 ≤ r) (ha : θ ∈ Icc (-angle) angle)
    (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    (r+t)/64 ≤ ‖divi (2-polar r θ) t‖ ∧ (r+t)/64 ≤ ‖linear (2-polar r θ) t‖ := by
  have hp := ht.1
  have hb := b_pos
  have hx : b*t ≤ 1/2 := by nlinarith [Binary.b_one,ht.2]
  have hm : b*t/2 ≤ 1-exp (-(b*t)) := by
    rw [exp_neg]
    have h := one_div_le_one_div_of_le (by positivity : 0 < b*t+1) (add_one_le_exp (b*t))
    rw [one_div,one_div] at h
    apply le_trans _ (sub_le_sub_left h 1)
    rw [← one_div,le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ b*t by positivity) (show 0 ≤ 1-b*t by linarith)]
  rw [divi,dyad,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_div_assoc,linear]
  exact ⟨den_cone hr ha ht (by linarith [add_one_le_exp (-(b*t))])
    (by nlinarith [Binary.b_half]),den_cone hr ha ht (by linarith) (by nlinarith [Binary.b_half])⟩
end Farhi.Paper.Wide
end

/- ConeRatio -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Wide
open Cauchy Disk OddProof
variable {z w : ℂ} {a x y s t r δ θ : ℝ}

open Transfer

def D₁ := 64*(D₀+4*bound)
theorem D₁_pos : 0 < D₁ := by have := D₀_pos; have := bound_pos; unfold D₁; positivity

theorem radius (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle) :
    2-polar r θ ∈ region := (inner_mem hr le_rfl (by linarith) (by linarith) ha).1

theorem initial (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle) :
    ‖Disk.F (2-polar r θ) 0‖ ≤ 2*bound/r := by
  have hz := radius hr hu ha
  have hb := (shift hz.1.le (show (1:ℝ) ∈ Ioc 0 1 by norm_num)).1
  rw [Disk.F,norm_div,show divi (2-polar r θ) 0 = polar r θ/2 by simp [divi,dyad]; ring,
    norm_div,Complex.norm_ofNat,polar_norm hr.le]
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith

theorem ratio_sector (hr : 0 < r) (hu : r < 1/2) (ha : θ ∈ Icc (-angle) angle)
    (ht : t ∈ Ioc (0:ℝ) (1/2)) (hs : L*t ≤ 1) :
    ‖Disk.F (2-polar r θ) t-Disk.F (2-polar r θ) 0‖ ≤ D₁/r*(t/(r+t)) := by
  have hp := ht.1
  have hx := ratio (radius hr hu ha) ⟨hp,by linarith [ht.2]⟩ hs
  have he := (mul_le_mul_of_nonneg_left (den_bounds hr.le ha ht).1 (norm_nonneg _)).trans hx
  apply le_trans (b := D₁*t/(r*(r+t))) _ (le_of_eq (by rw [div_mul_div_comm]))
  have hi := D₀_pos
  rw [le_div_iff₀ (by positivity),D₁]
  have hv := (le_div_iff₀ hr).mp (initial hr hu ha)
  linarith only [mul_le_mul_of_nonneg_right he hr.le,mul_le_mul_of_nonneg_right hv hp.le,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hi.le (show r ≤ 1 by linarith)) hp.le]
end Farhi.Paper.Wide
end

#print axioms Farhi.Paper.Wide.sep
#print axioms Farhi.Paper.Wide.mul_bound
#print axioms Farhi.Paper.Wide.single_deriv
#print axioms Farhi.Paper.Wide.single_lip
#print axioms Farhi.Paper.Wide.atom_bound
#print axioms Farhi.Paper.Wide.atom_diff
#print axioms Farhi.Paper.Wide.series_sum
#print axioms Farhi.Paper.Wide.series_diff
#print axioms Farhi.Paper.Wide.total_nn
#print axioms Farhi.Paper.Wide.series_bounds
#print axioms Farhi.Paper.Wide.L_pos
#print axioms Farhi.Paper.Wide.bound_pos
#print axioms Farhi.Paper.Wide.shift
#print axioms Farhi.Paper.Wide.exp_bounds
#print axioms Farhi.Paper.Wide.series_cont
#print axioms Farhi.Paper.Wide.small_cut
#print axioms Farhi.Paper.Wide.no_zero
#print axioms Farhi.Paper.Wide.analytic_F
#print axioms Farhi.Paper.Wide.cont_F
#print axioms Farhi.Paper.Wide.D₀_pos
#print axioms Farhi.Paper.Wide.divi_diff
#print axioms Farhi.Paper.Wide.ratio
#print axioms Farhi.Paper.Wide.local_ratio
#print axioms Farhi.Paper.Wide.cos_bound
#print axioms Farhi.Paper.Wide.cone_sum
#print axioms Farhi.Paper.Wide.den_cone
#print axioms Farhi.Paper.Wide.den_bounds
#print axioms Farhi.Paper.Wide.D₁_pos
#print axioms Farhi.Paper.Wide.radius
#print axioms Farhi.Paper.Wide.initial
#print axioms Farhi.Paper.Wide.ratio_sector
