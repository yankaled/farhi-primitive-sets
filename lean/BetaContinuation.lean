import SectorErrors

/- BetaDisk -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def dom (δ : ℝ) := ball (0:ℂ) (δ/4) ∩ Complex.slitPlane
def pair (w : ℂ) := Complex.Gamma (w+1)*Complex.Gamma (1-w)
def off (w : ℂ) := Complex.log (2*q (2-w))
def beta (w : ℂ) := Complex.exp (w*(Complex.log w-off w))*pair w/w
def tailK (w : ℂ) (t : ℝ) := Disk.leading (1-w) t / linear (2-w) t
def tail (δ : ℝ) (w : ℂ) := ∫ t in Ioi δ, tailK w t
def cut (δ : ℝ) (w : ℂ) :=
  H δ (2-w)-q (2-w)*(∫ t in Ioc (0:ℝ) δ, Q (2-w) t)

theorem dom_open : IsOpen (dom δ) := isOpen_ball.inter Complex.isOpen_slitPlane

theorem dom_of_real (hx : x ∈ Ioo (0:ℝ) (δ/4)) : (x:ℂ) ∈ dom δ := by
  exact ⟨by rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]; exact hx.2,
    Or.inl (by simpa using hx.1)⟩

theorem dom_connected (hd : 0 < δ) : IsPreconnected (dom δ) := by
  have hx := dom_of_real (show δ/8 ∈ Ioo (0:ℝ) (δ/4) from ⟨by positivity,by linarith⟩)
  have hb := (convex_ball (0:ℂ) (δ/4)).starConvex hx.1
  have hs : StarConvex ℝ ((δ/8:ℝ):ℂ) Complex.slitPlane := by
    open scoped ComplexOrder in
      exact Complex.starConvex_slitPlane (by exact_mod_cast (show 0 < δ/8 by positivity))
  exact ((hb.inter hs).isPathConnected hx).isConnected.isPreconnected

theorem mem (hw : w ∈ dom δ) (hu : δ < 1/2) : 2-w ∈ region := by
  have hb : ‖w‖ < δ/4 := by simpa [mem_ball] using hw.1
  exact ⟨by linarith [norm_sub_le (2:ℂ) w,show ‖(2:ℂ)‖ = 2 by norm_num],
    by rw [sub_sub_cancel]; exact hw.2⟩

theorem pair_diff (hw : ‖w‖ < 1/2) : DifferentiableAt ℂ pair w := by
  have hg (z : ℂ) (hz : 0 < z.re) := Complex.differentiableAt_Gamma z (by
    intro m he; rw [he,Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hv := abs_le.mp (Complex.abs_re_le_norm w)
  have ha := hg (w+1) (by rw [Complex.add_re,Complex.one_re]; linarith)
  have hb := hg (1-w) (by rw [Complex.sub_re,Complex.one_re]; linarith)
  exact (ha.comp w (differentiableAt_id.add_const 1)).mul
    (hb.comp w (differentiableAt_id.const_sub 1))
end Farhi.Paper.BetaSector
end

/- TailPoint -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem lower (hw : ‖w‖ < δ/4) (hu : δ < 1/2) (ht : δ < t) :
    t/4 ≤ ‖linear (2-w) t‖ := by
  have hd : 0 < δ := by linarith [norm_nonneg w]
  have hp := hd.trans ht
  have hb := b_pos
  have he : linear (2-w) t = ((b*t:ℝ):ℂ) - (w/2)*((b*t-1:ℝ):ℂ) := by
    unfold linear; push_cast; ring
  have h : |b*t-1| ≤ t+1 := abs_le.mpr ⟨by nlinarith,by nlinarith [Binary.b_one]⟩
  rw [he]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_of_nonneg (by positivity : 0 < b*t).le,
    Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_mul (by linarith : ‖w‖/2 ≤ δ/8) h (abs_nonneg _) (by positivity)
  nlinarith [Binary.b_half]

theorem scalar (hw : ‖w‖ < δ/4) (hu : δ < 1/2) (ht : δ < t) :
    ‖tailK w t‖ ≤ 4/δ*t^(-(3/2:ℝ)) := by
  have hd : 0 < δ := by linarith [norm_nonneg w]
  have hp := hd.trans ht
  have hh := abs_le.mp (Complex.abs_re_le_norm w)
  have h1 : t^(w.re-1) ≤ (1/δ)*t^(-(1/2:ℝ)) := by
    have hv : t^(w.re-1/2) ≤ 1/δ := by
      rcases le_total t 1 with h|h
      · have he := rpow_le_rpow_of_exponent_ge hp h (by linarith : (-1:ℝ) ≤ w.re-1/2)
        rw [rpow_neg_one,← one_div] at he
        exact he.trans (one_div_le_one_div_of_le hd ht.le)
      · exact (rpow_le_one_of_one_le_of_nonpos h (by linarith : w.re-1/2 ≤ 0)).trans
          ((one_le_div hd).mpr (by linarith))
    rw [show w.re-1 = w.re-1/2+ -(1/2) by ring,rpow_add hp]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  rw [tailK,norm_div,lead_norm _ hp,Complex.sub_re,Complex.one_re,neg_sub]
  apply (div_le_div₀ (by positivity) h1 (by positivity) (lower hw hu ht)).trans
  rw [show (-(3/2):ℝ) = -(1/2)-1 by ring,rpow_sub_one hp.ne']
  exact le_of_eq (by field_simp)
  
theorem tail_analytic (hd : 0 < δ) (hu : δ < 1/2) :
    DifferentiableOn ℂ (tail δ) (ball 0 (δ/4)) ∧
    ∀ w ∈ ball (0:ℂ) (δ/4), IntegrableOn (tailK w) (Ioi δ) := by
  have hn (w : ℂ) (hw : w ∈ ball 0 (δ/4)) (t : ℝ) (ht : t ∈ Ioi δ) :
      linear (2-w) t ≠ 0 := norm_pos_iff.mp ((div_pos (hd.trans (show δ < t from ht)) (by norm_num : (0:ℝ)<4)).trans_le
        (lower (by simpa using hw) hu ht))
  apply under isOpen_ball measurableSet_Ioi
  · intro w hw t ht
    have hp := hd.trans (show δ < t from ht)
    apply ContinuousAt.continuousWithinAt
    have h : ContinuousAt Odd.H t := by unfold Odd.H; fun_prop (disch := positivity)
    have hl := hn w hw t ht
    exact (by unfold Disk.leading; fun_prop : ContinuousAt (Disk.leading (1-w)) t).div
      (by unfold linear; fun_prop) hl
  · intro t ht
    exact (by unfold Disk.leading; fun_prop : DifferentiableOn ℂ (fun w => Disk.leading (1-w) t)
      (ball 0 (δ/4))).div (by unfold linear; fun_prop : DifferentiableOn ℂ
        (fun w => linear (2-w) t) (ball 0 (δ/4))) (fun w hw => hn w hw t ht)
  · intro w hw
    obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hw)
    have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) hd
    exact ⟨ε,_,hε,hs,hi.const_mul (4/δ),fun v hv t ht => scalar (by simpa using hs hv) hu ht⟩
end Farhi.Paper.BetaSector
end

/- BetaAnalytic -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem off_diff (hw : ‖w‖ < 1/2) : DifferentiableAt ℂ off w := by
  have h : 2*q (2-w) ∈ Complex.slitPlane := by
    refine Or.inl ?_
    rw [q,show 2*((2-w)*b/2) = (2-w)*b by ring,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re,Complex.re_ofNat]
    exact mul_pos (by linarith [Complex.re_le_norm w]) b_pos
  exact (show DifferentiableAt ℂ (fun w => 2*q (2-w)) w by unfold q; fun_prop).clog h

theorem beta_diff (hu : δ < 1/2) : DifferentiableOn ℂ beta (dom δ) := by
  intro w hw
  have hb : ‖w‖ < δ/4 := by simpa using hw.1
  have h : ‖w‖ < 1/2 := by linarith
  have hl := (Complex.hasDerivAt_log hw.2).differentiableAt
  exact ((((differentiableAt_id.mul (hl.sub (off_diff h))).cexp).mul (pair_diff h)).div
    differentiableAt_id (Complex.slitPlane_ne_zero hw.2)).differentiableWithinAt

def patched (δ : ℝ) (w : ℂ) := cut δ w+w/2*tail δ w

theorem patched_diff (hd : cutoff δ) (hu : δ < 1/2) :
    DifferentiableOn ℂ (patched δ) (dom δ) := by
  have hQ := (triple 0 0 hd hu).1.1
  have hf := hQ.comp (show DifferentiableOn ℂ (fun w : ℂ => 2-w) (dom δ) by fun_prop)
    (fun _ hw => mem hw hu)
  have ht := (tail_analytic hd.1.1 hu).1.mono (show dom δ ⊆ ball 0 (δ/4) from inter_subset_left)
  have hn (w : ℂ) (hw : w ∈ dom δ) : 2-(2-w) ≠ 0 := by
    rw [sub_sub_cancel]; exact Complex.slitPlane_ne_zero hw.2
  have hH : DifferentiableOn ℂ (fun w => H δ (2-w)) (dom δ) := by
    unfold H; fun_prop (disch := exact hn)
  have hq : DifferentiableOn ℂ (fun w => q (2-w)) (dom δ) := by unfold q; fun_prop
  exact (hH.sub (hq.mul hf)).add ((differentiableOn_id.div_const 2).mul ht)
end Farhi.Paper.BetaSector
end

/- BetaMatch -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def exactTerm (x t : ℝ) := t^(x-1)/(1+PoleProof.q x*t/(x/2))
theorem exact_real (hx : 0 < x) (hu : x < 1/2) :
    IntegrableOn (exactTerm x) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), exactTerm x t) = PoleProof.betaTerm x := by
  have hq : 0 < PoleProof.q x := mul_pos b_pos (by linarith)
  have he (t : ℝ) : PoleProof.q x*t/(x/2) = t/(x/(2*PoleProof.q x)) := by field_simp
  have hs : 0 < sin (π*x) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  unfold exactTerm PoleProof.betaTerm
  simp_rw [he]
  have hb := PoleProof.beta_change (by positivity : 0 < x/(2*PoleProof.q x)) hx (by linarith)
  refine ⟨?_,hb⟩
  by_contra hn
  rw [integral_undef hn] at hb
  exact (show 0 < (x/(2*PoleProof.q x))^x*(π/sin (π*x)) by positivity).ne hb

theorem q_real (x : ℝ) : q (2-(x:ℂ)) = (PoleProof.q x:ℂ) := by
  unfold q PoleProof.q; push_cast; ring

theorem reflect (hw : w ≠ 0) : pair w/w = π/Complex.sin (π*w) := by
  rw [pair,Complex.Gamma_add_one w hw,mul_assoc,Complex.Gamma_mul_Gamma_one_sub,
    mul_div_cancel_left₀ _ hw]

theorem beta_real (hx : 0 < x) (hu : x < 1/2) : beta x = (PoleProof.betaTerm x:ℂ) := by
  have hq : 0 < PoleProof.q x := mul_pos b_pos (by linarith)
  rw [beta,mul_div_assoc,reflect (by exact_mod_cast hx.ne'),off,q_real,
    PoleProof.betaTerm,rpow_def_of_pos (by positivity),log_div hx.ne' (by positivity),
    mul_comm _ x,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_log hx.le,Complex.ofReal_log (by positivity)]
  push_cast
  rfl
end Farhi.Paper.BetaSector
end

/- PatchReal -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem real_lin (x t : ℝ) : linear (2-(x:ℂ)) t = ((x/2+PoleProof.q x*t:ℝ):ℂ) := by
  rw [linear_eq,q_real,d,sub_sub_cancel]; push_cast; rfl

theorem exact_head (hx : 0 < x) (hu : x < 1/2) (ht : 0 < t) :
    (exactTerm x t:ℂ) = ((t^(x-1):ℝ):ℂ)-q (2-x)*Q (2-x) t := by
  have hq : 0 < PoleProof.q x := mul_pos b_pos (by linarith)
  have he : Disk.leading (2-(x:ℂ)-2) t = ((t^x:ℝ):ℂ) := by
    rw [show 2-(x:ℂ)-2 = ((-x:ℝ):ℂ) by push_cast; ring,Disk.real_leading _ ht,neg_neg]
  rw [Q,he,q_real,real_lin,← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_sub]
  congr 1
  rw [exactTerm,rpow_sub_one ht.ne']
  field_simp
  ring

theorem exact_tail (hx : 0 < x) (hu : x < 1/2) (ht : 0 < t) :
    (exactTerm x t:ℂ) = (x:ℂ)/2*tailK x t := by
  have hq : 0 < PoleProof.q x := mul_pos b_pos (by linarith)
  have he : Disk.leading (1-(x:ℂ)) t = ((t^(x-1):ℝ):ℂ) := by
    rw [show 1-(x:ℂ) = ((1-x:ℝ):ℂ) by push_cast; rfl,Disk.real_leading _ ht,neg_sub]
  rw [tailK,he,real_lin,← Complex.ofReal_div,← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div,← Complex.ofReal_mul]
  congr 1
  unfold exactTerm
  field_simp

theorem patched_real (hd : cutoff δ) (hu : δ < 1/2) (hx : x ∈ Ioo (0:ℝ) (δ/4)) :
    patched δ x = beta x := by
  have hh : x < 1/2 := by linarith [hx.2]
  have hz := mem (dom_of_real hx) hu
  obtain ⟨hi,he⟩ := exact_real hx.1 hh
  have h1 := (triple 0 0 hd hu).1.2 _ hz
  obtain ⟨h2,h3⟩ := Continued.monomial hx.1 hd.1.1
  have h4 : IntegrableOn (fun t => ((t^(x-1):ℝ):ℂ)) (Ioc 0 δ) := h2.ofReal
  have hg : H δ (2-(x:ℂ)) = ((δ^x/x:ℝ):ℂ) := by
    rw [H,sub_sub_cancel,rpow_def_of_pos hd.1.1,Complex.ofReal_div,Complex.ofReal_exp,
      Complex.ofReal_mul,mul_comm]
  rw [beta_real hx.1 hh,← he,Continued.split hd.1.1 hi,Complex.ofReal_add,
    ← integral_complex_ofReal,← integral_complex_ofReal,patched]
  congr 1
  · have hm : EqOn (fun t => (exactTerm x t:ℂ))
        (fun t => ((t^(x-1):ℝ):ℂ)-q (2-x)*Q (2-x) t) (Ioc 0 δ) :=
      fun _ ht => exact_head hx.1 hh ht.1
    erw [setIntegral_congr_fun measurableSet_Ioc hm,integral_sub h4 (h1.const_mul _),
      integral_const_mul,integral_complex_ofReal,h3,cut,hg]
    rfl
  · erw [tail,← integral_const_mul]
    symm
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
      exact_tail hx.1 hh (hd.1.1.trans ht)
end Farhi.Paper.BetaSector
end

/- Patch -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.BetaSector
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem identity (hd : cutoff δ) (hu : δ < 1/2) : EqOn (patched δ) beta (dom δ) := by
  have h := hd.1.1
  have hv : δ/8 ∈ Ioo (0:ℝ) (δ/4) := ⟨by positivity,by linarith⟩
  apply ((patched_diff hd hu).analyticOnNhd dom_open).eqOn_of_preconnected_of_frequently_eq
    ((beta_diff hu).analyticOnNhd dom_open) (dom_connected h) (dom_of_real hv)
  have ht : Tendsto Complex.ofReal (𝓝[>] (δ/8)) (𝓝[≠] ((δ/8:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact show (x:ℂ) ≠ ((δ/8:ℝ):ℂ) from Complex.ofReal_injective.ne (show δ/8 < x from hx).ne'
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hv)] with x hx
  exact patched_real hd hu hx

theorem small_eq (hd : cutoff δ) (hu : δ < 1/2) (hw : w ∈ dom δ) :
    smallPart δ (2-w) = -q (2-w)/(w/2)^2*(beta w-w/2*tail δ w) := by
  have he := identity hd hu hw
  rw [patched] at he
  rw [← he,add_sub_cancel_right,smallPart,d,sub_sub_cancel,cut]

theorem pair_one : pair 0 = 1 := by simp [pair]

theorem pair_stationary : HasDerivAt pair 0 0 := by
  have h1 : HasDerivAt Complex.Gamma (-(eulerMascheroniConstant:ℂ)) (0+1) := by
    simpa using Complex.hasDerivAt_Gamma_one
  have h2 : HasDerivAt Complex.Gamma (-(eulerMascheroniConstant:ℂ)) (1-0) := by
    simpa using Complex.hasDerivAt_Gamma_one
  convert (h1.comp 0 ((hasDerivAt_id' (0:ℂ)).add_const 1)).mul
    (h2.comp 0 ((hasDerivAt_id' (0:ℂ)).const_sub 1)) using 1
  simp
end Farhi.Paper.BetaSector
end

#print axioms Farhi.Paper.BetaSector.dom_open
#print axioms Farhi.Paper.BetaSector.dom_of_real
#print axioms Farhi.Paper.BetaSector.dom_connected
#print axioms Farhi.Paper.BetaSector.mem
#print axioms Farhi.Paper.BetaSector.pair_diff
#print axioms Farhi.Paper.BetaSector.lower
#print axioms Farhi.Paper.BetaSector.scalar
#print axioms Farhi.Paper.BetaSector.tail_analytic
#print axioms Farhi.Paper.BetaSector.off_diff
#print axioms Farhi.Paper.BetaSector.beta_diff
#print axioms Farhi.Paper.BetaSector.patched_diff
#print axioms Farhi.Paper.BetaSector.exact_real
#print axioms Farhi.Paper.BetaSector.q_real
#print axioms Farhi.Paper.BetaSector.reflect
#print axioms Farhi.Paper.BetaSector.beta_real
#print axioms Farhi.Paper.BetaSector.real_lin
#print axioms Farhi.Paper.BetaSector.exact_head
#print axioms Farhi.Paper.BetaSector.exact_tail
#print axioms Farhi.Paper.BetaSector.patched_real
#print axioms Farhi.Paper.BetaSector.identity
#print axioms Farhi.Paper.BetaSector.small_eq
#print axioms Farhi.Paper.BetaSector.pair_one
#print axioms Farhi.Paper.BetaSector.pair_stationary
