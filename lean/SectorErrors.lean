import LayerContinuation

/- DenCost -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def cost (r t : ℝ) := t^(-r)/(r+t)^2
theorem cost_int (hr : 0 < r) (hu : r < 1/2) (hh : r ≤ δ) :
    IntegrableOn (cost r) (Ioc (0:ℝ) δ) ∧ (∫ t in Ioc (0:ℝ) δ, cost r t) ≤ 9/r := by
  obtain ⟨h1,h2⟩ := Continued.monomial (show 0 < 1-r by linarith) hr
  rw [show (1:ℝ)-r-1 = -r by ring] at h1 h2
  have hi := h1.div_const (r^2)
  have ha : ∀ᵐ t ∂volume.restrict (Ioc 0 r), ‖cost r t‖ ≤ t^(-r)/r^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := ht.1
    rw [cost,Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hr.le (by linarith) 2)
  have hm : Measurable (cost r) := by unfold cost; fun_prop
  have hi' := hi.mono' hm.aestronglyMeasurable ha
  have hL : (∫ t in Ioc (0:ℝ) r, cost r t) ≤ 6/r := by
    apply (le_trans (le_abs_self _) _)
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le hi ha).trans
    rw [integral_div,h2,show (1:ℝ)-r = -r+1 by ring,rpow_add_one hr.ne']
    have h3 : 0 < -r+1 := by linarith
    field_simp
    linarith [power_small hr]
  have hj : IntervalIntegrable (fun t : ℝ => 1/t^2) volume r δ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro t ht
    have := hr.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hH : ∀ᵐ t ∂volume.restrict (Ioc r δ), ‖cost r t‖ ≤ 3*(1/t^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := hr.trans ht.1
    rw [cost,Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one]
    exact div_le_div₀ (by norm_num) ((rpow_le_rpow_of_nonpos hr ht.1.le
      (neg_nonpos.mpr hr.le)).trans (power_small hr)) (by positivity)
      (pow_le_pow_left₀ hp.le (by linarith) 2)
  have hj' := (hj.1.const_mul 3).mono' hm.aestronglyMeasurable hH
  have he : (∫ t in Ioc r δ, (1:ℝ)/t^2) = -δ⁻¹ - -r⁻¹ := by
    rw [← intervalIntegral.integral_of_le hh]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹) _ hj
    rw [uIcc_of_le hh]
    intro t ht
    have h := hr.trans_le ht.1
    convert ((hasDerivAt_id' t).inv h.ne').neg using 1
    field_simp
  have hdj : Disjoint (Ioc 0 r) (Ioc r δ) := disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  rw [← Ioc_union_Ioc_eq_Ioc hr.le hh,setIntegral_union hdj measurableSet_Ioc hi' hj']
  refine ⟨IntegrableOn.union hi' hj',?_⟩
  have h := norm_integral_le_of_norm_le (hj.1.const_mul 3) hH
  rw [integral_const_mul,he,Real.norm_eq_abs] at h
  have hp := hr.trans_le hh
  simp only [div_eq_mul_inv] at hL ⊢
  linarith [(abs_le.mp h).2,inv_pos.mpr hp]
end Farhi.Paper.Growth
end

/- ErrorSector -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem error_point (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2)
    (hr : 0 < r) (hh : r ≤ δ) (ha : θ ∈ Icc (-angle) angle) (ht : t ∈ Ioc (0:ℝ) δ) :
    ‖E τ β (2-polar r θ) t‖ ≤
      (B τ β*2*64^2)*cost r t+(C τ β*64/r)*maj t := by
  have hp := ht.1
  have hv := ht.2.trans hu.le
  have hz := radius hr (hh.trans_lt hu) ha
  have hl := (Disk.conditions hd.1 ht).2.1
  obtain ⟨h1,h2⟩ := Wide.den_bounds hr.le ha ⟨hp,hv⟩
  have h3 : ‖(Disk.divi (2-polar r θ) t)⁻¹‖ ≤ 64/(r+t) := by
    rw [norm_inv,← one_div]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by rw [one_div,inv_div])
  have h4 : ‖(linear (2-polar r θ) t)⁻¹‖ ≤ 64/(r+t) := by
    rw [norm_inv,← one_div]
    exact (one_div_le_one_div_of_le (by positivity) h2).trans_eq (by rw [one_div,inv_div])
  have h5 := h4.trans (div_le_div_of_nonneg_left (by norm_num) hr (by linarith : r ≤ r+t))
  have h6 : -r ≤ 2-(2-polar r θ).re := by
    rw [Complex.sub_re,Complex.re_ofNat,sub_sub_cancel]
    simpa only [polar_norm hr.le] using (abs_le.mp (Complex.abs_re_le_norm (polar r θ))).1
  have h7 := rpow_le_rpow_of_exponent_ge hp (by linarith : t ≤ 1) h6
  have h8 := h7.trans (rpow_le_rpow_of_exponent_ge hp (by linarith : t ≤ 1)
    (by linarith : -(1/2:ℝ) ≤ -r))
  have h9 : 0 < 1-log t := by linarith
  obtain ⟨_,hb,hc⟩ := Model.constants τ β
  apply (majorize τ β hz ⟨hp,hv⟩ hl ((mul_le_mul_of_nonneg_left ht.2 Wide.L_pos.le).trans hd.2)).trans
  rw [mul_add,cost,maj]
  apply add_le_add
  · apply (mul_le_mul h7
      (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B τ β*2)) h4
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans
    exact le_of_eq (by field_simp)
  · apply (mul_le_mul h8 (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C τ β*(1-log t)))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)

def eC (δ τ β : ℝ) := B τ β*2*64^2*9+C τ β*64*(∫ t in Ioc (0:ℝ) δ, maj t)

theorem error_sector (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2)
    (hr : 0 < r) (hh : r ≤ δ) (ha : θ ∈ Icc (-angle) angle) :
    ‖∫ t in Ioc (0:ℝ) δ, E τ β (2-polar r θ) t‖ ≤ eC δ τ β/r := by
  obtain ⟨hi,hb⟩ := cost_int hr (hh.trans_lt hu) hh
  have h1 := hi.const_mul (B τ β*2*64^2)
  have h2 := (maj_int hd).const_mul (C τ β*64/r)
  apply (norm_integral_le_of_norm_le (h1.add h2) ?_).trans
  · erw [integral_add h1 h2,integral_const_mul,integral_const_mul,eC]
    have hp := (Model.constants τ β).2.1
    apply (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B τ β*2*64^2)) le_rfl).trans
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact error_point τ β hd hu hr hh ha ht
end Farhi.Paper.Growth
end

/- JSmall -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem R_ge (_hr : 0 < r) (hl : log r ≤ -1) : 1 ≤ Rlog r := by
  rw [Rlog,one_div,log_inv]; linarith

theorem ratio_scale (hr : 0 < r) (hu : r < 1/4) (hl : log r ≤ -1) (ht : t ∈ Ioc (0:ℝ) r) :
    t^(-r)*(1-log t) ≤ 18*Rlog r*((r/t)^(1/2:ℝ)) := by
  have hp := ht.1
  have h1 : 1 ≤ r/t := (one_le_div hp).mpr ht.2
  have hx := R_ge hr hl
  have h2 : 1 ≤ (r/t)^((1:ℝ)/4) := one_le_rpow h1 (by norm_num)
  have he : t^(-r) ≤ 3*(r/t)^(1/4:ℝ) := by
    have hg := rpow_le_rpow_of_exponent_le h1 hu.le
    apply le_trans _ (mul_le_mul (power_small hr) hg (by positivity) (by norm_num))
    rw [div_rpow hr.le hp.le,rpow_neg hr.le,rpow_neg hp.le]
    exact le_of_eq (by field_simp)
  have hh := log_le_rpow_div (show 0 ≤ r/t by positivity) (by norm_num : 0 < (1:ℝ)/4)
  rw [log_div hr.ne' hp.ne'] at hh
  have hj : 1-log t ≤ 6*Rlog r*(r/t)^(1/4:ℝ) := by
    have ho : Rlog r = -log r := by rw [Rlog,one_div,log_inv]
    nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ (r/t)^(1/4:ℝ)) hx]
  have hs : 0 < 1-log t := by linarith [log_le_log hp ht.2]
  apply (mul_le_mul he hj hs.le (by positivity)).trans
  rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num,rpow_add (by positivity : 0 < r/t)]
  exact le_of_eq (by ring)

theorem scale_int (hr : 0 < r) :
    IntegrableOn (fun t => (r/t)^(1/2:ℝ)) (Ioc 0 r) ∧
    (∫ t in Ioc 0 r, (r/t)^(1/2:ℝ)) = 2*r := by
  obtain ⟨hi,he⟩ := Continued.monomial (show (0:ℝ) < 1/2 by norm_num) hr
  have hh : EqOn (fun t => (r/t)^(1/2:ℝ)) (fun t => r^(1/2:ℝ)*t^((1:ℝ)/2-1)) (Ioc 0 r) := by
    intro t ht
    dsimp only
    rw [div_rpow hr.le ht.1.le,show (1:ℝ)/2-1 = -(1/2) by norm_num,rpow_neg ht.1.le,div_eq_mul_inv]
  refine ⟨IntegrableOn.congr_fun (hi.const_mul _) hh.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hh,integral_const_mul,he,← mul_div_assoc,
    ← rpow_add hr,show (1:ℝ)/2+1/2 = 1 by norm_num,rpow_one]
  ring
end Farhi.Paper.Growth
end

/- JLowCone -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem linear_cap (hr : 0 < r) (ha : θ ∈ Icc (-angle) angle)
    (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    ‖(linear (2-polar r θ) t)⁻¹‖ ≤ 64/(r+t) := by
  have hp := ht.1
  rw [norm_inv,← one_div]
  exact (one_div_le_one_div_of_le (by positivity) (Wide.den_bounds hr.le ha ht).2).trans_eq
    (by rw [one_div,inv_div])

theorem low (τ β : ℝ) (hr : 0 < r) (hu : r < 1/4) (hl : log r ≤ -1)
    (ha : θ ∈ Icc (-angle) angle) :
    ‖∫ t in Ioc (0:ℝ) r, J τ β (2-polar r θ) t‖ ≤ 4608*A τ β*Rlog r := by
  have hz := radius hr (by linarith) ha
  have hA := (Model.constants τ β).1
  have hR := R_ge hr hl
  obtain ⟨hi,he⟩ := scale_int hr
  apply (norm_integral_le_of_norm_le (hi.const_mul (2304*A τ β*Rlog r/r)) ?_).trans
  · rw [integral_const_mul,he]
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := ht.1
    have hh := (log_le_log hp ht.2).trans hl
    have ht' : t ∈ Ioc (0:ℝ) (1/2) := ⟨hp,by linarith [ht.2]⟩
    have hv : 1-log t > 0 := by linarith
    have hx := (abs_le.mp (Complex.abs_re_le_norm (polar r θ))).1
    rw [polar_norm hr.le] at hx
    have hq := mul_le_mul (rpow_le_rpow_of_exponent_ge hp (by linarith [ht.2] : t ≤ 1)
        (by rw [Complex.sub_re,Complex.re_ofNat]; linarith : -r ≤ 2-(2-polar r θ).re))
      ((linear_cap hr ha ht').trans (div_le_div_of_nonneg_left (by norm_num) hr
        (by linarith : r ≤ r+t))) (norm_nonneg _) (by positivity)
    rw [J,norm_mul,norm_mul,Q_norm _ hp]
    apply (mul_le_mul (mul_le_mul hq (q_bound hz) (norm_nonneg _) (by positivity))
      (G_size τ β hz hp hh) (norm_nonneg _) (by positivity)).trans
    have h := mul_le_mul_of_nonneg_left (ratio_scale hr hu hl ht)
      (by positivity : 0 ≤ 128*A τ β/r)
    convert h using 1 <;> ring
end Farhi.Paper.Growth
end

/- JHighCone -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem kernel_high (hr : 0 < r) (hu : r < 1/4) (hl : log r ≤ -1) (hs : r*(-log r)^2 ≤ 1)
    (ha : θ ∈ Icc (-angle) angle) (ht : t ∈ Ioc r (1/2)) (hv : log t ≤ -1) :
    ‖Q (2-polar r θ) t*q (2-polar r θ)-1/(t:ℂ)‖ ≤
      128*(4*r*(1/t^2)+(2*r*(-log r))*(1/t)) := by
  have hz := radius hr (by linarith) ha
  have hp := hr.trans ht.1
  have hg := log_le_log hr ht.1.le
  have hn := linear_ne hz ⟨hp.le,ht.2⟩
  have hL := (linear_cap hr ha ⟨hp,ht.2⟩).trans
    (div_le_div_of_nonneg_left (by norm_num) hp (by linarith : t ≤ r+t))
  have hH : 0 < -log r := by linarith
  have he : ‖Disk.leading (2-polar r θ-2) t-1‖ ≤ 2*(r*(-log r)) := by
    have hh : ‖(2-polar r θ-2)*(Odd.H t:ℂ)‖ ≤ r*(-log r) := by
      rw [norm_mul,show 2-polar r θ-2 = -polar r θ by ring,norm_neg,polar_norm hr.le,
        Complex.norm_of_nonneg (by unfold Odd.H; linarith : 0 ≤ Odd.H t)]
      exact mul_le_mul_of_nonneg_left (by unfold Odd.H; linarith) hr.le
    have h1 : r*(-log r) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left (show -log r ≤ (-log r)^2 by nlinarith) hr.le]
    exact (Complex.norm_exp_sub_one_le (hh.trans h1)).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  let z := 2-polar r θ
  have hd : ‖d z‖ = r/2 := by
    rw [d,show 2-z = polar r θ by unfold z; ring,norm_div,polar_norm hr.le,Complex.norm_ofNat]
  have h0 : (t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hx : Q z t*q z-1/(t:ℂ) =
      (Disk.leading (z-2) t-1)*(linear z t)⁻¹*q z-d z*(linear z t)⁻¹*(t:ℂ)⁻¹ := by
    have hi : linear z t ≠ 0 := hn
    rw [Q]
    field_simp
    rw [linear_eq]
    ring
  rw [hx]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul,hd,norm_inv (t:ℂ),Complex.norm_of_nonneg hp.le]
  apply (add_le_add
    (mul_le_mul (mul_le_mul he hL (norm_nonneg _) (by positivity)) (q_bound hz)
      (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (by positivity : 0 ≤ r/2)) (by positivity : 0 ≤ t⁻¹))).trans
  field_simp
  linarith
end Farhi.Paper.Growth
end

/- JHighIntegral -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def simpJ (τ β : ℝ) (z : ℂ) (t : ℝ) := G τ β z t/(t:ℂ)
def jC (τ β : ℝ) := 4608*A τ β+128*A τ β*12*Continued.scale 0

theorem replace (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2)
    (hr : 0 < r) (hu' : r < 1/4) (hh : r ≤ δ) (hs : r*(-log r)^2 ≤ 1)
    (ha : θ ∈ Icc (-angle) angle) :
    ‖(∫ t in Ioc (0:ℝ) δ, J τ β (2-polar r θ) t) -
      (∫ t in Ioc r δ, simpJ τ β (2-polar r θ) t)‖ ≤ jC τ β*Rlog r := by
  let z := 2-polar r θ
  have hz := radius hr (hh.trans_lt hu) ha
  have hl := (log_le_log hr hh).trans hd.1.2.1
  have hi := (triple τ β hd hu).2.1.2 _ hz
  have h1 := hi.mono_set (Ioc_subset_Ioc_right hh)
  have h2 := hi.mono_set (Ioc_subset_Ioc_left hr.le)
  have h3 : IntegrableOn (simpJ τ β z) (Ioc r δ) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    intro t ht
    have hp := hr.trans_le ht.1
    have hH : 0 < Odd.H t := by unfold Odd.H; linarith [log_le_log hp ht.2,hd.1.2.1]
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    apply ContinuousAt.continuousWithinAt
    unfold simpJ G T Continued.T
    have h : ContinuousAt Odd.H t := by unfold Odd.H; fun_prop (disch := positivity)
    fun_prop (disch := first | exact hn | exact hH.ne')
  have hdj : Disjoint (Ioc 0 r) (Ioc r δ) := disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  rw [← Ioc_union_Ioc_eq_Ioc hr.le hh,setIntegral_union hdj measurableSet_Ioc h1 h2,add_sub_assoc,
    ← integral_sub h2 h3,jC,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (low τ β hr hu' hl ha)
  obtain ⟨hj,hj'⟩ := Finer.jCost_bound 0 hr hh hd.1.2.1 hs
  have hA := (Model.constants τ β).1
  apply (norm_integral_le_of_norm_le (hj.const_mul (128*A τ β)) ?_).trans
  · rw [integral_const_mul,Rlog,one_div,log_inv]
    apply (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 128*A τ β)).trans
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := hr.trans ht.1
    have hv := (log_le_log hp ht.2).trans hd.1.2.1
    have hT := (G_size τ β hz hp hv).trans (mul_le_mul_of_nonneg_left
      (by linarith [log_le_log hr ht.1.le] : 1-log t ≤ 1-log r) hA.le)
    have h₀ := kernel_high hr hu' hl hs ha ⟨ht.1,ht.2.trans hu.le⟩ hv
    rw [J,simpJ,show G τ β z t/(t:ℂ) = 1/(t:ℂ)*G τ β z t by ring,← sub_mul,norm_mul]
    have hR : 0 < -log r := by linarith
    have hR' : 0 < 1-log r := by linarith
    apply (mul_le_mul h₀ hT (norm_nonneg _) (by positivity)).trans
    rw [Finer.jCost]
    have he : 1 ≤ Continued.scale 0 := by unfold Continued.scale; linarith [RegularEuler.B_pos,abs_nonneg (0:ℝ)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hR'.le) (by positivity))
      (by positivity : 0 ≤ 128*A τ β))
    exact le_of_eq (by ring)
end Farhi.Paper.Growth
end

/- JTop -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem main_integral (hr : 0 < r) (hh : r ≤ δ) :
    IntegrableOn (fun t => (2*Odd.H t)/t) (Ioc r δ) ∧
    (∫ t in Ioc r δ, (2*Odd.H t)/t) = (-log r)^2-(-log δ)^2 := by
  have hi : IntervalIntegrable (fun t => 2*Odd.H t/t) volume r δ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro t ht
    have := hr.trans_le ht.1
    unfold Odd.H
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  refine ⟨hi.1,?_⟩
  rw [← intervalIntegral.integral_of_le hh,← neg_sub_neg]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(-log t)^2) _ hi
  rw [uIcc_of_le hh]
  intro t ht
  have hp := hr.trans_le ht.1
  convert (((hasDerivAt_log hp.ne').neg).pow 2).neg using 1
  simp only [Odd.H,Pi.neg_apply]; ring

theorem second_integral (hr : 0 < r) (hh : r ≤ δ) (hd : log δ ≤ -1) :
    IntegrableOn (fun t => 1/t) (Ioc r δ) ∧ (∫ t in Ioc r δ, (1:ℝ)/t) ≤ Rlog r := by
  constructor
  · apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    intro t ht
    have := hr.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · rw [← intervalIntegral.integral_of_le hh,integral_one_div_of_pos hr (hr.trans_le hh),
      log_div (hr.trans_le hh).ne' hr.ne',Rlog,one_div,log_inv]
    linarith

def res (τ β r : ℝ) := τ*2*b*log (Rlog r)+τ*|β|+X

theorem upper_error (hτ : 0 ≤ τ) (β : ℝ) (hz : z ∈ region) (hr : 0 < r)
    (_hh : r ≤ δ) (hd : log δ ≤ -1) (ht : t ∈ Ioc r δ) :
    ‖simpJ τ β z t-((τ*b:ℝ):ℂ)*((2*Odd.H t/t:ℝ):ℂ)‖ ≤ res τ β r*(1/t) := by
  have hp := hr.trans ht.1
  have hy : 1 ≤ Odd.H t := by unfold Odd.H; linarith [log_le_log hp ht.2]
  have hy' : Odd.H t ≤ Rlog r := by rw [Rlog,Odd.H,one_div,log_inv]; linarith [log_le_log hr ht.1.le]
  have he : simpJ τ β z t-((τ*b:ℝ):ℂ)*((2*Odd.H t/t:ℝ):ℂ) =
      (((τ*β-τ*2*b*log (Odd.H t):ℝ):ℂ)+Xi z)/(t:ℂ) := by
    unfold simpJ G T Continued.T; push_cast; ring
  rw [he,norm_div,Complex.norm_of_nonneg hp.le,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,res]
  apply add_le_add _ (Xi_bound hz)
  apply (abs_sub _ _).trans
  have hb := b_pos
  have h1 := log_nonneg hy
  rw [abs_mul,abs_of_nonneg hτ,abs_of_nonneg (by positivity : 0 ≤ τ*2*b*log (Odd.H t)),add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le hy) hy') (by positivity)) le_rfl
end Farhi.Paper.Growth
end

/- JComplex -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem log_sq (hr : 0 < r) (hl : log r ≤ -1) (θ : ℝ) :
    ‖Complex.log (polar r θ)^2-(Rlog r:ℂ)^2‖ ≤ π*(2+π)*Rlog r := by
  have hh := R_ge hr hl
  have he : ‖Complex.log (polar r θ)+(Rlog r:ℂ)‖ ≤ π := by
    rw [Complex.log,polar_norm hr.le,Rlog,one_div,log_inv,Complex.ofReal_neg,
      add_right_comm,add_neg_cancel,zero_add,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have hv := log_size hr hl θ
  rw [Principal.l,sub_sub_cancel,norm_neg] at hv
  rw [sq_sub_sq,norm_mul,mul_comm]
  apply (mul_le_mul (norm_sub_le _ _) he (norm_nonneg _) (by positivity)).trans
  rw [Complex.norm_of_nonneg (by linarith : 0 ≤ Rlog r)]
  linarith only [mul_le_mul_of_nonneg_right hv pi_pos.le]

theorem simp_integral (hτ : 0 ≤ τ) (β : ℝ) (hz : z ∈ region) (hr : 0 < r)
    (hh : r ≤ δ) (hd : log δ ≤ -1) :
    ‖(∫ t in Ioc r δ, simpJ τ β z t) -
      ((τ*b:ℝ):ℂ)*(((Rlog r)^2-(-log δ)^2:ℝ):ℂ)‖ ≤ res τ β r*Rlog r := by
  obtain ⟨hi,he⟩ := main_integral hr hh
  obtain ⟨hj,hh'⟩ := second_integral hr hh hd
  have hB : 0 ≤ res τ β r := by
    have := X_pos
    have := b_pos
    have := log_nonneg (R_ge hr ((log_le_log hr hh).trans hd))
    unfold res; positivity
  have h1 := hj.const_mul (res τ β r)
  have h2 := hi.ofReal.const_mul ((τ*b:ℝ):ℂ)
  have h3 : ∀ᵐ t ∂volume.restrict (Ioc r δ),
      ‖simpJ τ β z t-((τ*b:ℝ):ℂ)*((2*Odd.H t/t:ℝ):ℂ)‖ ≤ res τ β r*(1/t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact upper_error hτ β hz hr hh hd ht
  have h4 : IntegrableOn (simpJ τ β z) (Ioc r δ) := by
    have hi' : IntegrableOn (fun t => simpJ τ β z t-((τ*b:ℝ):ℂ)*((2*Odd.H t/t:ℝ):ℂ)) (Ioc r δ) := by
      refine h1.mono' ?_ h3
      apply Measurable.aestronglyMeasurable
      unfold simpJ G T Continued.T Odd.H; fun_prop
    exact IntegrableOn.congr_fun (hi'.add h2) (fun t _ => sub_add_cancel _ _) measurableSet_Ioc
  have h := norm_integral_le_of_norm_le h1 h3
  erw [integral_sub h4 h2,integral_const_mul,integral_complex_ofReal,he,integral_const_mul] at h
  rw [show Rlog r = -log r by rw [Rlog,one_div,log_inv]] at hh' ⊢
  exact h.trans (mul_le_mul_of_nonneg_left hh' hB)
end Farhi.Paper.Growth
end

/- JCombined -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Growth
open Wide Slope Transfer Model
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def jBound (δ τ β : ℝ) := |jC τ β| +τ*|β| +X+2*b+τ*b*((-log δ)^2+π*(2+π))
def jValue (δ τ β : ℝ) (z : ℂ) := ∫ t in Ioc (0:ℝ) δ, J τ β z t

theorem jSector (hτ : 0 ≤ τ) (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2)
    (hr : 0 < r) (hu' : r < 1/4) (hh : r ≤ δ) (hs : r*(-log r)^2 ≤ 1)
    (ha : θ ∈ Icc (-angle) angle) :
    ‖jValue δ τ β (2-polar r θ)-((τ*b:ℝ):ℂ)*Complex.log (polar r θ)^2‖ ≤
      jBound δ τ β*Transfer.factor τ (Rlog r) := by
  have hl := (log_le_log hr hh).trans hd.1.2.1
  have hR := R_ge hr hl
  have hR' := zero_lt_one.trans_le hR
  have hz := radius hr (hh.trans_lt hu) ha
  have hb := b_pos
  have hj := replace τ β hd hu hr hu' hh hs ha
  have hi := simp_integral hτ β hz hr hh hd.1.2.1
  have hs' := log_sq hr hl θ
  let X₁ := ∫ t in Ioc r δ, simpJ τ β (2-polar r θ) t
  let X₂ := ((τ*b:ℝ):ℂ)*(((Rlog r)^2-(-log δ)^2:ℝ):ℂ)
  have hx : ‖X₂-((τ*b:ℝ):ℂ)*Complex.log (polar r θ)^2‖ ≤ τ*b*((-log δ)^2+π*(2+π))*Rlog r := by
    unfold X₂
    rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ τ*b),
      Complex.ofReal_sub,Complex.ofReal_pow,sub_right_comm,mul_assoc (τ*b)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sub_le _ _).trans
    rw [norm_sub_rev,Complex.norm_of_nonneg (sq_nonneg (-log δ))]
    linarith only [hs',le_mul_of_one_le_right (sq_nonneg (-log δ)) hR]
  apply (norm_sub_le_norm_sub_add_norm_sub _ X₁ _).trans
  apply (add_le_add hj ((norm_sub_le_norm_sub_add_norm_sub _ X₂ _).trans (add_le_add hi hx))).trans
  have hp := log_nonneg hR
  have h0 : 0 ≤ |jC τ β| +τ*|β| +X+τ*b*((-log δ)^2+π*(2+π)) := by have := X_pos; positivity
  unfold jBound res Transfer.factor
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (jC τ β)) hR'.le,
    mul_nonneg h0 (show 0 ≤ τ*log (Rlog r)*Rlog r by positivity),mul_pos hb hR']
end Farhi.Paper.Growth
end

#print axioms Farhi.Paper.Growth.cost_int
#print axioms Farhi.Paper.Growth.error_point
#print axioms Farhi.Paper.Growth.error_sector
#print axioms Farhi.Paper.Growth.R_ge
#print axioms Farhi.Paper.Growth.ratio_scale
#print axioms Farhi.Paper.Growth.scale_int
#print axioms Farhi.Paper.Growth.linear_cap
#print axioms Farhi.Paper.Growth.low
#print axioms Farhi.Paper.Growth.kernel_high
#print axioms Farhi.Paper.Growth.replace
#print axioms Farhi.Paper.Growth.main_integral
#print axioms Farhi.Paper.Growth.second_integral
#print axioms Farhi.Paper.Growth.upper_error
#print axioms Farhi.Paper.Growth.log_sq
#print axioms Farhi.Paper.Growth.simp_integral
#print axioms Farhi.Paper.Growth.jSector
