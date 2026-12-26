import AuxiliarySector

/- CFac -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Slope
open OddProof Wide
variable {z w : ℂ} {u x y s t r δ θ : ℝ}

def fac (p : OddPrime) (z : ℂ) (t : ℝ) :=
  (Odd.r p.val t:ℂ)/(1-z*(Odd.r p.val t:ℂ))
def slopeT (p : OddPrime) (z : ℂ) (t : ℝ) :=
  -(z*(z-1)*log p.val)*(fac p 1 t * fac p z t)
def Xi (z : ℂ) := z*κ + ∑' p, slopeT p z 0

theorem sep (p : OddPrime) (hz : ‖z‖ ≤ 5/2) (ht : 0 ≤ t) :
    1/6 ≤ ‖1-z*(Odd.r p.val t:ℂ)‖ ∧ 1-z*(Odd.r p.val t:ℂ) ≠ 0 := by
  obtain ⟨ha,hb⟩ := Disk.small p ht
  have he := Wide.sep (mul_bound hz ⟨ha.1,ha.2.trans hb⟩)
  exact ⟨he.1,he.2.2⟩

theorem fac_bounds (p : OddPrime) (hz : ‖z‖ ≤ 5/2) (ht : 0 ≤ t) :
    ‖fac p z t‖ ≤ 6/p.val ∧ ‖fac p z t-fac p z 0‖ ≤ 36*t*log p.val/p.val := by
  obtain ⟨hr,hu⟩ := Disk.small p ht
  obtain ⟨h1,h1'⟩ := sep p hz ht
  obtain ⟨h2,h2'⟩ := sep p hz le_rfl
  have hp : (0:ℝ) < p.val := by linarith [p3 p]
  have he : Odd.r p.val 0 = 1/(p.val:ℝ) := by simp [Odd.r,exp_neg,exp_log hp]
  have hh : 1/(p.val:ℝ)-Odd.r p.val t ≤ t*log p.val/p.val := by
    rw [div_sub' hp.ne',div_le_div_iff_of_pos_right hp]
    linarith [(RegularEuler.size_r (p3 p) ht).2.2]
  constructor
  · rw [fac,norm_div,Complex.norm_of_nonneg hr.1]
    exact (div_le_div₀ (by positivity) hr.2 (by norm_num) h1).trans_eq (by ring)
  rw [fac,fac,show (Odd.r p.val t:ℂ)/(1-z*Odd.r p.val t)-(Odd.r p.val 0:ℂ)/(1-z*Odd.r p.val 0) =
    ((Odd.r p.val t:ℂ)-(Odd.r p.val 0:ℂ))/((1-z*Odd.r p.val t)*(1-z*Odd.r p.val 0)) by
      rw [div_sub_div _ _ h1' h2']; congr 1; ring,norm_div,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h3 := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
  have h4 : |Odd.r p.val t-Odd.r p.val 0| ≤ t*log p.val/p.val := by
    rw [he,abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub]; exact hh
  exact (div_le_div₀ ((abs_nonneg _).trans h4) h4 (by norm_num) h3).trans_eq (by ring)
end Farhi.Paper.Slope
end

/- CSlope -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Slope
open OddProof Wide
variable {z w : ℂ} {u x y s t r δ θ : ℝ}

theorem atom_deriv (p : OddPrime) (hz : ‖z‖ ≤ 5/2) (ht : 0 ≤ t) :
    HasDerivAt (fun t => Disk.atom p t z) (slopeT p z t) t := by
  have hr : HasDerivAt (Odd.r p.val) (Odd.r p.val t * (-log p.val)) t := by
    convert (((hasDerivAt_id' t).const_add 1).neg.mul_const (log p.val)).exp using 1
    simp only [Odd.r,Pi.neg_apply,neg_mul,one_mul]
  obtain ⟨h1,h2⟩ := Disk.small p ht
  have hd := single_deriv hz (show Odd.r p.val t ∈ Icc (0:ℝ) (1/3) from ⟨h1.1,h1.2.trans h2⟩)
  convert hd.scomp t hr using 1
  erw [Complex.real_smul]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,slopeT,fac,one_mul,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem c_bounds (p : OddPrime) (hz : ‖z‖ ≤ 5/2) (ht : 0 ≤ t) :
    ‖slopeT p z t‖ ≤ 324*square p ∧ ‖slopeT p z t-slopeT p z 0‖ ≤ 3888*t*square p := by
  have hp : (0:ℝ) < p.val := by linarith [p3 p]
  have hl := lp (p3 p)
  have hl' : 0 < log p.val := by linarith
  have hv : ‖-(z*(z-1)*(log p.val:ℂ))‖ ≤ 9*log p.val := by
    rw [norm_neg,norm_mul,Complex.norm_of_nonneg hl'.le,norm_mul]
    apply mul_le_mul_of_nonneg_right _ hl'.le
    have he : ‖z-1‖ ≤ 7/2 := by linarith [norm_sub_le z 1,show ‖(1:ℂ)‖ = 1 by simp]
    nlinarith [norm_nonneg (z-1)]
  have h0 : ‖(1:ℂ)‖ ≤ 5/2 := by norm_num
  obtain ⟨h1,h2⟩ := fac_bounds p h0 ht
  obtain ⟨h3,h4⟩ := fac_bounds p hz ht
  have h5 := (fac_bounds p h0 le_rfl).1
  unfold slopeT
  constructor
  · rw [norm_mul,norm_mul]
    apply (mul_le_mul hv (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) (by positivity)
      (by positivity)).trans
    unfold square
    field_simp
    nlinarith
  rw [← mul_sub,norm_mul,show fac p 1 t * fac p z t - fac p 1 0 * fac p z 0 =
    (fac p 1 t - fac p 1 0)*fac p z t+fac p 1 0*(fac p z t - fac p z 0) by ring]
  apply (mul_le_mul hv (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    (mul_le_mul h5 h4 (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ 9*log p.val)).trans
  unfold square
  exact le_of_eq (by ring)
end Farhi.Paper.Slope
end

/- CXi -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Slope
open OddProof Wide
variable {z w : ℂ} {u x y s t r δ θ : ℝ}

def disk := ball (0:ℂ) (5/2)

theorem in_disk (hz : z ∈ disk) : ‖z‖ ≤ 5/2 :=
  (by simpa [disk,mem_ball] using hz : ‖z‖ < 5/2).le

theorem Xi_diff : DifferentiableOn ℂ Xi disk := by
  apply DifferentiableOn.add (f := fun z : ℂ => z*κ) (by fun_prop)
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun p z => slopeT p z 0)
    (square_sum.mul_left 324)
  · intro p z hz
    have he := (sep p (in_disk hz) le_rfl).2
    unfold slopeT
    have hi : DifferentiableAt ℂ (fun z => fac p z 0) z := by
      unfold fac; fun_prop (disch := exact he)
    apply DifferentiableAt.differentiableWithinAt
    exact (by fun_prop : DifferentiableAt ℂ (fun z => -(z*(z-1)*(log p.val:ℂ))) z).mul
      (hi.const_mul (fac p 1 0))
  · exact isOpen_ball
  · exact fun p z hz => (c_bounds p (in_disk hz) le_rfl).1

theorem Xi_at_two : Xi 2 = (Xi2:ℂ) := by
  have he : RegularEuler.Xi 2 = Xi2 := RegularEuler.xi_two
  rw [← he,Xi,RegularEuler.Xi,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro p
  unfold slopeT RegularEuler.slopeT fac RegularEuler.fac
  push_cast
  rfl

theorem atom_error (p : OddPrime) (hz : ‖z‖ ≤ 5/2) (ht : 0 < t) :
    ‖Disk.atom p t z-Disk.atom p 0 z-(t:ℂ)*slopeT p z 0‖ ≤ 3888*t^2*square p := by
  let f := fun u : ℝ => Disk.atom p u z-(u:ℂ)*slopeT p z 0
  have hd (u) (hu : u ∈ Icc (0:ℝ) t) :
      HasDerivWithinAt f (slopeT p z u-slopeT p z 0) (Icc 0 t) u := by
    have h := (atom_deriv p hz hu.1).sub ((hasDerivAt_id' u).ofReal_comp.mul_const (slopeT p z 0))
    simp only [Complex.ofReal_one,one_mul] at h
    exact h.hasDerivWithinAt
  have hb (u) (hu : u ∈ Icc (0:ℝ) t) :
      ‖slopeT p z u-slopeT p z 0‖ ≤ 3888*t*square p := by
    exact (c_bounds p hz hu.1).2.trans (mul_le_mul_of_nonneg_right
      (by linarith [hu.2]) (by unfold square; positivity))
  have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  simp only [f,Complex.ofReal_zero,zero_mul,sub_zero,Real.norm_of_nonneg ht.le] at he
  rw [sub_right_comm]
  exact he.trans_eq (by ring)
end Farhi.Paper.Slope
end

/- CSum -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Slope
open OddProof Wide
variable {z w : ℂ} {u x y s t r δ θ : ℝ}

def d₁ := 3888*∑' p, square p
def d₂ := 5/2*RegularEuler.err+d₁
def d₃ := Wide.L^2+d₂
theorem d_pos : 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 < d₃ := by
  have he : 0 ≤ d₁ := mul_nonneg (by norm_num) (tsum_nonneg fun p => by unfold square; positivity)
  have h := RegularEuler.err_pos
  unfold d₃ d₂
  exact ⟨he,by positivity,by positivity⟩

theorem sum_error (hz : ‖z‖ ≤ 5/2) (ht : 0 < t) :
    ‖Disk.series z t-Disk.series z 0-(t:ℂ)*(∑' p, slopeT p z 0)‖ ≤ d₁*t^2 := by
  have h1 := Wide.series_sum ht.le hz
  have h2 := Wide.series_sum le_rfl hz
  have h3 : Summable (fun p => slopeT p z 0) :=
    (square_sum.mul_left 324).of_norm_bounded fun p => (c_bounds p hz le_rfl).1
  have hb := (square_sum.mul_left (3888*t^2)).of_nonneg_of_le
    (fun p => norm_nonneg (Disk.atom p t z-Disk.atom p 0 z-(t:ℂ)*slopeT p z 0))
    (fun p => atom_error p hz ht)
  unfold Disk.series d₁
  rw [← h1.tsum_sub h2,← tsum_mul_left,← (h1.sub h2).tsum_sub (h3.mul_left (t:ℂ))]
  apply (norm_tsum_le_tsum_norm hb).trans
  apply (hb.tsum_le_tsum (fun p => atom_error p hz ht) (square_sum.mul_left _)).trans
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

theorem log_error (hz : ‖z‖ ≤ 5/2) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖Disk.g z t-Disk.g z 0-(t:ℂ)*Xi z‖ ≤ d₂*t^2 := by
  have h0 : Normalizer.denom 0 = 1 := by norm_num [Normalizer.denom]
  have he : Disk.g z t-Disk.g z 0-(t:ℂ)*Xi z =
      z*((log (Normalizer.denom t)-κ*t:ℝ):ℂ)+
        (Disk.series z t-Disk.series z 0-(t:ℂ)*(∑' p, slopeT p z 0)) := by
    unfold Disk.g Xi
    rw [h0,log_one]
    push_cast; ring
  rw [he,d₂,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc (5/2:ℝ)]
  exact add_le_add (mul_le_mul hz (RegularEuler.denom_log ht) (abs_nonneg _) (by norm_num))
    (sum_error hz ht.1)
end Farhi.Paper.Slope
end

/- CTaylor -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Slope
open OddProof Wide
variable {z w : ℂ} {u x y s t r δ θ : ℝ}

def N (z : ℂ) (t : ℝ) := Complex.exp (Disk.g z t-Disk.g z 0)
def P (z : ℂ) := Disk.e z 0

theorem P_mul (z : ℂ) (t : ℝ) : P z*N z t = Disk.e z t := by
  rw [P,Disk.e,N,← Complex.exp_add,add_sub_cancel,Disk.e]

theorem analytic_N (ht : 0 ≤ t) : DifferentiableOn ℂ (fun z => N z t) disk := by
  have hg (s : ℝ) (hs : 0 ≤ s) : DifferentiableOn ℂ (fun z => Disk.g z s) disk :=
    (differentiableOn_id.mul_const _).add (Wide.series_diff hs)
  exact ((hg t ht).sub (hg 0 le_rfl)).cexp

theorem analytic_P : DifferentiableOn ℂ P disk :=
  ((differentiableOn_id.mul_const _).add (Wide.series_diff le_rfl)).cexp

theorem cont_N (hz : ‖z‖ ≤ 5/2) (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (N z) t := by
  have hd : 0 < Normalizer.denom t :=
    zero_lt_one.trans_le (Normalizer.denom_bounds (Ioo_subset_Ioc_self ht)).1
  have hg := (Normalizer.ddenom ht).continuousAt.log hd.ne'
  have hi := (Wide.series_cont hz).continuousAt (lt_mem_nhds ht.1)
  have hu : ContinuousAt (Disk.g z) t :=
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hg.sub continuousAt_const))).add hi
  exact (hu.sub continuousAt_const).cexp

theorem Taylor (hz : ‖z‖ ≤ 5/2) (ht : t ∈ Ioc (0:ℝ) 1) (hs : Wide.L*t ≤ 1) :
    ‖N z t-1-(t:ℂ)*Xi z‖ ≤ d₃*t^2 ∧ ‖N z t-1‖ ≤ 2*Wide.L*t ∧ ‖N z t‖ ≤ 3 := by
  have hg := (Wide.shift hz ht).2
  have hn := (Complex.norm_exp_sub_one_le (hg.trans hs)).trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
  have hu : ‖N z t-1‖ ≤ 2*Wide.L*t := by rw [mul_assoc]; exact hn
  refine ⟨?_,hu,by linarith [norm_sub_norm_le (N z t) 1, norm_one (α := ℂ)]⟩
  have hv := (Complex.norm_exp_sub_one_sub_id_le (hg.trans hs)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  have he := norm_sub_le (N z t-1-(Disk.g z t-Disk.g z 0))
    ((t:ℂ)*Xi z-(Disk.g z t-Disk.g z 0))
  rw [sub_sub_sub_cancel_right,norm_sub_rev ((t:ℂ)*Xi z)] at he
  apply he.trans
  rw [d₃,add_mul,← mul_pow]
  exact add_le_add hv (log_error hz ht)
end Farhi.Paper.Slope
end

#print axioms Farhi.Paper.Slope.sep
#print axioms Farhi.Paper.Slope.fac_bounds
#print axioms Farhi.Paper.Slope.atom_deriv
#print axioms Farhi.Paper.Slope.c_bounds
#print axioms Farhi.Paper.Slope.in_disk
#print axioms Farhi.Paper.Slope.Xi_diff
#print axioms Farhi.Paper.Slope.Xi_at_two
#print axioms Farhi.Paper.Slope.atom_error
#print axioms Farhi.Paper.Slope.d_pos
#print axioms Farhi.Paper.Slope.sum_error
#print axioms Farhi.Paper.Slope.log_error
#print axioms Farhi.Paper.Slope.P_mul
#print axioms Farhi.Paper.Slope.analytic_N
#print axioms Farhi.Paper.Slope.analytic_P
#print axioms Farhi.Paper.Slope.cont_N
#print axioms Farhi.Paper.Slope.Taylor
