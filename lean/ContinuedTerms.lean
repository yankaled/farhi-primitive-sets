import ComplexEuler

/- Definitions -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def d (z : ℂ) := (2-z)/2
def q (z : ℂ) := z*b/2
def T (τ β t : ℝ) := τ*Continued.T β t
def G (τ β : ℝ) (z : ℂ) (t : ℝ) := (T τ β t:ℂ)+Xi z
def Q (z : ℂ) (t : ℝ) := Disk.leading (z-2) t / linear z t
def J (τ β : ℝ) (z : ℂ) (t : ℝ) := Q z t*q z*G τ β z t
def Num (τ β : ℝ) (z : ℂ) (t : ℝ) := N z t * (1+((t*T τ β t:ℝ):ℂ))
def E (τ β : ℝ) (z : ℂ) (t : ℝ) :=
  Disk.leading z t*(Num τ β z t / Disk.divi z t - (1+(t:ℂ)*G τ β z t)/linear z t)

theorem linear_eq (z : ℂ) (t : ℝ) : linear z t = d z+q z*t := by
  unfold linear d q; push_cast; ring

theorem den0 (z : ℂ) : Disk.divi z 0 = d z := by
  simp [Disk.divi,Disk.dyad,d]; ring

theorem linear_ne (hz : z ∈ region) (ht : t ∈ Icc (0:ℝ) (1/2)) : linear z t ≠ 0 := by
  have hu : 0 < 1-b*t := by nlinarith [ht.1,ht.2,Binary.b_one]
  have hl : 1-b*t ≤ 1 := by nlinarith [ht.1,b_pos]
  intro he
  have h := (sub_eq_zero.mp he).symm
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [Complex.div_ofNat_im,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,sub_zero,
    Complex.one_re,Complex.one_im,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at hi hr
  rcases (Cauchy.slit_iff.mp hz).2 with h1|h1
  · nlinarith
  · exact mul_ne_zero h1 hu.ne' hi

theorem d_ne (hz : z ∈ region) : d z ≠ 0 := by rw [← den0]; exact no_zero hz le_rfl

theorem domain (hz : z ∈ region) : z ∈ disk := by simpa [disk,mem_ball] using hz.1

theorem q_bound (hz : z ∈ region) : ‖q z‖ ≤ 2 := by
  rw [q,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg b_pos.le]
  nlinarith [hz.1,norm_nonneg z,Binary.b_one]
end Farhi.Paper.Model
end

/- Sizes -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

open OddProof
def X := (5/2)*κ+324*∑' p, square p
def A (τ β : ℝ) := 1+|τ| *(2+|β|)+X
def B (τ β : ℝ) := 3*(1+A τ β)
def C (τ β : ℝ) := d₃+2*Wide.L*A τ β

theorem X_pos : 0 < X := by
  have : 0 ≤ ∑' p, square p := tsum_nonneg fun p => by unfold square; positivity
  have := Normalizer.kappa_pos
  unfold X
  positivity

theorem constants (τ β : ℝ) : 0 < A τ β ∧ 0 < B τ β ∧ 0 < C τ β := by
  have := X_pos
  have := Wide.L_pos
  have := d_pos.2.2
  unfold C B A
  exact ⟨by positivity,by positivity,by positivity⟩

theorem Xi_bound (hz : z ∈ region) : ‖Xi z‖ ≤ X := by
  have hs := (square_sum.mul_left (324:ℝ)).of_nonneg_of_le
    (fun p => norm_nonneg (slopeT p z 0)) (fun p => (c_bounds p hz.1.le le_rfl).1)
  rw [Xi,X]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg Normalizer.kappa_pos.le]
  apply add_le_add (mul_le_mul_of_nonneg_right hz.1.le Normalizer.kappa_pos.le)
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun p => (c_bounds p hz.1.le le_rfl).1) (square_sum.mul_left _))

theorem T_bounds (τ β : ℝ) (hp : 0 < t) (hl : log t ≤ -1) :
    |T τ β t| ≤ A τ β*(1-log t) ∧ t*|T τ β t| ≤ A τ β ∧
    |T τ β t| +X ≤ A τ β*(1-log t) := by
  have ha := X_pos
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,← one_div] at he
  have h1 := (le_div_iff₀ hp).mp (show 1-log t ≤ 1/t by linarith)
  have h2 : |T τ β t| +X ≤ A τ β*(1-log t) := by
    rw [T,abs_mul,A]
    nlinarith [mul_le_mul_of_nonneg_left (Continued.T_bound β hp hl) (abs_nonneg τ)]
  have h3 := (le_add_of_nonneg_right ha.le).trans h2
  exact ⟨h3,(mul_le_mul_of_nonneg_left h3 hp.le).trans
    (by nlinarith [(constants τ β).1]),h2⟩

theorem G_size (τ β : ℝ) (hz : z ∈ region) (hp : 0 < t) (hl : log t ≤ -1) :
    ‖G τ β z t‖ ≤ A τ β*(1-log t) := by
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add le_rfl (Xi_bound hz)).trans (T_bounds τ β hp hl).2.2
end Farhi.Paper.Model
end

/- NumerErr -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem num_bound (τ β : ℝ) (hz : z ∈ region) (ht : t ∈ Ioc (0:ℝ) 1)
    (hl : log t ≤ -1) (hs : Wide.L*t ≤ 1) :
    ‖Num τ β z t‖ ≤ B τ β ∧
    ‖Num τ β z t-(1+(t:ℂ)*G τ β z t)‖ ≤ C τ β*t^2*(1-log t) := by
  obtain ⟨h₁,h₂,h₃⟩ := Taylor hz.1.le ht hs
  obtain ⟨h₄,h₅,_⟩ := T_bounds τ β ht.1 hl
  have hp := ht.1
  constructor
  · rw [Num,B,norm_mul]
    apply mul_le_mul h₃ _ (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    linarith
  have he : Num τ β z t-(1+(t:ℂ)*G τ β z t) =
      N z t-1-(t:ℂ)*Xi z+(N z t-1)*((t*T τ β t:ℝ):ℂ) := by
    unfold Num G; push_cast; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  have hL := Wide.L_pos
  apply (add_le_add h₁ (mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₄ hp.le)
    (by positivity) (by positivity))).trans
  rw [C]
  linarith only [le_mul_of_one_le_right (mul_nonneg d_pos.2.2.le (sq_nonneg t))
    (show 1 ≤ 1-log t by linarith)]

theorem den_error (hz : z ∈ region) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖linear z t-Disk.divi z t‖ ≤ 2*t^2 := by
  have hp := ht.1
  have he := abs_exp_sub_one_sub_id_le (show |-(b*t)| ≤ 1 by
    rw [abs_neg,abs_of_pos (mul_pos b_pos hp)]
    exact mul_le_one₀ Binary.b_one hp.le ht.2)
  have hh : |exp (-(b*t))-1- -(b*t)| ≤ t^2 := he.trans (by
    rw [neg_sq]; exact pow_le_pow_left₀ (by have := b_pos; positivity)
      (mul_le_of_le_one_left hp.le Binary.b_one) 2)
  rw [show linear z t-Disk.divi z t = z/2*((exp (-(b*t))-1- -(b*t):ℝ):ℂ) by
    unfold linear Disk.divi Disk.dyad; push_cast; ring,norm_mul,norm_div,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (by linarith [hz.1]) hh (abs_nonneg _) (by norm_num)
end Farhi.Paper.Model
end

/- Joint -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem majorize (τ β : ℝ) (hz : z ∈ region) (ht : t ∈ Ioc (0:ℝ) (1/2))
    (hl : log t ≤ -1) (hs : Wide.L*t ≤ 1) :
    ‖E τ β z t‖ ≤ t^(2-z.re)*(
      B τ β*2*‖(Disk.divi z t)⁻¹‖*‖(linear z t)⁻¹‖ +
      C τ β*(1-log t)*‖(linear z t)⁻¹‖) := by
  have hp := ht.1
  have ha : t ∈ Ioc (0:ℝ) 1 := ⟨hp,by linarith [ht.2]⟩
  obtain ⟨h1,h2⟩ := num_bound τ β hz ha hl hs
  have h3 := den_error hz ha
  have hn := linear_ne hz (Ioc_subset_Icc_self ht)
  have hm := no_zero hz hp.le
  have he : Num τ β z t / Disk.divi z t - (1+(t:ℂ)*G τ β z t)/linear z t =
      Num τ β z t*(linear z t-Disk.divi z t)*(Disk.divi z t)⁻¹*(linear z t)⁻¹+
      (Num τ β z t-(1+(t:ℂ)*G τ β z t))*(linear z t)⁻¹ := by
    field_simp; ring
  rw [E,he,norm_mul,lead_norm z hp,show 2-z.re = -z.re+2 by ring,rpow_add hp,rpow_two]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ t^(-z.re))).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul]
  have hB := (constants τ β).2.1
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h3 (norm_nonneg _) hB.le) (norm_nonneg _)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (by positivity : 0 ≤ t^(-z.re))).trans
  exact le_of_eq (by ring)

theorem Q_norm (z : ℂ) (ht : 0 < t) :
    ‖Q z t‖ = t^(2-z.re)*‖(linear z t)⁻¹‖ := by
  rw [Q,div_eq_mul_inv,norm_mul,lead_norm _ ht,Complex.sub_re,Complex.re_ofNat,neg_sub]

theorem compact (hz : z ∈ region) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ closedBall z ε ⊆ region ∧
      ∀ w ∈ closedBall z ε, ∀ t ∈ Icc (0:ℝ) (1/2),
        ‖(Disk.divi w t)⁻¹‖ ≤ M ∧ ‖(linear w t)⁻¹‖ ≤ M := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (Cauchy.slit_open.mem_nhds hz)
  let S := closedBall z ε ×ˢ Icc (0:ℝ) (1/2)
  have hm : ContinuousOn (fun p : ℂ × ℝ => (Disk.divi p.1 p.2)⁻¹) S :=
    (show ContinuousOn (fun p : ℂ × ℝ => Disk.divi p.1 p.2) S by unfold Disk.divi Disk.dyad; fun_prop).inv₀
      fun _ h => no_zero (hsub h.1) h.2.1
  have hn : ContinuousOn (fun p : ℂ × ℝ => (linear p.1 p.2)⁻¹) S :=
    (show ContinuousOn (fun p : ℂ × ℝ => linear p.1 p.2) S by unfold linear; fun_prop).inv₀
      fun _ h => linear_ne (hsub h.1) h.2
  have hc : IsCompact S := (isCompact_closedBall z ε).prod isCompact_Icc
  obtain ⟨c,hc⟩ := hc.exists_bound_of_continuousOn hm
  obtain ⟨d,hd⟩ := ((isCompact_closedBall z ε).prod isCompact_Icc).exists_bound_of_continuousOn hn
  refine ⟨ε,1+|c|+|d|,hε,by positivity,hsub,fun w hw t ht => ?_⟩
  exact ⟨(hc (w,t) ⟨hw,ht⟩).trans (by linarith [le_abs_self c,abs_nonneg d]),
    (hd (w,t) ⟨hw,ht⟩).trans (by linarith [le_abs_self d,abs_nonneg c])⟩
end Farhi.Paper.Model
end

/- Common -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def maj (t : ℝ) := t^(-(1/2:ℝ))*(1-log t)

theorem maj_int (hd : cutoff δ) : IntegrableOn maj (Ioc 0 δ) := by
  have hi := Disk.major_int 0 (by norm_num : (3/2:ℝ)<2) hd.1
  have hc := (Disk.const_pos 0 (by norm_num : (3/2:ℝ)<2)).2
  apply IntegrableOn.congr_fun (hi.div_const (Disk.constG 0 (3/2))) _ measurableSet_Ioc
  intro t _
  simp only [Disk.majorant,maj,show (1:ℝ)-3/2 = -(1/2) by norm_num]
  field_simp

theorem bound_all (τ β : ℝ) (hz : z ∈ region) (ht : t ∈ Ioc (0:ℝ) (1/2))
    (hl : log t ≤ -1) (hs : Wide.L*t ≤ 1)
    {M : ℝ} (hm : 0 < M) (h : ‖(Disk.divi z t)⁻¹‖ ≤ M ∧ ‖(linear z t)⁻¹‖ ≤ M) :
    ‖Q z t‖ ≤ M*maj t ∧
    ‖J τ β z t‖ ≤ (M*2*A τ β)*maj t ∧
    ‖E τ β z t‖ ≤ (B τ β*2*M*M+C τ β*M)*maj t := by
  have hp := ht.1
  have hx := rpow_le_rpow_of_exponent_ge hp (show t ≤ 1 by linarith [ht.2])
    (show -(1/2:ℝ) ≤ 2-z.re by linarith [hz.1,Complex.re_le_norm z])
  have hu := mul_le_mul hx h.2 (norm_nonneg _) (by positivity)
  rw [← Q_norm _ hp] at hu
  have hh : 1 ≤ 1-log t := by linarith
  have hh' : 0 < 1-log t := by linarith
  obtain ⟨hA,hB,hC⟩ := constants τ β
  refine ⟨hu.trans ?_,?_,?_⟩
  · rw [maj,← mul_assoc,mul_comm M]
    exact le_mul_of_one_le_right (by positivity) hh
  · rw [J,norm_mul,norm_mul]
    apply (mul_le_mul (mul_le_mul hu (q_bound hz) (norm_nonneg _) (by positivity))
      (G_size τ β hz hp hl) (norm_nonneg _) (by positivity)).trans
    unfold maj; exact le_of_eq (by ring)
  · apply (majorize τ β hz ht hl hs).trans
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ B τ β*2)) h.2
      (norm_nonneg _) (by positivity)
    have hc := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ C τ β*(1-log t))
    have hd := le_mul_of_one_le_right (show 0 ≤ B τ β*2*M*M by positivity) hh
    apply (mul_le_mul hx (add_le_add (hb.trans hd) hc) (by positivity) (by positivity)).trans
    unfold maj; exact le_of_eq (by ring)
end Farhi.Paper.Model
end

/- Continuity -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem joint_cont (τ β : ℝ) (hz : z ∈ region) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : t ≤ 1/2) (hl : log t ≤ -1) :
    ContinuousAt (Q z) t ∧ ContinuousAt (J τ β z) t ∧ ContinuousAt (E τ β z) t := by
  have hp := ht.1
  have he : 0 < Odd.H t := by unfold Odd.H; linarith
  have hh : ContinuousAt Odd.H t := by unfold Odd.H; fun_prop (disch := positivity)
  have hT : ContinuousAt (T τ β) t := by
    unfold T Continued.T
    have := hh.log he.ne'
    fun_prop
  have hn := cont_N hz.1.le ht
  have hl' := linear_ne hz ⟨hp.le,hu⟩
  have hD := no_zero hz hp.le
  have hx : ContinuousAt (linear z) t := by unfold linear; fun_prop
  have hv : ContinuousAt (Disk.divi z) t := by unfold Disk.divi Disk.dyad; fun_prop
  have hQ : ContinuousAt (Q z) t := by unfold Q Disk.leading; fun_prop (disch := exact hl')
  refine ⟨hQ,?_,?_⟩
  · unfold J G; fun_prop
  · unfold E Disk.leading Num G
    fun_prop (disch := first | exact hl' | exact hD)

theorem joint_diff (τ β : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    DifferentiableOn ℂ (fun z => Q z t) region ∧
    DifferentiableOn ℂ (fun z => J τ β z t) region ∧
    DifferentiableOn ℂ (fun z => E τ β z t) region := by
  have hN := (analytic_N ht.1).mono (show region ⊆ disk from fun _ h => domain h)
  have hg : DifferentiableOn ℂ (fun z => G τ β z t) region :=
    differentiableOn_const _ |>.add (Xi_diff.mono fun _ h => domain h)
  have hd : DifferentiableOn ℂ (fun z => Disk.divi z t) region := by unfold Disk.divi; fun_prop
  have hl : DifferentiableOn ℂ (fun z => linear z t) region := by unfold linear; fun_prop
  have hQ : DifferentiableOn ℂ (fun z => Q z t) region :=
    (by unfold Disk.leading; fun_prop : DifferentiableOn ℂ (fun z => Disk.leading (z-2) t) region).div hl
      (fun _ hz => linear_ne hz ht)
  refine ⟨hQ,?_,?_⟩
  · exact (hQ.mul (by unfold q; fun_prop : DifferentiableOn ℂ q region)).mul hg
  · have hi := (hN.mul_const (1+((t*T τ β t:ℝ):ℂ))).div hd (fun _ hz => no_zero hz ht.1)
    have hj := ((differentiableOn_const (1:ℂ)).add (hg.const_mul (t:ℂ))).div hl
      (fun _ hz => linear_ne hz ht)
    exact (by unfold Disk.leading; fun_prop : DifferentiableOn ℂ (fun z => Disk.leading z t) region).mul
      (hi.sub hj)
end Farhi.Paper.Model
end

/- Triple -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def Holo (δ : ℝ) (f : ℂ → ℝ → ℂ) :=
  DifferentiableOn ℂ (fun z => ∫ t in Ioc (0:ℝ) δ, f z t) region ∧
    ∀ z ∈ region, IntegrableOn (f z) (Ioc 0 δ)

theorem triple (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Holo δ Q ∧ Holo δ (J τ β) ∧ Holo δ (E τ β) := by
  have hc (z) (hz : z ∈ region) (t) (ht : t ∈ Ioc (0:ℝ) δ) :=
    joint_cont τ β hz (Disk.conditions hd.1 ht).1 (ht.2.trans hu.le) (Disk.conditions hd.1 ht).2.1
  have hf (t) (ht : t ∈ Ioc (0:ℝ) δ) := joint_diff τ β (show t ∈ Icc (0:ℝ) (1/2) from
    ⟨ht.1.le,ht.2.trans hu.le⟩)
  have hh (z) (hz : z ∈ region) :
      ∃ ε M : ℝ, 0 < ε ∧ closedBall z ε ⊆ region ∧
      ∀ w ∈ closedBall z ε, ∀ t ∈ Ioc (0:ℝ) δ, ‖Q w t‖ ≤ M*maj t ∧
        ‖J τ β w t‖ ≤ (M*2*A τ β)*maj t ∧
        ‖E τ β w t‖ ≤ (B τ β*2*M*M+C τ β*M)*maj t := by
    obtain ⟨ε,M,hε,hM,hsub,hb⟩ := compact hz
    refine ⟨ε,M,hε,hsub,fun w hw t ht => ?_⟩
    exact bound_all τ β (hsub hw) ⟨ht.1,ht.2.trans hu.le⟩ (Disk.conditions hd.1 ht).2.1
      ((mul_le_mul_of_nonneg_left ht.2 Wide.L_pos.le).trans hd.2) hM
      (hb w hw t ⟨ht.1.le,ht.2.trans hu.le⟩)
  refine ⟨under Cauchy.slit_open measurableSet_Ioc Q
    (fun z hz t ht => (hc z hz t ht).1.continuousWithinAt) (fun t ht => (hf t ht).1) ?_,
    under Cauchy.slit_open measurableSet_Ioc (J τ β)
    (fun z hz t ht => (hc z hz t ht).2.1.continuousWithinAt) (fun t ht => (hf t ht).2.1) ?_,
    under Cauchy.slit_open measurableSet_Ioc (E τ β)
    (fun z hz t ht => (hc z hz t ht).2.2.continuousWithinAt) (fun t ht => (hf t ht).2.2) ?_⟩
  all_goals
    intro z hz
    obtain ⟨ε,M,hε,hsub,hb⟩ := hh z hz
  · exact ⟨ε,_,hε,hsub,(maj_int hd).const_mul M,fun w hw t ht => (hb w hw t ht).1⟩
  · exact ⟨ε,_,hε,hsub,(maj_int hd).const_mul (M*2*A τ β),fun w hw t ht => (hb w hw t ht).2.1⟩
  · exact ⟨ε,_,hε,hsub,(maj_int hd).const_mul (B τ β*2*M*M+C τ β*M),
      fun w hw t ht => (hb w hw t ht).2.2⟩
end Farhi.Paper.Model
end

#print axioms Farhi.Paper.Model.linear_eq
#print axioms Farhi.Paper.Model.den0
#print axioms Farhi.Paper.Model.linear_ne
#print axioms Farhi.Paper.Model.d_ne
#print axioms Farhi.Paper.Model.domain
#print axioms Farhi.Paper.Model.q_bound
#print axioms Farhi.Paper.Model.X_pos
#print axioms Farhi.Paper.Model.constants
#print axioms Farhi.Paper.Model.Xi_bound
#print axioms Farhi.Paper.Model.T_bounds
#print axioms Farhi.Paper.Model.G_size
#print axioms Farhi.Paper.Model.num_bound
#print axioms Farhi.Paper.Model.den_error
#print axioms Farhi.Paper.Model.majorize
#print axioms Farhi.Paper.Model.Q_norm
#print axioms Farhi.Paper.Model.compact
#print axioms Farhi.Paper.Model.maj_int
#print axioms Farhi.Paper.Model.bound_all
#print axioms Farhi.Paper.Model.joint_cont
#print axioms Farhi.Paper.Model.joint_diff
#print axioms Farhi.Paper.Model.triple
