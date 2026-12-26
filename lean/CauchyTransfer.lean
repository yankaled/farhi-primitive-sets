import ContourPrimitives

/- Outer -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def circle (r θ : ℝ) := -polar r θ
def line (δ θ : ℝ) := 2-polar δ θ

theorem circle_mem (hr : 0 < r) (hr' : r < ρ) (ht : θ ∈ Ioo (-π) π) :
    circle r θ ∈ slit ρ ∧ -circle r θ ∈ Complex.slitPlane := by
  have he := slit_polar hr ht
  refine ⟨?_,by simpa [circle]⟩
  rw [slit_iff,circle,norm_neg,polar_norm hr.le]
  refine ⟨hr',?_⟩
  rw [Complex.neg_re,Complex.neg_im]
  rcases he with h|h
  · left; linarith
  · exact Or.inr (neg_ne_zero.mpr h)

theorem line_sign (hd : 0 < δ) :
    (line δ angle).im < 0 ∧ 0 < (line δ (-angle)).im := by
  have hs := sin_pos_of_pos_of_lt_pi angle_pos (by unfold angle; linarith [pi_pos])
  simp only [line,polar,Complex.sub_im,Complex.mul_im,Complex.im_ofNat,Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im,Complex.ofReal_im,zero_mul,add_zero,sin_neg]
  constructor <;> nlinarith

theorem line_radius (hd : 0 < δ) (hs : 2+δ < ρ) :
    2 < ‖line δ angle‖ ∧ ‖line δ angle‖ < ρ ∧ ‖line δ (-angle)‖ = ‖line δ angle‖ := by
  have ha := ray_modulus hd.le (Or.inl (rfl : angle = angle))
  have hb := norm_sub_le (2:ℂ) (polar δ angle)
  rw [Complex.norm_ofNat,polar_norm hd.le] at hb
  unfold line
  refine ⟨by linarith,by linarith,?_⟩
  rw [Complex.norm_def,Complex.norm_def,Complex.normSq_apply,Complex.normSq_apply]
  simp only [polar,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.im_ofNat,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  ring_nf

theorem circle_end {u : ℂ} (hu : u.im ≠ 0) (he : ‖u‖ = r) :
    (-u).arg ∈ Ioo (-π) π ∧ circle r (-u).arg = u := by
  refine ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa))⟩,?_⟩
  rw [circle,polar,← he,← norm_neg u,Complex.norm_mul_exp_arg_mul_I,neg_neg]
end Farhi.Paper.Cauchy
end

/- Circle -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

theorem circle_estimate (hf : DifferentiableOn ℂ f (slit ρ))
    (hr : 0 < r) (hr' : r < ρ) {α β : ℝ} (ha : α ∈ Ioo (-π) π) (hb : β ∈ Ioo (-π) π) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ g : ℂ → ℂ, captures f k ρ g →
      ‖outside f g k (circle r β)-outside f g k (circle r α)‖ ≤ B*(2/r)^k := by
  have he : uIcc α β ⊆ Ioo (-π) π := (ordConnected_Ioo.uIcc_subset ha hb)
  have hm : MapsTo (circle r) (uIcc α β) (slit ρ) := fun _ ht => (circle_mem hr hr' (he ht)).1
  have hc : Continuous (circle r) := by unfold circle polar; fun_prop
  obtain ⟨A,hA⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hf.continuousOn.comp hc.continuousOn hm)
  have hn : 0 ≤ A := (norm_nonneg _).trans (hA α left_mem_uIcc)
  refine ⟨A*‖β-α‖,by positivity,?_⟩
  intro k g hg
  let v := fun θ => scaled f k (circle r θ)*(-(Complex.I*polar r θ))
  have hd (θ) (ht : θ ∈ uIcc α β) :
      HasDerivWithinAt (fun t => outside f g k (circle r t)) (v θ) (uIcc α β) θ := by
    obtain ⟨hz,hz'⟩ := circle_mem hr hr' (he ht)
    exact ((outer_deriv hg hz hz').comp θ (polar_deriv r θ).neg).hasDerivWithinAt
  have hv (θ) (ht : θ ∈ uIcc α β) : ‖v θ‖ ≤ A*(2/r)^k := by
    have hu : ‖f (circle r θ)‖ ≤ A := hA θ ht
    unfold v scaled
    rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,norm_pow,norm_neg,norm_mul,
      Complex.norm_I,one_mul,polar_norm hr.le,show ‖circle r θ‖ = r by rw [circle,norm_neg,polar_norm hr.le]]
    refine le_trans (b := ‖f (circle r θ)‖*(2/r)^k) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [div_pow,pow_succ]
    field_simp
  have hh := (convex_uIcc α β).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv left_mem_uIcc right_mem_uIcc
  rw [mul_right_comm A]
  exact hh
end Farhi.Paper.Cauchy
end

/- CauchyEstimate -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

theorem outer_estimate (hf : DifferentiableOn ℂ f (slit ρ)) (hd : 0 < δ) (hs : 2+δ < ρ) :
    ∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, ∀ g : ℂ → ℂ, captures f k ρ g →
      ‖outside f g k (line δ angle)-outside f g k (line δ (-angle))‖ ≤ B*q^k := by
  obtain ⟨h1,h2,h3⟩ := line_radius hd hs
  have hp : 0 < ‖line δ angle‖ := by linarith
  obtain ⟨hl,hu⟩ := line_sign hd
  obtain ⟨ha,ha'⟩ := circle_end hu.ne' h3
  obtain ⟨hb,hb'⟩ := circle_end hl.ne rfl
  obtain ⟨B,hB,he⟩ := circle_estimate hf hp h2 ha hb
  refine ⟨B,2/‖line δ angle‖,hB,by positivity,(div_lt_one hp).mpr h1,fun k g hg => ?_⟩
  simpa only [ha',hb'] using he k g hg

theorem cauchy_estimate (hf : DifferentiableOn ℂ f (slit ρ)) (hd : 0 < δ) (hd' : δ < 1)
    (hs : 2+δ < ρ) :
    ∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧ ∀ᶠ k : ℕ in atTop,
      ‖(2:ℂ)^k*coeff f k‖ ≤ B*q^k + ‖ray (atTwo f) δ angle k‖ +
        ‖ray (atTwo f) δ (-angle) k‖ + ‖arc (atTwo f) k‖ := by
  obtain ⟨B,q,hB,hq,hq',ho⟩ := outer_estimate hf hd hs
  have ht : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨B,q,hB,hq,hq',?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with k hk hk'
  obtain ⟨g,hg⟩ := residue_primitive (by linarith : 0 < ρ) hf k
  have hO := ho k g hg
  have hI := inner_estimate hf hg hd' hs (by positivity) (le_of_lt hk)
  obtain ⟨hl,hu⟩ := line_sign hd
  have he := jump f g k hl hu
  have hN := norm_sub_le (outside f g k (line δ angle)-outside f g k (line δ (-angle)))
    (inside f g k (line δ angle)-inside f g k (line δ (-angle)))
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,
    Complex.norm_of_nonneg pi_pos.le,mul_one] at hN
  have hj : 1 ≤ 2*π := by
    have h := sin_le (show 0 ≤ π/2 by positivity)
    rw [sin_pi_div_two] at h
    linarith
  have hn := le_mul_of_one_le_left (norm_nonneg ((2:ℂ)^k*coeff f k)) hj
  unfold onPath at hI
  unfold line at hN hO
  linarith only [hO,hI,hN,hn]
end Farhi.Paper.Cauchy
end

/- IdentifyCoeff -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def expansion (F : ℂ → ℂ) (u : ℕ → ℂ) := ∀ x ∈ Ioo (0:ℝ) 1,
    HasSum (fun n => u n*(x:ℂ)^n) (F x)

theorem first {f : ℕ → ℂ} {F : ℂ → ℂ} (h : expansion F f) (hf : ContinuousAt F 0) :
    f 0 = F 0 := by
  have hs := (h (1/2) (by norm_num)).summable
  obtain ⟨C,hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  let g := fun x : ℝ => ∑' n, f n*(x:ℂ)^n
  have hg : ContinuousOn g (Icc 0 (1/4)) := by
    have hi : Summable (fun n : ℕ => C*((1:ℝ)/2)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
    apply continuousOn_tsum (f := fun n (x : ℝ) => f n*(x:ℂ)^n) _ hi
    · intro n x hx
      have hb : ‖f n*((↑((1:ℝ)/2)):ℂ)^n‖ ≤ C := hC (mem_range_self n)
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hb
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
      apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((1:ℝ)/2)^n))
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 (by linarith [hx.2]) n) (norm_nonneg _)
    · intro n; fun_prop
  have hv : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
    apply (hg 0 (by norm_num)).mono_of_mem_nhdsWithin
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1/4,by norm_num,Ioo_subset_Icc_self⟩
  have he : g =ᶠ[𝓝[>] 0] fun x => F (x:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hy
    exact (h _ ⟨hx,hy⟩).tsum_eq
  have ht : Tendsto (fun x : ℝ => F (x:ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
    apply hf.tendsto.comp
    exact_mod_cast (show Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 (0:ℂ)) by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto)
  have h0 := tendsto_nhds_unique hv (ht.congr' he.symm)
  have hh : g 0 = f 0 := by
    unfold g
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  exact hh.symm.trans h0

theorem coefficients {u : ℕ → ℂ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (slit ρ))
    (h : expansion f u) (k : ℕ) : coeff f k = u k := by
  have hn := slit_open.mem_nhds (slit_zero hρ)
  induction k generalizing f u with
  | zero => exact (first h (hf.differentiableAt hn).continuousAt).symm
  | succ k ih =>
    rw [coeff]
    apply ih (u := fun n => u (n+1)) ((Complex.differentiableOn_dslope hn).mpr hf)
    intro x hx
    have hi := (hasSum_nat_add_iff' 1).mpr (h x hx)
    have hv : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have hh := hi.mul_right (x:ℂ)⁻¹
    simp only [Finset.sum_range_one,first h (hf.differentiableAt hn).continuousAt,pow_zero,mul_one] at hh
    rw [dslope_zero _ hv,div_eq_mul_inv]
    apply hh.congr_fun
    intro n
    rw [pow_succ]
    field_simp
end Farhi.Paper.Cauchy
end

/- Deform -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

open Farhi.Paper.Layers

/-- Local expansion at zero, continuation through the circle off the cut and
the sector bound. No coefficient estimate or contour inequality is assumed. -/
def Continuation (a : ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ (f : ℂ → ℂ) (ρ δ M : ℝ), 0 < δ ∧ log δ ≤ -1 ∧ 2+δ < ρ ∧ 0 ≤ M ∧
    DifferentiableOn ℂ f (slit ρ) ∧ expansion f (fun k => (a k:ℂ)/2^k) ∧
    Sector (atTwo f) t δ M

theorem deform {u : ℕ → ℝ} (h : Continuation u t) : Deformation u t := by
  obtain ⟨f,ρ,δ,M,hd,hd',hs,hm,hf,he,hS⟩ := h
  have h1 := (log_neg_iff hd).mp (by linarith : log δ < 0)
  obtain ⟨B,q,hB,hq,hq',hc⟩ := cauchy_estimate hf hd h1 hs
  refine ⟨atTwo f,δ,M,B,q,hd,hd',hm,hB,hq,hq',hS,?_⟩
  filter_upwards [hc] with k hk
  rw [coefficients (by linarith : 0 < ρ) hf he k,mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0)),
    Complex.norm_real,Real.norm_eq_abs] at hk
  exact hk

theorem theorem14 (h : 0 < δ) (hδ : log δ ≤ -1)
    (hp : Continuation (fun k => truncatedPlain δ k - jetPlain (deriv P 2 / P2) k) 0)
    (hw : ∀ C, Continuation (fun k => truncatedWeight δ C k - jetWeight C k) 1)
    (hv : Continuation (auxiliary δ) 0) : Theorem14 :=
  Transfer.theorem14 h hδ (deform hp) (fun C => deform (hw C)) (deform hv)
end Farhi.Paper.Cauchy
end

#print axioms Farhi.Paper.Cauchy.circle_mem
#print axioms Farhi.Paper.Cauchy.line_sign
#print axioms Farhi.Paper.Cauchy.line_radius
#print axioms Farhi.Paper.Cauchy.circle_end
#print axioms Farhi.Paper.Cauchy.circle_estimate
#print axioms Farhi.Paper.Cauchy.outer_estimate
#print axioms Farhi.Paper.Cauchy.cauchy_estimate
#print axioms Farhi.Paper.Cauchy.first
#print axioms Farhi.Paper.Cauchy.coefficients
#print axioms Farhi.Paper.Cauchy.deform
#print axioms Farhi.Paper.Cauchy.theorem14
