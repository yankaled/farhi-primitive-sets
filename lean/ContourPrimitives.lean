import NextThreshold

/- Slit -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def slit (ρ : ℝ) := {z : ℂ | ‖z‖ < ρ ∧ 2-z ∈ Complex.slitPlane}

theorem slit_iff : z ∈ slit ρ ↔ ‖z‖ < ρ ∧ (z.re < 2 ∨ z.im ≠ 0) := by
  simp [slit,Complex.slitPlane,sub_pos]

theorem slit_open : IsOpen (slit ρ) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (Complex.isOpen_slitPlane.preimage (show Continuous (fun z : ℂ => 2-z) by fun_prop))

theorem slit_zero (hρ : 0 < ρ) : 0 ∈ slit ρ := by simp [slit_iff,hρ]

theorem radial (hz : z ∈ slit ρ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*z ∈ slit ρ := by
  rw [slit_iff] at hz ⊢
  refine ⟨?_,?_⟩
  · rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.1
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,add_zero]
    rcases ht.1.eq_or_lt with h|h
    · left; rw [← h]; norm_num
    rcases hz.2 with hh|hh
    · left; nlinarith [ht.2]
    · exact Or.inr (mul_ne_zero h.ne' hh)

def radialD (f : ℂ → ℂ) (w : ℂ) (t : ℝ) :=
  f ((t:ℂ)*w)+w*(deriv f ((t:ℂ)*w)*(t:ℂ))

theorem radial_cont (hf : DifferentiableOn ℂ f (slit ρ)) :
    ContinuousOn (fun p : ℂ × ℝ => radialD f p.1 p.2) (slit ρ ×ˢ Icc (0:ℝ) 1) := by
  intro p hp
  have hh := slit_open.mem_nhds (radial hp.1 hp.2)
  have h1 := (hf.differentiableAt hh).continuousAt
  have h2 := ((hf.deriv slit_open).differentiableAt hh).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold radialD
  have he : ContinuousAt (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) p := by fun_prop
  have h3 : ContinuousAt (fun p : ℂ × ℝ => f ((p.2:ℂ)*p.1)) p := by
    exact ContinuousAt.comp (f := fun p : ℂ × ℝ => (p.2:ℂ)*p.1) h1 he
  have h4 : ContinuousAt (fun p : ℂ × ℝ => deriv f ((p.2:ℂ)*p.1)) p := by
    exact ContinuousAt.comp (f := fun p : ℂ × ℝ => (p.2:ℂ)*p.1) h2 he
  exact h3.add (continuousAt_fst.mul (h4.mul (show ContinuousAt (fun p : ℂ × ℝ => (p.2:ℂ)) p by fun_prop)))
end Farhi.Paper.Cauchy
end

/- Radial -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def prim (f : ℂ → ℂ) (z : ℂ) := ∫ t in Ioc (0:ℝ) 1, z*f ((t:ℂ)*z)

theorem radial_slice (hf : DifferentiableOn ℂ f (slit ρ)) (hz : z ∈ slit ρ) :
    ContinuousOn (radialD f z) (Icc (0:ℝ) 1) :=
  (radial_cont hf).comp (show ContinuousOn (fun t : ℝ => (z,t)) (Icc (0:ℝ) 1) by fun_prop)
    (fun _ ht => ⟨hz,ht⟩)

theorem radial_value (hf : DifferentiableOn ℂ f (slit ρ)) (hz : z ∈ slit ρ) :
    (∫ t in Ioc (0:ℝ) 1, radialD f z t) = f z := by
  have hi : IntervalIntegrable (radialD f z) volume 0 1 :=
    (show ContinuousOn (radialD f z) (uIcc 0 1) by
      rw [uIcc_of_le zero_le_one]; exact radial_slice hf hz).intervalIntegrable
  rw [← intervalIntegral.integral_of_le zero_le_one,
    show f z = ((1:ℝ):ℂ)*f (((1:ℝ):ℂ)*z)-((0:ℝ):ℂ)*f (((0:ℝ):ℂ)*z) by simp]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (t:ℂ)*f ((t:ℂ)*z)) _ hi
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hd := (hf.differentiableAt (slit_open.mem_nhds (radial hz ht))).hasDerivAt
  have he := hasDerivAt_id' (t:ℂ)
  convert (he.mul (hd.comp (t:ℂ) (he.mul_const z))).comp_ofReal using 1
  simp only [radialD,Function.comp_apply]
  ring

theorem radial_int (hf : DifferentiableOn ℂ f (slit ρ)) (hz : z ∈ slit ρ) :
    IntegrableOn (fun t : ℝ => z*f ((t:ℂ)*z)) (Ioc (0:ℝ) 1) := by
  apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
  apply continuousOn_const.mul
  exact hf.continuousOn.comp (show ContinuousOn (fun t : ℝ => (t:ℂ)*z) _ by fun_prop)
    (fun _ ht => radial hz ht)
end Farhi.Paper.Cauchy
end

/- RadialDeriv -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

theorem has_prim (hf : DifferentiableOn ℂ f (slit ρ)) (hz : z ∈ slit ρ) :
    HasDerivAt (prim f) (f z) z := by
  obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp (slit_open.mem_nhds hz)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z ε).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    ((radial_cont hf).mono (prod_mono hs Subset.rfl))
  have hg : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun t : ℝ => w*f ((t:ℂ)*w))
      (volume.restrict (Ioc (0:ℝ) 1)) := by
    filter_upwards [slit_open.mem_nhds hz] with w hw
    exact (radial_int hf hw).aestronglyMeasurable
  have hbound : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (0:ℝ) 1), ∀ w ∈ closedBall z ε, ‖radialD f w t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    exact hC (w,t) ⟨hw,ht.1.le,ht.2⟩
  have hdiff : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (0:ℝ) 1), ∀ w ∈ closedBall z ε,
      HasDerivAt (fun v => v*f ((t:ℂ)*v)) (radialD f w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    have hd := (hf.differentiableAt (slit_open.mem_nhds
      (radial (hs hw) (Ioc_subset_Icc_self ht)))).hasDerivAt
    have he := hasDerivAt_id' w
    convert he.mul (hd.comp w (he.const_mul (t:ℂ))) using 1
    simp [radialD]
  have hm := ((radial_slice hf hz).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (closedBall_mem_nhds z hε) hg
    (radial_int hf hz) hm.aestronglyMeasurable hbound (integrableOn_const (by simp) (C := C)) hdiff
  exact (radial_value hf hz) ▸ hi.2
end Farhi.Paper.Cauchy
end

/- Residue -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def coeff (f : ℂ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | k+1 => coeff (dslope f 0) k

theorem dslope_zero (f : ℂ → ℂ) (hz : z ≠ 0) :
    dslope f 0 z = (f z-f 0)/z := by
  rw [dslope_of_ne f hz,slope_def_field,sub_zero]

theorem primitive_term (k : ℕ) (c : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (-c/((k:ℂ)+1))*(w^(k+1))⁻¹)
      (c/z^(k+2)) z := by
  have hp : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have h := (hasDerivAt_id' z).pow (k+1)
  convert (h.inv (by simpa using pow_ne_zero (k+1) hz)).const_mul (-c/((k:ℂ)+1)) using 1
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
  rw [pow_succ z (k+1),pow_succ z k]
  field_simp

theorem residue_primitive (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (slit ρ)) (k : ℕ) :
    ∃ G : ℂ → ℂ, ∀ z ∈ slit ρ, z ≠ 0 →
      HasDerivAt G (f z/z^(k+1)-coeff f k/z) z := by
  have hd := (Complex.differentiableOn_dslope (slit_open.mem_nhds (slit_zero hρ))).mpr hf
  induction k generalizing f with
  | zero =>
    refine ⟨prim (dslope f 0),fun z hz hn => ?_⟩
    have he := has_prim hd hz
    rw [dslope_zero _ hn,sub_div] at he
    simpa [coeff] using he
  | succ k ih =>
    obtain ⟨G,hg⟩ := ih hd ((Complex.differentiableOn_dslope
      (slit_open.mem_nhds (slit_zero hρ))).mpr hd)
    refine ⟨fun z => G z+(-f 0/((k:ℂ)+1))*(z^(k+1))⁻¹,fun z hz hn => ?_⟩
    convert (hg z hz hn).add (primitive_term k (f 0) hn) using 1
    rw [coeff,dslope_zero _ hn,pow_succ z (k+1)]
    field_simp
    ring
end Farhi.Paper.Cauchy
end

/- Branches -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def scaled (f : ℂ → ℂ) (k : ℕ) (z : ℂ) := (2:ℂ)^k*f z/z^(k+1)
def captures (f : ℂ → ℂ) (k : ℕ) (ρ : ℝ) (G : ℂ → ℂ) :=
  ∀ z ∈ slit ρ, z ≠ 0 → HasDerivAt G (f z/z^(k+1)-coeff f k/z) z

def inside (f G : ℂ → ℂ) (k : ℕ) (z : ℂ) := (2:ℂ)^k*(G z+coeff f k*Complex.log z)
def outside (f G : ℂ → ℂ) (k : ℕ) (z : ℂ) := (2:ℂ)^k*(G z+coeff f k*Complex.log (-z))

theorem inner_deriv (hg : captures f k ρ g) (hz : z ∈ slit ρ) (hs : z ∈ Complex.slitPlane) :
    HasDerivAt (inside f g k) (scaled f k z) z := by
  have h := hg z hz (Complex.slitPlane_ne_zero hs)
  convert (h.add ((Complex.hasDerivAt_log hs).const_mul (coeff f k))).const_mul ((2:ℂ)^k) using 1
  unfold scaled
  ring

theorem outer_deriv (hg : captures f k ρ g) (hz : z ∈ slit ρ) (hs : -z ∈ Complex.slitPlane) :
    HasDerivAt (outside f g k) (scaled f k z) z := by
  have h := hg z hz (neg_ne_zero.mp (Complex.slitPlane_ne_zero hs))
  have hh := (Complex.hasDerivAt_log hs).comp z (hasDerivAt_id' z).neg
  convert (h.add (hh.const_mul (coeff f k))).const_mul ((2:ℂ)^k) using 1
  unfold scaled
  rw [inv_neg]
  ring

theorem jump (f g : ℂ → ℂ) (k : ℕ) (hz : z.im < 0) (hw : 0 < w.im) :
    (outside f g k z-outside f g k w) - (inside f g k z-inside f g k w) =
      (2:ℂ)*π*Complex.I*((2:ℂ)^k*coeff f k) := by
  unfold outside inside Complex.log
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hz,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw,
    norm_neg,norm_neg,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem scaled_eq (f : ℂ → ℂ) (k : ℕ) (w : ℂ) :
    scaled f k (2-w) = f (2-w)*kernel k w := by
  unfold scaled kernel
  rw [div_pow,pow_succ,div_eq_mul_inv, mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring
end Farhi.Paper.Cauchy
end

/- Path -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

theorem polar_deriv (r θ : ℝ) : HasDerivAt (polar r) (Complex.I*polar r θ) θ := by
  have h := (hasDerivAt_id' θ).ofReal_comp
  convert ((h.mul_const Complex.I).cexp).const_mul (r:ℂ) using 1
  unfold polar
  simp only [Complex.ofReal_one]; ring

theorem slit_polar (hr : 0 < r) (ht : θ ∈ Ioo (-π) π) : polar r θ ∈ Complex.slitPlane := by
  simp only [Complex.slitPlane,Set.mem_setOf_eq,polar,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rcases lt_trichotomy θ 0 with h|h|h
  · right
    exact mul_ne_zero hr.ne' (ne_of_lt (by
      have := sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [ht.1] : -θ < π)
      rw [sin_neg] at this; linarith))
  · left; simpa [h]
  · exact Or.inr (mul_ne_zero hr.ne' (sin_pos_of_pos_of_lt_pi h ht.2).ne')

theorem inner_mem (hr : 0 < r) (hd : r ≤ δ) (hd' : δ < 1) (hs : 2+δ < ρ)
    (ht : θ ∈ Icc (-angle) angle) :
    2-polar r θ ∈ slit ρ ∧ 2-polar r θ ∈ Complex.slitPlane := by
  have hb := norm_sub_le (2:ℂ) (polar r θ)
  rw [Complex.norm_ofNat,polar_norm hr.le] at hb
  have hl : angle < π := by unfold angle; linarith [pi_pos]
  refine ⟨⟨by linarith,?_⟩,Or.inl ?_⟩
  · rw [sub_sub_cancel]
    exact slit_polar hr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · rw [Complex.sub_re,Complex.re_ofNat]
    have he := Complex.re_le_norm (polar r θ)
    rw [polar_norm hr.le] at he
    linarith

theorem scaled_cont (hf : DifferentiableOn ℂ f (slit ρ)) (k : ℕ) (hz : z ∈ slit ρ)
    (hs : z ∈ Complex.slitPlane) : ContinuousAt (scaled f k) z := by
  have he := (hf.differentiableAt (slit_open.mem_nhds hz)).continuousAt
  exact (continuousAt_const.mul he).div ((continuousAt_id (x := z)).pow (k+1)) (pow_ne_zero _
    (Complex.slitPlane_ne_zero hs))
end Farhi.Paper.Cauchy
end

/- PathIdentity -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

def atTwo (f : ℂ → ℂ) (w : ℂ) := f (2-w)
def onPath (f g : ℂ → ℂ) (k : ℕ) (r θ : ℝ) := inside f g k (2-polar r θ)

theorem path_integral {a b : ℝ} (hab : a ≤ b) (hf : DifferentiableOn ℂ f (slit ρ))
    (hg : captures f k ρ g) {p v : ℝ → ℂ}
    (hc : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt p (v t) t)
    (hs : ∀ t ∈ Icc a b, 2-p t ∈ slit ρ ∧ 2-p t ∈ Complex.slitPlane) :
    (∫ t in Ioo a b, atTwo f (p t)*kernel k (p t)*v t) =
      inside f g k (2-p a)-inside f g k (2-p b) := by
  have he : (fun t => atTwo f (p t)*kernel k (p t)*v t) =
      (fun t => scaled f k (2-p t)*v t) := by
    ext t
    rw [scaled_eq,atTwo]
  rw [he,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab,
    show inside f g k (2-p a)-inside f g k (2-p b) =
      -inside f g k (2-p b) - -inside f g k (2-p a) by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -inside f g k (2-p t))
  · rw [uIcc_of_le hab]
    intro t ht
    obtain ⟨hz,hz'⟩ := hs t ht
    convert ((inner_deriv hg hz hz').comp t ((hd t ht).const_sub 2)).neg using 1
    simp
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply ContinuousOn.mul _ hc
    intro t ht
    exact (ContinuousAt.comp (f := fun t => 2-p t)
      (scaled_cont hf k (hs t ht).1 (hs t ht).2)
      ((hd t ht).const_sub 2).continuousAt).continuousWithinAt
end Farhi.Paper.Cauchy
end

/- Inner -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Cauchy
open Transfer
variable {z w : ℂ} {f g : ℂ → ℂ} {a δ ρ t r θ : ℝ} {k : ℕ}

theorem ray_eq (hf : DifferentiableOn ℂ f (slit ρ)) (hg : captures f k ρ g)
    (hd : δ < 1) (hs : 2+δ < ρ) (hk : 0 < 1/(k:ℝ)) (hk' : 1/(k:ℝ) ≤ δ)
    (ht : θ ∈ Icc (-angle) angle) :
    ray (atTwo f) δ θ k = onPath f g k (1/k) θ-onPath f g k δ θ := by
  apply path_integral (p := fun r => polar r θ)
    (v := fun _ => Complex.exp (θ * Complex.I)) hk' hf hg continuousOn_const
  · intro t _
    simpa [polar] using ((hasDerivAt_id' t).ofReal_comp.mul_const (Complex.exp (θ * Complex.I)))
  · exact fun _ h => inner_mem (hk.trans_le h.1) h.2 hd hs ht

theorem arc_eq (hf : DifferentiableOn ℂ f (slit ρ)) (hg : captures f k ρ g)
    (hd : δ < 1) (hs : 2+δ < ρ) (hk : 0 < 1/(k:ℝ)) (hk' : 1/(k:ℝ) ≤ δ) :
    arc (atTwo f) k = onPath f g k (1/k) (-angle)-onPath f g k (1/k) angle := by
  apply path_integral (p := polar (1/k)) (v := fun θ => Complex.I*polar (1/k) θ)
    (by linarith [angle_pos] : -angle ≤ angle) hf hg
  · unfold polar; fun_prop
  · exact fun t _ => polar_deriv _ t
  · exact fun _ h => inner_mem hk hk' hd hs h

theorem inner_estimate (hf : DifferentiableOn ℂ f (slit ρ)) (hg : captures f k ρ g)
    (hd : δ < 1) (hs : 2+δ < ρ) (hk : 0 < 1/(k:ℝ)) (hk' : 1/(k:ℝ) ≤ δ) :
    ‖onPath f g k δ angle-onPath f g k δ (-angle)‖ ≤
      ‖ray (atTwo f) δ angle k‖ + ‖ray (atTwo f) δ (-angle) k‖ + ‖arc (atTwo f) k‖ := by
  have hp : -angle ≤ angle := by linarith [angle_pos]
  have he := ray_eq hf hg hd hs hk hk' (right_mem_Icc.mpr hp)
  have hi := ray_eq hf hg hd hs hk hk' (left_mem_Icc.mpr hp)
  have ha := arc_eq hf hg hd hs hk hk'
  rw [show onPath f g k δ angle-onPath f g k δ (-angle) =
    -(ray (atTwo f) δ angle k - ray (atTwo f) δ (-angle) k + arc (atTwo f) k) by
      rw [he,hi,ha]; ring, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
end Farhi.Paper.Cauchy
end

#print axioms Farhi.Paper.Cauchy.slit_iff
#print axioms Farhi.Paper.Cauchy.slit_open
#print axioms Farhi.Paper.Cauchy.slit_zero
#print axioms Farhi.Paper.Cauchy.radial
#print axioms Farhi.Paper.Cauchy.radial_cont
#print axioms Farhi.Paper.Cauchy.radial_slice
#print axioms Farhi.Paper.Cauchy.radial_value
#print axioms Farhi.Paper.Cauchy.radial_int
#print axioms Farhi.Paper.Cauchy.has_prim
#print axioms Farhi.Paper.Cauchy.dslope_zero
#print axioms Farhi.Paper.Cauchy.primitive_term
#print axioms Farhi.Paper.Cauchy.residue_primitive
#print axioms Farhi.Paper.Cauchy.inner_deriv
#print axioms Farhi.Paper.Cauchy.outer_deriv
#print axioms Farhi.Paper.Cauchy.jump
#print axioms Farhi.Paper.Cauchy.scaled_eq
#print axioms Farhi.Paper.Cauchy.polar_deriv
#print axioms Farhi.Paper.Cauchy.slit_polar
#print axioms Farhi.Paper.Cauchy.inner_mem
#print axioms Farhi.Paper.Cauchy.scaled_cont
#print axioms Farhi.Paper.Cauchy.path_integral
#print axioms Farhi.Paper.Cauchy.ray_eq
#print axioms Farhi.Paper.Cauchy.arc_eq
#print axioms Farhi.Paper.Cauchy.inner_estimate
