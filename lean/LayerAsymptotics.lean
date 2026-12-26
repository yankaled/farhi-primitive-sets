import AsymptoticRules

/- MomentJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem mom_jet (τ β : ℝ) : Jet τ (fun w => w^2*mom β (2-w)) ((2*b:ℝ):ℂ)
    ((2*b:ℝ):ℂ) ((2*b*γ+β+Xi2:ℝ):ℂ) 0 := by
  have hf := ((const_jet τ ((2*b:ℝ):ℂ)).add ((v_jet τ).smul ((2*b:ℝ):ℂ))).add
    ((w_jet τ).smul ((2*b*γ+β+Xi2:ℝ):ℂ))
  simp only [zero_add,add_zero,mul_zero,mul_one] at hf
  apply hf.congr
  filter_upwards [punct] with w hw
  have hn := hw.1
  rw [mom,sub_sub_cancel,v]
  push_cast
  field_simp
  ring

theorem linear_jet (hτ : 0 ≤ τ) (δ : ℝ) :
    Jet τ (fun w => w^2*((Xi (2-w)-(τ:ℂ)*Xi2)*H δ (2-w)))
      0 0 ((Xi2-τ*Xi2:ℝ):ℂ) 0 := by
  have hi := analytic_jet hτ (shift_diff Xi_diff)
  rw [sub_zero,Xi_at_two] at hi
  have he := analytic_jet hτ (show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*log δ)) 0 from
    local_analytic (by norm_num : (0:ℝ)<1) (fun _ _ => by fun_prop))
  have hg := (w_jet τ).mul ((hi.sub (const_jet τ ((τ:ℂ)*Xi2))).mul he hτ) hτ
  simp only [zero_mul,zero_add,add_zero,Complex.exp_zero,one_mul,mul_zero,mul_one] at hg
  rw [Complex.ofReal_sub,Complex.ofReal_mul]
  apply hg.congr
  filter_upwards [punct] with w hw
  have hn := hw.1
  rw [H,sub_sub_cancel]
  field_simp

theorem moment_jet (hτ : 0 ≤ τ) (δ β : ℝ) :
    Jet τ (fun w => w^2*moment δ τ β (2-w)) ((2*τ*b:ℝ):ℂ)
      ((2*τ*b:ℝ):ℂ) ((τ*(2*b*γ+β)+Xi2:ℝ):ℂ) 0 := by
  have he := (shift_diff (finite_analytic β δ)).continuousAt.tendsto.comp zero
  have hg := ((((mom_jet τ β).sub ((square hτ).by_mul he).jet).smul τ).add (linear_jet hτ δ))
  refine Jet.congr (f := fun w => (τ:ℂ)*(w^2*mom β (2-w)-w^2*fin δ β (2-w))+
    w^2*((Xi (2-w)-(τ:ℂ)*Xi2)*H δ (2-w))) ?_ ?_
  · convert hg using 1 <;> push_cast <;> ring
  · filter_upwards with w; rw [moment]; ring
end Farhi.Paper.Final
end

/- RemainderJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem good (hd : cutoff δ) : ∀ᶠ w in F, ∃ (r θ : ℝ), w = polar r θ ∧ 0 < r ∧
    r < 1/4 ∧ r ≤ δ ∧ r*(-log r)^2 ≤ 1 ∧ θ ∈ Icc (-angle) angle := by
  filter_upwards [punct,small.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd.1.1)),
    small.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))),
    (decay 2).eventually (gt_mem_nhds zero_lt_one)] with w hw hh hu hs
  obtain ⟨hn,θ,ha,he⟩ := hw
  refine ⟨‖w‖,θ,he,norm_pos_iff.mpr hn,hu,(show ‖w‖ < δ from hh).le,?_,ha⟩
  rw [← R_eq]
  exact (show ‖w‖*R w^2 < 1 from hs).le

theorem J_jet (hτ : 0 ≤ τ) (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Jet τ (fun w => w^2*Growth.jValue δ τ β (2-w)) 0 0 0 ((τ*b:ℝ):ℂ) := by
  apply IsBigO.of_bound (Growth.jBound δ τ β)
  filter_upwards [good hd,squeeze hτ] with w hw h0
  obtain ⟨r,θ,rfl,hr,hu',hh,hs,ha⟩ := hw
  have hj := Growth.jSector hτ β hd hu hr hu' hh hs ha
  rw [Real.norm_of_nonneg h0.2]
  simp only [poly,zero_mul,zero_add,v,size,R,polar_norm hr.le]
  rw [mul_pow,mul_left_comm ((τ*b:ℝ):ℂ),← mul_sub,norm_mul,norm_pow,polar_norm hr.le]
  linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg r)]

theorem error_jet (hτ : 0 ≤ τ) (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Jet τ (fun w => w^3*(∫ t in Ioc (0:ℝ) δ, E τ β (2-w) t)) 0 0 0 0 := by
  apply Err.jet
  apply IsBigO.of_bound |Growth.eC δ τ β|
  filter_upwards [good hd,squeeze hτ,large] with w hw h0 hl
  obtain ⟨r,θ,rfl,hr,_,hh,_,ha⟩ := hw
  have he := Growth.error_sector τ β hd hu hr hh ha
  rw [norm_mul,norm_pow,polar_norm hr.le,Real.norm_of_nonneg h0.2]
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hr.le 3)).trans
  rw [show r^3*(Growth.eC δ τ β/r) = Growth.eC δ τ β*r^2 by field_simp]
  have hh' := (le_mul_of_one_le_right (sq_nonneg _) hl).trans h0.1
  rw [polar_norm hr.le] at hh'
  exact mul_le_mul (le_abs_self _) hh' (sq_nonneg _) (abs_nonneg _)
end Farhi.Paper.Final
end

/- CorrectionJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

def coeffK (τ β : ℝ) := 2*b+4*b*log (2*b)+4*τ*b*γ+2*Xi2+2*τ*β

theorem core_jet (hτ : 0 ≤ τ) (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Jet τ (fun w => w^3*Model.core δ τ β (2-w)) ((-4*b*(1-τ):ℝ):ℂ) ((-4*b*(1-τ):ℝ):ℂ)
      (coeffK τ β:ℂ) ((-2*b*(1+τ):ℝ):ℂ) := by
  have h := ((small_jet hτ hd hu).add (((moment_jet hτ δ β).sub
    (J_jet hτ β hd hu)).smul 2)).add (error_jet hτ β hd hu)
  refine Jet.congr (f := fun w => w^3*smallPart δ (2-w)+
    2*(w^2*moment δ τ β (2-w)-w^2*Growth.jValue δ τ β (2-w))+
    w^3*(∫ t in Ioc (0:ℝ) δ, E τ β (2-w) t)) ?_ ?_
  · unfold coeffK
    convert h using 1 <;> push_cast <;> ring
  · filter_upwards [punct] with w hw
    have hn := hw.1
    rw [Model.core,Growth.jValue,d,sub_sub_cancel]
    field_simp

def corr (δ : ℝ) (w : ℂ) :=
  (2*Slope.P (2-w)*Complex.exp ((1-(2-w))*log δ)-w)/(2-w-1)

theorem corr_jet (hτ : 0 ≤ τ) (δ : ℝ) :
    Jet τ (fun w => w^3*dslope (Disk.numerator δ) 1 (2-w)) 0 0 0 0 := by
  have hp := (shift_diff analytic_P).continuousAt
  have he : ContinuousAt (corr δ) 0 := by
    unfold corr; fun_prop (disch := norm_num)
  apply ((square hτ).by_mul (he.tendsto.comp zero)).jet.congr
  filter_upwards [punct,zero.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))] with w hw hh
  have hn := hw.1
  have hv : 2-w ≠ 1 := by
    intro h1
    have h2 : w = 1 := by linear_combination -h1
    norm_num [h2,mem_ball] at hh
  rw [dslope_of_ne _ hv,slope_def_field,Disk.numerator_one,Function.comp_apply,corr,Disk.numerator,
    Disk.F,den0,d,sub_sub_cancel,Slope.P]
  field_simp
end Farhi.Paper.Final
end

/- Normalized -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

def slope := deriv Paper.P 2/P2
def scaled (δ τ β : ℝ) (w : ℂ) := w^3*(D δ τ β (2-w)/(P2:ℂ))

theorem normalized (hτ : 0 ≤ τ) (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Jet τ (scaled δ τ β) ((-4*b*(1-τ):ℝ):ℂ) ((-4*b*(1-τ):ℝ):ℂ)
      ((coeffK τ β+4*b*(1-τ)*slope:ℝ):ℂ) ((-2*b*(1+τ):ℝ):ℂ) := by
  have he := (((P_jet hτ).mul (core_jet hτ β hd hu) hτ).sub (corr_jet hτ δ)).smul (P2:ℂ)⁻¹
  refine Jet.congr (f := fun w => (P2:ℂ)⁻¹*(Slope.P (2-w)*(w^3*Model.core δ τ β (2-w))-
    w^3*dslope (Disk.numerator δ) 1 (2-w))) ?_ ?_
  · have hn : (P2:ℂ) ≠ 0 := by exact_mod_cast euler_two.2.ne'
    unfold slope
    convert he using 1 <;> push_cast <;> field_simp <;> ring
  · filter_upwards with w; rw [scaled,D]; ring

theorem ordinary (hd : cutoff δ) (hu : δ < 1/2) :
    (fun w => w^3*(D δ 0 0 (2-w)/(P2:ℂ)-Principal.ordinary slope (2-w))) =O[F] size 0 := by
  have he := normalized (by norm_num : (0:ℝ) ≤ 0) 0 hd hu
  unfold Jet at he
  apply he.congr' _ EventuallyEq.rfl
  filter_upwards [punct] with w hw
  have hn := hw.1
  unfold poly Principal.ordinary Principal.K Principal.jet Principal.l v coeffK scaled
  simp only [sub_sub_cancel]
  push_cast
  field_simp
  ring

theorem weighted (C : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    (fun w => w^3*(D δ 1 (C+shift) (2-w)/(P2:ℂ)-Principal.weightedPart C (2-w))) =O[F] size 1 := by
  have he := normalized zero_le_one (C+shift) hd hu
  have hi : coeffK 1 (C+shift) = 2*(C-Cstar) := by
    rw [coeffK,Paper.constants]
    linarith [abel_coefficient (C+shift)]
  unfold Jet at he
  rw [hi] at he
  apply he.congr' _ EventuallyEq.rfl
  filter_upwards [punct] with w hw
  have hn := hw.1
  unfold poly Principal.weightedPart Principal.jet Principal.l v scaled
  simp only [sub_sub_cancel]
  push_cast
  field_simp
  ring
end Farhi.Paper.Final
end

/- LayerResult -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem fits (hτ : 0 ≤ τ) {p : ℂ → ℂ}
    (he : (fun w => w^3*(D δ τ β (2-w)/(P2:ℂ)-p (2-w))) =O[F] size τ) :
    Fits δ τ β p := by
  obtain ⟨M,hM,hb⟩ := he.exists_pos
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhdsWithin_iff.mp hb.bound
  let η := min (min (ε/2) (1/4)) (exp (-1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : log η ≤ -1 := (log_le_iff_le_exp hη).mpr (min_le_right _ _)
  have h1 : η ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η,M,hη,hη',by linarith,hM.le,?_⟩
  intro r hr hu θ ha
  have hl := Growth.R_ge hr ((log_le_log hr hu).trans hη')
  have hv := hs (show polar r θ ∈ ball (0:ℂ) ε ∩ rays from
    ⟨by rw [mem_ball,dist_zero_right,polar_norm hr.le]; linarith,
      norm_pos_iff.mp (by rw [polar_norm hr.le]; exact hr),θ,ha,by rw [polar_norm hr.le]⟩)
  change ‖polar r θ^3*(D δ τ β (2-polar r θ)/(P2:ℂ)-p (2-polar r θ))‖ ≤
    M*‖size τ (polar r θ)‖ at hv
  rw [norm_mul,norm_pow,polar_norm hr.le,size,R,polar_norm hr.le,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg r)
      (zero_le_one.trans (factor_ge hτ hl)))] at hv
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hv]

/-- The two individual-layer expansions, with their stated error scales. -/
theorem theorem14 : Theorem14 := by
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), cutoff δ ∧ δ < 1/2 := by
    filter_upwards [small_cut,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with δ hd hu
    exact ⟨hd,hu⟩
  obtain ⟨δ,hd,hu⟩ := hh.exists
  exact Model.theorem14 hd hu (fits le_rfl (ordinary hd hu))
    (fun C => fits zero_le_one (weighted C hd hu))

theorem thresholds_and_layers :
    Theorem2 ∧ WeightedCorollary3 ∧ Theorem14 ∧ Theorem15 :=
  ⟨Disk.theorem2.1,Disk.theorem2.2,theorem14,Finer.theorem15⟩
end Farhi.Paper.Final
end

#print axioms Farhi.Paper.Final.mom_jet
#print axioms Farhi.Paper.Final.linear_jet
#print axioms Farhi.Paper.Final.moment_jet
#print axioms Farhi.Paper.Final.good
#print axioms Farhi.Paper.Final.J_jet
#print axioms Farhi.Paper.Final.error_jet
#print axioms Farhi.Paper.Final.core_jet
#print axioms Farhi.Paper.Final.corr_jet
#print axioms Farhi.Paper.Final.normalized
#print axioms Farhi.Paper.Final.ordinary
#print axioms Farhi.Paper.Final.weighted
#print axioms Farhi.Paper.Final.fits
#print axioms Farhi.Paper.Final.theorem14
#print axioms Farhi.Paper.Final.thresholds_and_layers
