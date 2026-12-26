import ContinuedTerms

/- Finite -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def amp (β x : ℝ) := 2*b*(x-log x)+β+Xi2
def piece (β : ℝ) (z : ℂ) (x : ℝ) := Complex.exp ((z-2)*x)*(amp β x:ℂ)
def fin (δ β : ℝ) (z : ℂ) := ∫ x in Ioc (0:ℝ) (-log δ), piece β z x
def mom (β : ℝ) (z : ℂ) := 2*(b:ℂ)/(2-z)^2+
  (2*b*((γ:ℂ)+Complex.log (2-z))+(β:ℂ)+Xi2)/(2-z)
def H (δ : ℝ) (z : ℂ) := Complex.exp ((2-z)*log δ)/(2-z)
def moment (δ τ β : ℝ) (z : ℂ) :=
  (τ:ℂ)*(mom β z-fin δ β z)+(Xi z-(τ:ℂ)*Xi2)*H δ z

theorem finite_analytic (β : ℝ) (δ : ℝ) : DifferentiableOn ℂ (fin δ β) disk := by
  have hi : IntervalIntegrable (amp β) volume (0:ℝ) (-log δ) := by
    have hx : IntervalIntegrable (fun x => x) volume (0:ℝ) (-log δ) :=
      continuous_id.intervalIntegrable _ _
    exact (((hx.sub intervalIntegral.intervalIntegrable_log').const_mul _).add
      intervalIntegrable_const).add intervalIntegrable_const
  apply (under (U := disk) isOpen_ball (measurableSet_Ioc (a := (0:ℝ)) (b := -log δ))
    (piece β) ?_ ?_ ?_).1
  · intro z hz t ht
    have hp := ht.1
    unfold piece amp
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t _
    unfold piece; fun_prop
  · intro z hz
    obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp
      (isOpen_ball.mem_nhds (show z ∈ disk from hz))
    refine ⟨ε,_,hε,hs,hi.1.abs.const_mul (exp (-log δ)),?_⟩
    intro w hw t ht
    rw [piece,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply exp_le_exp.mpr
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,Complex.re_ofNat]
    nlinarith [in_disk (hs hw),Complex.re_le_norm w,ht.1,ht.2]

theorem moment_analytic (δ τ β : ℝ) : DifferentiableOn ℂ (moment δ τ β) region := by
  have hi : DifferentiableOn ℂ Xi region := Xi_diff.mono fun _ hz => domain hz
  have hf : DifferentiableOn ℂ (fin δ β) region :=
    (finite_analytic β δ).mono fun _ hz => domain hz
  have ha (z) (hz : z ∈ region) : 2-z ∈ Complex.slitPlane := hz.2
  have hn (z) (hz : z ∈ region) := Complex.slitPlane_ne_zero (ha z hz)
  have hl : DifferentiableOn ℂ (fun z : ℂ => Complex.log (2-z)) region := fun z hz =>
    (((hasDerivAt_id' z).const_sub 2).clog (ha z hz)).differentiableAt.differentiableWithinAt
  unfold moment mom H
  fun_prop (disch := intros; first | apply ha; assumption | apply hn; assumption | apply pow_ne_zero; apply hn; assumption)
end Farhi.Paper.Model
end

/- Assemble -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def smallPart (δ : ℝ) (z : ℂ) :=
  -q z/d z^2*(H δ z-q z*(∫ t in Ioc (0:ℝ) δ, Q z t))

def core (δ τ β : ℝ) (z : ℂ) :=
  smallPart δ z+(moment δ τ β z-(∫ t in Ioc (0:ℝ) δ, J τ β z t))/d z+
    (∫ t in Ioc (0:ℝ) δ, E τ β z t)

def D (δ τ β : ℝ) (z : ℂ) :=
  Slope.P z*core δ τ β z-dslope (Disk.numerator δ) 1 z

theorem analytic (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    DifferentiableOn ℂ (D δ τ β) region := by
  have hP : DifferentiableOn ℂ Slope.P region := analytic_P.mono fun _ hz => domain hz
  have hn : DifferentiableOn ℂ (Disk.numerator δ) region :=
    (analytic_F le_rfl).mul (by fun_prop)
  have hh := (Complex.differentiableOn_dslope
    (Cauchy.slit_open.mem_nhds (show (1:ℂ) ∈ region by
      rw [region,Cauchy.slit_iff]; norm_num))).mpr hn
  apply DifferentiableOn.sub _ hh
  apply DifferentiableOn.mul hP
  obtain ⟨⟨hQ,_⟩,⟨hJ,_⟩,⟨hE,_⟩⟩ := triple τ β hd hu
  have hM := moment_analytic δ τ β
  have hn' (z) (hz : z ∈ region) : 2-z ≠ 0 := Complex.slitPlane_ne_zero hz.2
  have hs : DifferentiableOn ℂ (smallPart δ) region := by
    unfold smallPart H
    have hq : DifferentiableOn ℂ q region := by unfold q; fun_prop
    have hD : DifferentiableOn ℂ d region := by unfold d; fun_prop
    fun_prop (disch := intros; first | apply pow_ne_zero; apply d_ne; assumption | apply hn'; assumption)
  exact (hs.add ((hM.sub hJ).div (by unfold d; fun_prop) (fun _ hz => d_ne hz))).add hE
end Farhi.Paper.Model
end

/- ActualMoment -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def mTerm (τ β x : ℝ) (t : ℝ) := ((t^(2-x-1):ℝ):ℂ)*G τ β x t

theorem H_real (_hx : x < 2) (hd : 0 < δ) :
    H δ x = ((δ^(2-x)/(2-x):ℝ):ℂ) := by
  rw [H,Complex.ofReal_div,rpow_def_of_pos hd,Complex.ofReal_exp]
  push_cast
  rw [mul_comm (2-(x:ℂ))]

theorem moment_real (β : ℝ) (hx : x < 2) (hd : cutoff δ) :
    mom β x-fin δ β x =
      ((∫ u in Ioi (-log δ), PoleProof.linear β (2-x) u : ℝ):ℂ) := by
  have hp := sub_pos.mpr hx
  have he : mom β x = ((PoleProof.secondTerm β (2-x)):ℂ) := by
    rw [mom,PoleProof.secondTerm]
    push_cast [Complex.ofReal_log hp.le]
    rfl
  have hg : fin δ β x = ((∫ u in Ioc (0:ℝ) (-log δ), PoleProof.linear β (2-x) u:ℝ):ℂ) := by
    rw [fin,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    dsimp only
    rw [piece,PoleProof.linear,show -(2-x) = x-2 by ring,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
    rfl
  rw [he,hg,← PoleProof.linear_integral β hp,Continued.split (by linarith [hd.1.2.1] : 0 < -log δ)
    (Continued.linear_int β hp),Complex.ofReal_add,add_sub_cancel_left]

theorem moment_eq (τ β : ℝ) (hx : x < 2) (hd : cutoff δ) :
    IntegrableOn (mTerm τ β x) (Ioc 0 δ) ∧
    (∫ t in Ioc (0:ℝ) δ, mTerm τ β x t) = moment δ τ β x := by
  have hp := sub_pos.mpr hx
  obtain ⟨hi,hi'⟩ := Continued.changeH β hp hd.1.1 hd.1.2.1
  obtain ⟨hj,hj'⟩ := Continued.monomial hp hd.1.1
  let c := Xi (x:ℂ)-(τ:ℂ)*Xi2
  let a := (τ:ℂ)*((2-(x:ℂ))/2)
  have he : mTerm τ β x = fun t => a*(Continued.linearized β (2-x) t:ℂ)+c*((t^(2-x-1):ℝ):ℂ) := by
    funext t
    unfold mTerm G T Continued.linearized a c
    push_cast
    have hn : 2-(x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  rw [he]
  have h1 := hi.ofReal.const_mul a
  have h2 := hj.ofReal.const_mul c
  refine ⟨h1.add h2,?_⟩
  dsimp only
  erw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_complex_ofReal,
    integral_complex_ofReal,hi',hj',moment,moment_real β hx hd,H_real hx hd.1.1]
  unfold a c
  push_cast
  have hn : 2-(x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
end Farhi.Paper.Model
end

/- KernelAssembly -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

def K (τ β : ℝ) (z : ℂ) (t : ℝ) :=
  Disk.leading z t*(Disk.F z t*(1+((t*T τ β t:ℝ):ℂ))-Disk.F z 0)
def sTerm (x t : ℝ) :=
  -q x/d x^2*(((t^(2-x-1):ℝ):ℂ)-q x*Q x t)

theorem eq_core (τ β : ℝ) (hx : (x:ℂ) ∈ region) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    K τ β x t = Slope.P x*(sTerm x t+(mTerm τ β x t-J τ β x t)/d x+E τ β x t) := by
  have hp := ht.1
  have hd := d_ne hx
  have hn := linear_ne hx (Ioc_subset_Icc_self ht)
  have hm := no_zero hx hp.le
  have hi : Disk.leading ((x:ℂ)-2) t = Disk.leading x t * (t:ℂ)^2 := by
    rw [← show ((x-2:ℝ):ℂ) = x-2 by push_cast; rfl,Disk.real_leading _ hp,
      Disk.real_leading _ hp,show -(x-2) = -x+2 by ring,rpow_add hp,rpow_two]
    push_cast; rfl
  have hj : ((t^(2-x-1):ℝ):ℂ) = Disk.leading x t * (t:ℂ) := by
    rw [Disk.real_leading _ hp,show 2-x-1 = -x+1 by ring,rpow_add_one hp.ne',Complex.ofReal_mul]
  have hf : Disk.F x t*(1+((t*T τ β t:ℝ):ℂ)) =
      Slope.P x*(Num τ β x t / Disk.divi x t) := by
    rw [Disk.F,Num,← P_mul]
    ring
  rw [K,hf,show Disk.F x 0 = Slope.P x/d x by rw [Disk.F,den0]; rfl,
    sTerm,mTerm,J,E,Q,hi,hj]
  rw [linear_eq] at hn ⊢
  field_simp
  ring

theorem int_core (τ β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) (hx : x ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (K τ β x) (Ioc 0 δ) ∧
    (∫ t in Ioc (0:ℝ) δ, K τ β x t) = Slope.P x*core δ τ β x := by
  have hz : (x:ℂ) ∈ region := by
    rw [region,Cauchy.slit_iff,Complex.norm_of_nonneg hx.1.le,Complex.ofReal_re]
    exact ⟨by linarith [hx.2],Or.inl (by linarith [hx.2])⟩
  have hv : x < 2 := by linarith [hx.2]
  obtain ⟨hQ,hJ,hE⟩ := triple τ β hd hu
  obtain ⟨hm,hm'⟩ := moment_eq τ β hv hd
  obtain ⟨hh,hh'⟩ := Continued.monomial (sub_pos.mpr hv) hd.1.1
  have h1 : IntegrableOn (fun t => ((t^(2-x-1):ℝ):ℂ)) (Ioc 0 δ) := hh.ofReal
  have h2 := (hQ.2 _ hz).const_mul (q x)
  have ha : IntegrableOn (sTerm x) (Ioc 0 δ) := (h1.sub h2).const_mul _
  have hb := (hm.sub (hJ.2 _ hz)).div_const (d x)
  have hc := hE.2 _ hz
  have he : EqOn (K τ β x) (fun t => Slope.P x*(sTerm x t+(mTerm τ β x t-J τ β x t)/d x+
      E τ β x t)) (Ioc 0 δ) := fun t ht => eq_core τ β hz ⟨ht.1,ht.2.trans hu.le⟩
  refine ⟨IntegrableOn.congr_fun (((ha.add hb).add hc).const_mul _) he.symm measurableSet_Ioc,?_⟩
  erw [setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul]
  erw [integral_add (ha.add hb) hc,integral_add ha hb,integral_div,integral_sub hm (hJ.2 _ hz),hm']
  unfold sTerm
  erw [integral_const_mul,integral_sub h1 h2,integral_const_mul,integral_complex_ofReal,hh',
    core,smallPart,H_real hv hd.1.1]
  rfl
end Farhi.Paper.Model
end

/- PlainOrigin -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

open Disk
theorem plain_origin (ha : a ∈ Ioo (0:ℝ) 1) (hd : cutoff r) (hu0 : r < 1/2) :
    IntegrableOn (dirichlet a) (Ioc (0:ℝ) r) ∧
    D r 0 0 a = (↑((∫ t in Ioc (0:ℝ) r, dirichlet a t) - (1-a)⁻¹) : ℂ) := by
  have ha' := ha.2
  have hv : a ≤ 2 := by linarith
  have hr := hd.1
  let plain := fun t => dirichlet a t - t^(-a)*realF a 0
  have he : EqOn (K 0 0 a) (fun t => (↑(plain t) : ℂ)) (Ioc 0 r) := by
    intro t ht
    change K 0 0 a t = (↑(plain t) : ℂ)
    unfold plain
    rw [K,T,real_leading _ ht.1,real_F hv ht.1.le,real_F hv le_rfl,
      dirichlet_wide ⟨ha.1,by linarith [ha.2]⟩ (Ioo_subset_Ioc_self (conditions hr ht).1)]
    push_cast; ring
  have hi := (int_core 0 0 hd hu0 ha).1.congr_fun he measurableSet_Ioc
  have hg : IntegrableOn (plain) (Ioc (0:ℝ) r) := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using Integrable.re hi
  have hp : 0 < 1-a := by linarith
  have hu := Continued.monomial hp hr.1
  rw [show 1-a-1 = -a by ring] at hu
  have ht := hu.1.mul_const (realF a 0)
  have hf : IntegrableOn (dirichlet a) (Ioc (0:ℝ) r) := by
    apply IntegrableOn.congr_fun (hg.add ht) _ measurableSet_Ioc
    intro t _
    exact sub_add_cancel _ _
  have hn : (a:ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt ha.2)
  refine ⟨hf,?_⟩
  have heq : D r 0 0 a = (∫ t in Ioc 0 r, K 0 0 a t)+(numerator r a-1)/(1-a) := by
    rw [D,(int_core 0 0 hd hu0 ha).2,dslope_of_ne _ hn,slope_def_field,numerator_one,← neg_sub (a:ℂ) 1,div_neg,sub_eq_add_neg]
  rw [heq,setIntegral_congr_fun measurableSet_Ioc he,integral_complex_ofReal,
    numerator,real_F hv le_rfl,show Complex.exp ((1-(a:ℂ))*log r) = (↑(r^(1-a)) : ℂ) by
      rw [rpow_def_of_pos hr.1,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,mul_comm]]
  unfold plain
  rw [integral_sub hf ht,integral_mul_const,hu.2]
  push_cast
  have hx : 1-(a:ℂ) ≠ 0 := sub_ne_zero.mpr hn.symm
  field_simp
  ring

end Farhi.Paper.Model
end

/- PlainSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

open Disk
open scoped ArithmeticFunction.Omega
theorem series_int (ha : a ∈ Ioo (0:ℝ) 1) (hd : cutoff r) (hu : r < 1/2) :
    HasSum (fun n => ∫ t in Ioc (0:ℝ) r, dTerm a t n)
      (∫ t in Ioc (0:ℝ) r, dirichlet a t) := by
  let f := fun n t => dTerm a t n
  have hi := (plain_origin ha hd hu).1
  have he (t : ℝ) (ht : 0 < t) := dTerm_summable ha.1.le ha.2.le ht
  apply hasSum_integral_of_dominated_convergence f
  · intro n
    unfold dTerm
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro n
    apply ae_of_all
    intro t
    rw [Real.norm_of_nonneg (dTerm_nonneg ha.1.le t n)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact he t ht.1
  · exact hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (he t ht.1).hasSum

theorem part_int (a : ℝ) (_hr : admissible r) (n : ℕ) :
    (∫ t in Ioc (0:ℝ) r, dTerm a t n) = plainCut r n * a^Ω n := by
  rw [plainCut,integral_Ioc_eq_integral_Ioo,← integral_div,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  by_cases hn : n = 0
  · simp [hn,dTerm_zero a ht.1]
  have hp : (0:ℝ) < n := by positivity
  have he : (n:ℝ)^(-(1+t)) = exp (-(Paper.L n)*t)/n := by
    rw [rpow_def_of_pos hp,Paper.L,show log n * -(1+t) = -log n*t+ -log n by ring,
      exp_add,exp_neg (log n),exp_log hp,div_eq_mul_inv]
  simp only [dTerm,he]
  ring

def pc (r : ℝ) (k : ℕ) := sequence (plainCut r) k - 1

theorem initial_series (ha : a ∈ Ioo (0:ℝ) 1) (hd : cutoff r) (hu : r < 1/2) :
    HasSum (fun k : ℕ => (pc r k:ℂ)*(a:ℂ)^k) (D r 0 0 a) := by
  have hu' := (series_int ha hd hu).tsum_fiberwise (fun n => Ω n)
  have hv : HasSum (fun k => sequence (plainCut r) k * a^k)
      (∫ t in Ioc (0:ℝ) r, dirichlet a t) := by
    apply hu'.congr_fun
    intro k
    rw [sequence,value,← tsum_mul_right]
    change _ = ∑' n : layer k, ∫ t in Ioc (0:ℝ) r, dTerm a t n.val
    apply tsum_congr
    intro n
    rw [part_int a hd.1,show Ω n.val = k from n.property]
  have hs := Complex.hasSum_ofReal.mpr (hv.sub (hasSum_geometric_of_lt_one ha.1.le ha.2))
  rw [(plain_origin ha hd hu).2]
  apply hs.congr_fun
  intro k
  unfold pc
  push_cast; ring

end Farhi.Paper.Model
end

/- BothSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Model
open Wide Slope Transfer
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ}

theorem agrees (β : ℝ) (hd : cutoff δ) (hu : δ < 1/2) (hx : x ∈ Ioo (0:ℝ) 1) :
    D δ 1 β x = Disk.continued δ β x := by
  have he : K 1 β x = Disk.kernel β x := by
    funext t
    simp [K,Disk.kernel,T]
  rw [D,Disk.continued,Disk.integral,← (int_core 1 β hd hu hx).2,he]

theorem both_series (C : ℝ) (hd : cutoff δ) (hu : δ < 1/2) :
    Principal.Scaled (fun z => D δ 0 0 z/(P2:ℂ)) (truncatedPlain δ) ∧
    Principal.Scaled (fun z => D δ 1 (C+shift) z/(P2:ℂ)) (truncatedWeight δ C) := by
  have hp : (P2:ℂ) ≠ 0 := by exact_mod_cast euler_two.2.ne'
  constructor
  · intro x hx
    apply ((initial_series hx hd hu).div_const (P2:ℂ)).congr_fun
    intro n
    unfold truncatedPlain pc sequence
    push_cast
    field_simp
  · intro x hx
    dsimp only
    rw [agrees _ hd hu hx]
    apply ((Disk.initial_series (C+shift) hx hd.1).div_const (P2:ℂ)).congr_fun
    intro n
    unfold truncatedWeight Transfer.U Disk.co sequence
    push_cast
    field_simp

def Fits (δ τ β : ℝ) (p : ℂ → ℂ) :=
  ∃ η M : ℝ, 0 < η ∧ log η ≤ -1 ∧ η < 1/2 ∧ 0 ≤ M ∧
    Sector (fun w => D δ τ β (2-w)/(P2:ℂ)-p (2-w)) τ η M

theorem theorem14 (hd : cutoff δ) (hu : δ < 1/2)
    (hp : Fits δ 0 0 (Principal.ordinary (deriv Paper.P 2/P2)))
    (hw : ∀ C, Fits δ 1 (C+shift) (Principal.weightedPart C)) : Theorem14 := by
  apply Wide.theorem14 hd hu
  · obtain ⟨η,M,h1,h2,h3,h4,h5⟩ := hp
    exact ⟨_,5/2,η,M,h1,h2,by linarith,h4,(analytic 0 0 hd hu).div_const (P2:ℂ),
      (both_series 0 hd hu).1,h5⟩
  · intro C
    obtain ⟨η,M,h1,h2,h3,h4,h5⟩ := hw C
    exact ⟨_,5/2,η,M,h1,h2,by linarith,h4,(analytic 1 (C+shift) hd hu).div_const (P2:ℂ),
      (both_series C hd hu).2,h5⟩
end Farhi.Paper.Model
end

#print axioms Farhi.Paper.Model.finite_analytic
#print axioms Farhi.Paper.Model.moment_analytic
#print axioms Farhi.Paper.Model.analytic
#print axioms Farhi.Paper.Model.H_real
#print axioms Farhi.Paper.Model.moment_real
#print axioms Farhi.Paper.Model.moment_eq
#print axioms Farhi.Paper.Model.eq_core
#print axioms Farhi.Paper.Model.int_core
#print axioms Farhi.Paper.Model.plain_origin
#print axioms Farhi.Paper.Model.series_int
#print axioms Farhi.Paper.Model.part_int
#print axioms Farhi.Paper.Model.initial_series
#print axioms Farhi.Paper.Model.agrees
#print axioms Farhi.Paper.Model.both_series
#print axioms Farhi.Paper.Model.theorem14
