import DiskHolomorphic

/- Remove -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def numerator (r : ℝ) (z : ℂ) := F z 0 * Complex.exp ((1-z)*log r)
def continued (r β : ℝ) (z : ℂ) := integral r β z - dslope (numerator r) 1 z

theorem F_one : F 1 0 = 1 := by
  have he : series 1 0 = 0 := by simp [series,atom,single]
  have hd : Normalizer.denom 0 = 1 := by norm_num [Normalizer.denom]
  have hb : exp (-b) = 1/2 := by rw [b,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  simp only [F,e,g,he,hd,log_one,zero_sub,one_mul,add_zero,← Complex.ofReal_exp,hb,
    divi,dyad,mul_zero,neg_zero,exp_zero]
  norm_num

theorem numerator_one (r : ℝ) : numerator r 1 = 1 := by simp [numerator,F_one]

theorem analytic (β : ℝ) (hr : admissible r) :
    DifferentiableOn ℂ (continued r β) (ball (0:ℂ) 2) := by
  have hs : ball (0:ℂ) 2 ∈ 𝓝 (1:ℂ) := isOpen_ball.mem_nhds (by norm_num [mem_ball])
  have hn : DifferentiableOn ℂ (numerator r) (ball (0:ℂ) 2) :=
    (diff_F le_rfl).mul (by fun_prop)
  exact (holomorphic β hr).sub ((Complex.differentiableOn_dslope hs).mpr hn)

theorem cont_eq (r β : ℝ) (hz : z ≠ 1) :
    continued r β z = integral r β z + (numerator r z-1)/(1-z) := by
  rw [continued,dslope_of_ne _ hz,slope_def_field,numerator_one,← neg_sub z 1,div_neg,sub_eq_add_neg]

theorem real_leading (a : ℝ) (ht : 0 < t) : leading a t = (↑(t^(-a):ℝ) : ℂ) := by
  rw [leading,rpow_def_of_pos ht,Complex.ofReal_exp,← Complex.ofReal_mul,
    show a*Odd.H t = log t * -a by unfold Odd.H; ring]

theorem real_atom (p : OddPrime) (ha : a ≤ 2) (ht : 0 ≤ t) :
    atom p t a = (↑(RegularEuler.line p a t) : ℂ) := by
  have h1 : 0 ≤ 1-Odd.r p.val t := by linarith [RegularEuler.sep (p3 p) ht (by norm_num : (1:ℝ)≤2)]
  have h2 : 0 ≤ 1-a*Odd.r p.val t := by linarith [RegularEuler.sep (p3 p) ht ha]
  unfold atom single RegularEuler.line
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_log h1,Complex.ofReal_log h2]
  push_cast
  rfl

def logP (a t : ℝ) := a*(log (Normalizer.denom t)-b)+RegularEuler.total a t
def realF (a t : ℝ) := exp (logP a t)/(1-a*dyad t)

theorem real_e (ha : a ≤ 2) (ht : 0 ≤ t) : e a t = (↑(exp (logP a t)) : ℂ) := by
  rw [e,g,series,logP,RegularEuler.total,Complex.ofReal_exp,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_tsum]
  simp_rw [fun p => real_atom p ha ht]

theorem real_F (ha : a ≤ 2) (ht : 0 ≤ t) : F a t = (↑(realF a t) : ℂ) := by
  rw [F,real_e ha ht,realF,divi]
  push_cast; rfl
end Farhi.Paper.Disk
end

/- Agree -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

theorem real_start (ha : a ∈ Icc (1:ℝ) 2) : exp (logP a 0) = P a := by
  have hd : Normalizer.denom 0 = 1 := by norm_num [Normalizer.denom]
  have he : RegularEuler.total a 0 = AtEquality.series a :=
    tsum_congr fun p => RegularEuler.line_zero p a
  rw [logP,hd,he,log_one,zero_sub,AtEquality.P_exp ⟨ha.1,by linarith [ha.2]⟩]

theorem real_reg (ha : a ∈ Icc (1:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    exp (logP a t) = RegularEuler.reg a t := by
  rw [RegularEuler.representation ht ha,AtEquality.P_exp ⟨ha.1,by linarith [ha.2]⟩,
    ← exp_add,RegularEuler.delta,logP]
  congr 1
  ring

theorem real_kernel (β : ℝ) (ha : a ∈ Icc (1:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    kernel β a t = (↑(Continued.kernel β a t) : ℂ) := by
  rw [kernel,real_leading _ ht.1,real_F ha.2 ht.1.le,real_F ha.2 le_rfl,
    realF,realF,real_reg ha ht,real_start ha,dyad,dyad,mul_zero,neg_zero,exp_zero,
    show a*(exp (-(b*t))/2) = a/2*exp (-(b*t)) by ring,show a*(1/2) = a/2 by ring]
  unfold Continued.kernel
  rw [div_mul_eq_mul_div]
  push_cast
  ring

theorem agreement (β : ℝ) (hr : admissible r) (ha : a ∈ Ioo (1:ℝ) 2) :
    IntegrableOn (Continued.kernel β a) (Ioc 0 r) ∧
    continued r β a = (↑(Continued.D r β a) : ℂ) := by
  have hz := Ioo_subset_Icc_self ha
  have hv : (0:ℝ) < a := by linarith [ha.1]
  have hw : ‖(a:ℂ)‖ < 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]; exact ha.2
  have he : EqOn (kernel β a) (fun t => (↑(Continued.kernel β a t) : ℂ)) (Ioc 0 r) :=
    fun _ ht => real_kernel β hz (Ioo_subset_Ioc_self (conditions hr ht).1)
  have hi := (kernel_int β hr hw).congr_fun he measurableSet_Ioc
  have hn : (a:ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt ha.1)
  constructor
  · have hh := Integrable.re hi
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hh
  · rw [cont_eq _ _ hn,integral,setIntegral_congr_fun measurableSet_Ioc he,integral_complex_ofReal,
      numerator,real_F hz.2 le_rfl,realF,real_start hz,dyad,mul_zero,neg_zero,exp_zero,
      Continued.D,Continued.correction,rpow_def_of_pos hr.1]
    rw [show a*(1/2) = a/2 by ring]
    push_cast; ring
end Farhi.Paper.Disk
end

/- WidePower -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

open scoped ArithmeticFunction.Omega

theorem odd_wide (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasProd (fun p : OddPrime => (1-a*Odd.r p.val t)⁻¹)
      (t^(-a)*exp (logP a t)) := by
  have hp := ht.1
  have hx : Summable (fun p : OddPrime => Odd.r p.val t) := by
    refine ((summable_nat_rpow.mpr (by linarith : -(1+t) < -1)).comp_injective
      (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ 2 < p))).congr ?_
    exact fun p => (Odd.majorants (p3 p) hp).1.symm
  have hl : Summable (fun p : OddPrime => log (1-a*Odd.r p.val t)) :=
    Real.summable_log_one_add_of_summable (hx.mul_left a).neg
  have hv (p : OddPrime) : 0 < 1-a*Odd.r p.val t := by
    linarith [RegularEuler.sep (p3 p) hp.le (by linarith [ha.2] : a ≤ 2)]
  have hs := series_exp (fun p : OddPrime => (1-a*Odd.r p.val t)⁻¹) (fun p => inv_pos.mpr (hv p))
    (hl.neg.congr (fun p => (log_inv _).symm))
  have hd : log (Normalizer.denom t) = b+log t+log (oddZ t) := by
    rw [Normalizer.denom_eq ht,log_mul (by positivity) (oddZ_pos hp).ne',
      log_mul (by norm_num) hp.ne',b]
  have he : exp (OddProof.total t) = (oddZ t)⁻¹ :=
    (series_exp (fun p : OddPrime => 1-Odd.r p.val t)
      (fun p => by linarith [Odd.r_lt (p3 p) hp]) (ell_sum hp)).unique (Endpoint.base_odd hp)
  have hj := congrArg log he
  rw [log_exp,log_inv] at hj
  have hu : RegularEuler.total a t = a*OddProof.total t-
      (∑' p : OddPrime, log (1-a*Odd.r p.val t)) := by
    rw [RegularEuler.total,OddProof.total,← tsum_mul_left,← ((ell_sum hp).mul_left a).tsum_sub hl]
    rfl
  simp_rw [log_inv,tsum_neg] at hs
  rw [rpow_def_of_pos hp,logP,hd,hu,hj,← exp_add]
  convert hs using 2
  ring

theorem all_wide (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasProd (fun p : ℕ => if p.Prime then (1-dTerm a t p)⁻¹ else 1)
      (t^(-a)*realF a t) := by
  let f := fun p : ℕ => if Endpoint.op p then (1-a*Odd.r p t)⁻¹ else 1
  have hm : Function.mulSupport f ⊆ {p | Endpoint.op p} := by
    intro p hp
    by_contra hn
    exact hp (if_neg (show ¬ Endpoint.op p from hn))
  have hf : HasProd f (t^(-a)*exp (logP a t)) := by
    apply (hasProd_subtype_iff_of_mulSupport_subset hm).mp
    apply (odd_wide ha ht).congr_fun
    intro p
    simp [f,show Endpoint.op p.val from p.property]
  rw [realF,← mul_div_assoc,div_eq_mul_inv]
  apply (hf.mul (hasProd_ite_eq 2 (1-a*dyad t)⁻¹)).congr_fun
  intro p
  by_cases hp : p.Prime
  · rw [if_pos hp,dTerm,ArithmeticFunction.cardFactors_apply_prime hp,pow_one]
    by_cases he : p = 2
    · subst p
      have hh : (2:ℝ)^(-(1+t)) = dyad t := by
        rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),
          show log 2 * -(1+t) = -(b*t)+ -log 2 by unfold b; ring,exp_add,exp_neg (log 2),
          exp_log (by norm_num : (0:ℝ)<2),dyad,div_eq_mul_inv]
      rw [Nat.cast_ofNat,hh]
      simp [f,Endpoint.op]
    · have hh : 2 < p := by have := hp.two_le; omega
      simp [f,Endpoint.op,hp,he,hh,(Odd.majorants (p3 ⟨p,hp,hh⟩) ht.1).1]
  · have he : p ≠ 2 := by rintro rfl; exact hp Nat.prime_two
    simp [f,Endpoint.op,hp,he]

theorem sum_wide (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) : Summable (dTerm a t) := by
  apply Transfer.absolute ha.1 ht
  apply ha.2.trans_le
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : (1:ℝ) ≤ 1+t))

theorem dirichlet_wide (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioc (0:ℝ) 1) :
    dirichlet a t = t^(-a)*realF a t := by
  let f : ℕ →*₀ ℝ := { Transfer.powerChar a ht.1 with map_zero' := dTerm_zero a ht.1 }
  have hs : Summable (fun n => ‖f n‖) := (sum_wide ha ht.1).norm
  have he := EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  let g := fun p : ℕ => if p.Prime then (1-dTerm a t p)⁻¹ else 1
  have hm : Function.mulSupport g ⊆ {p | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (if_neg (show ¬p.Prime from hn))
  have hg := (hasProd_subtype_iff_of_mulSupport_subset hm).mpr (all_wide ha ht)
  apply he.unique
  apply hg.congr_fun
  intro p
  change (1-dTerm a t p.val)⁻¹ = g p.val
  exact (if_pos (show p.val.Prime from p.property)).symm
end Farhi.Paper.Disk
end

/- Origin -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def initial (β a t : ℝ) := dirichlet a t*(1+t*Continued.T β t)
def regularPart (β a t : ℝ) := initial β a t - t^(-a)*realF a 0

theorem origin (β : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (hr : admissible r) :
    IntegrableOn (initial β a) (Ioc (0:ℝ) r) ∧
    continued r β a = (↑((∫ t in Ioc (0:ℝ) r, initial β a t) - (1-a)⁻¹) : ℂ) := by
  have ha' := ha.2
  have hv : a ≤ 2 := by linarith
  have hw : ‖(a:ℂ)‖ < 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.1]; linarith
  have he : EqOn (kernel β a) (fun t => (↑(regularPart β a t) : ℂ)) (Ioc 0 r) := by
    intro t ht
    change kernel β a t = (↑(regularPart β a t) : ℂ)
    rw [kernel,regularPart,real_leading _ ht.1,real_F hv ht.1.le,real_F hv le_rfl,initial,
      dirichlet_wide ⟨ha.1,by linarith [ha.2]⟩ (Ioo_subset_Ioc_self (conditions hr ht).1)]
    push_cast; ring
  have hi := (kernel_int β hr hw).congr_fun he measurableSet_Ioc
  have hg : IntegrableOn (regularPart β a) (Ioc (0:ℝ) r) := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using Integrable.re hi
  have hp : 0 < 1-a := by linarith
  have hu := Continued.monomial hp hr.1
  rw [show 1-a-1 = -a by ring] at hu
  have ht := hu.1.mul_const (realF a 0)
  have hf : IntegrableOn (initial β a) (Ioc (0:ℝ) r) := by
    apply IntegrableOn.congr_fun (hg.add ht) _ measurableSet_Ioc
    intro t _
    exact sub_add_cancel _ _
  have hn : (a:ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt ha.2)
  refine ⟨hf,?_⟩
  rw [cont_eq _ _ hn,integral,setIntegral_congr_fun measurableSet_Ioc he,integral_complex_ofReal,
    numerator,real_F hv le_rfl,show Complex.exp ((1-(a:ℂ))*log r) = (↑(r^(1-a)) : ℂ) by
      rw [rpow_def_of_pos hr.1,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,mul_comm]]
  unfold regularPart
  rw [integral_sub hf ht,integral_mul_const,hu.2]
  push_cast
  have hx : 1-(a:ℂ) ≠ 0 := sub_ne_zero.mpr hn.symm
  field_simp
  ring
end Farhi.Paper.Disk
end

/- Grouping -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

open scoped ArithmeticFunction.Omega
def part (β a : ℝ) (n : ℕ) (t : ℝ) := dTerm a t n*(1+t*Continued.T β t)

theorem series_int (β : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (hr : admissible r) :
    HasSum (fun n => ∫ t in Ioc (0:ℝ) r, part β a n t)
      (∫ t in Ioc (0:ℝ) r, initial β a t) := by
  let f := fun n t => dTerm a t n * |1+t*Continued.T β t|
  have hi := (origin β ha hr).1
  have he (t : ℝ) (ht : 0 < t) := dTerm_summable ha.1.le ha.2.le ht
  apply hasSum_integral_of_dominated_convergence f
  · intro n
    unfold part dTerm Continued.T Odd.H
    fun_prop
  · intro n
    apply ae_of_all
    intro t
    rw [part,Real.norm_eq_abs,abs_mul,abs_of_nonneg (dTerm_nonneg ha.1.le t n)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (he t ht.1).mul_right _
  · apply IntegrableOn.congr_fun hi.abs _ measurableSet_Ioc
    intro t ht
    change |initial β a t| = ∑' n, dTerm a t n*|1+t*Continued.T β t|
    rw [tsum_mul_right,initial,abs_mul,abs_of_nonneg (show 0 ≤ dirichlet a t from
      tsum_nonneg fun n => dTerm_nonneg ha.1.le _ _)]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (he t ht.1).hasSum.mul_right _

theorem part_int (β a : ℝ) (_hr : admissible r) (n : ℕ) :
    (∫ t in Ioc (0:ℝ) r, part β a n t) = test r β 0 0 n * a^Ω n := by
  rw [test,integral_Ioc_eq_integral_Ioo,← integral_div,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  by_cases hn : n = 0
  · simp [part,hn,dTerm_zero a ht.1]
  have hp : (0:ℝ) < n := by positivity
  have he : (n:ℝ)^(-(1+t)) = exp (-(Paper.L n)*t)/n := by
    rw [rpow_def_of_pos hp,Paper.L,show log n * -(1+t) = -log n*t+ -log n by ring,
      exp_add,exp_neg (log n),exp_log hp,div_eq_mul_inv]
  simp only [part,dTerm,he,Continued.T,zero_mul,sub_zero,zero_div,add_zero]
  ring

def co (r β : ℝ) (k : ℕ) := sequence (test r β 0 0) k - 1

theorem initial_series (β : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (hr : admissible r) :
    HasSum (fun k : ℕ => (co r β k:ℂ)*(a:ℂ)^k) (continued r β a) := by
  have hu := (series_int β ha hr).tsum_fiberwise (fun n => Ω n)
  have hv : HasSum (fun k => sequence (test r β 0 0) k * a^k)
      (∫ t in Ioc (0:ℝ) r, initial β a t) := by
    apply hu.congr_fun
    intro k
    rw [sequence,value,← tsum_mul_right]
    change _ = ∑' n : layer k, ∫ t in Ioc (0:ℝ) r, part β a n.val t
    apply tsum_congr
    intro n
    rw [part_int β a hr,show Ω n.val = k from n.property]
  have hs := Complex.hasSum_ofReal.mpr (hv.sub (hasSum_geometric_of_lt_one ha.1.le ha.2))
  rw [(origin β ha hr).2]
  apply hs.congr_fun
  intro k
  unfold co
  push_cast; ring
end Farhi.Paper.Disk
end

/- Identify -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

def zeroOn (f : ℕ → ℂ) :=
  ∀ x ∈ Ioo (0:ℝ) 1, HasSum (fun n => f n*(x:ℂ)^n) 0

theorem head {f : ℕ → ℂ} (h : zeroOn f) : f 0 = 0 := by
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
  have he : g =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hy
    exact (h _ ⟨hx,hy⟩).tsum_eq
  have h0 := tendsto_nhds_unique hv (tendsto_const_nhds.congr' he.symm)
  have hh : g 0 = f 0 := by
    unfold g
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  exact hh.symm.trans h0

theorem tail {f : ℕ → ℂ} (h : zeroOn f) : zeroOn (fun n => f (n+1)) := by
  intro x hx
  have hi := (hasSum_nat_add_iff' 1).mpr (h x hx)
  have hv : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hh := hi.mul_right (x:ℂ)⁻¹
  simp only [Finset.sum_range_one,head h,zero_mul,sub_zero] at hh
  apply hh.congr_fun
  intro n
  rw [pow_succ]
  field_simp

theorem identify {f : ℕ → ℂ} (h : zeroOn f) (n : ℕ) : f n = 0 := by
  induction n generalizing f with
  | zero => exact head h
  | succ n ih => exact ih (tail h)
end Farhi.Paper.Disk
end

/- DiskSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Disk
open OddProof
variable {z w : ℂ} {a x y s t r β : ℝ}

open scoped NNReal

theorem disk_series (β : ℝ) (hr : admissible r) (hz : ‖z‖ < 2) :
    HasSum (fun k : ℕ => (co r β k:ℂ)*z^k) (continued r β z) := by
  obtain ⟨R,hR,h2⟩ := exists_between (show max ‖z‖ 1 < 2 from max_lt hz (by norm_num))
  obtain ⟨hz',h1⟩ := max_lt_iff.mp hR
  have hp : 0 < R := by linarith
  let ρ : ℝ≥0 := ⟨R,hp.le⟩
  let f := continued r β
  have hd : DifferentiableOn ℂ f (closedBall 0 (ρ:ℝ)) :=
    (analytic β hr).mono (closedBall_subset_ball h2)
  have hh := hd.hasFPowerSeriesOnBall (show 0 < ρ from hp)
  let p := cauchyPowerSeries f 0 (ρ:ℝ)
  let c := fun k => (p k) (fun _ => (1:ℂ))
  have hs (v : ℂ) (hv : ‖v‖ < R) : HasSum (fun n => c n*v^n) (f v) := by
    have hm : v ∈ eball (0:ℂ) (ρ:ENNReal) := by
      rw [Metric.eball_coe,mem_ball,dist_zero_right]; exact hv
    have hi := hh.hasSum_sub hm
    rw [sub_zero] at hi
    apply hi.congr_fun
    intro n
    have he := (p n).map_smul_univ (fun _ => v) (fun _ => (1:ℂ))
    simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    exact (mul_comm _ _).trans he.symm
  have hu : zeroOn (fun n => c n-(co r β n:ℂ)) := by
    intro x hx
    have hw : ‖(x:ℂ)‖ < R := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]; exact hx.2.trans h1
    have he := (hs x hw).sub (initial_series β hx hr)
    change HasSum _ (f x-f x) at he
    rw [sub_self] at he
    exact he.congr_fun fun n => sub_mul _ _ _
  apply (hs z hz').congr_fun
  intro n
  rw [sub_eq_zero.mp (identify hu n)]

theorem formula (β : ℝ) (hr : admissible r) : Continued.Formula β r := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num :
    (1:ℝ)<2))] with x hx hx'
  have h : x ∈ Ioo (1:ℝ) 2 := ⟨hx',hx⟩
  obtain ⟨hi,he⟩ := agreement β hr h
  have hz : ‖(x:ℂ)‖ < 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [h.1] : 0 < x)]; exact h.2
  have hs := disk_series β hr hz
  rw [he] at hs
  have ha : HasSum (fun n => co r β n*x^n) (Continued.D r β x) := by
    apply Complex.hasSum_ofReal.mp
    exact hs.congr_fun fun n => by push_cast; rfl
  exact ⟨hi,ha.tsum_eq⟩

theorem continuation (β : ℝ) : Continued.Continuation β :=
  eventually_admissible.mono (fun _ hr => formula β hr)

theorem lemma13 (β : ℝ) : Laplace.Pole β :=
  Continued.lemma13_real (continuation β)

theorem theorem2 : Theorem2 ∧ WeightedCorollary3 :=
  Continued.theorem2 (fun β _ => continuation β)
end Farhi.Paper.Disk
end

#print axioms Farhi.Paper.Disk.F_one
#print axioms Farhi.Paper.Disk.numerator_one
#print axioms Farhi.Paper.Disk.analytic
#print axioms Farhi.Paper.Disk.cont_eq
#print axioms Farhi.Paper.Disk.real_leading
#print axioms Farhi.Paper.Disk.real_atom
#print axioms Farhi.Paper.Disk.real_e
#print axioms Farhi.Paper.Disk.real_F
#print axioms Farhi.Paper.Disk.real_start
#print axioms Farhi.Paper.Disk.real_reg
#print axioms Farhi.Paper.Disk.real_kernel
#print axioms Farhi.Paper.Disk.agreement
#print axioms Farhi.Paper.Disk.odd_wide
#print axioms Farhi.Paper.Disk.all_wide
#print axioms Farhi.Paper.Disk.sum_wide
#print axioms Farhi.Paper.Disk.dirichlet_wide
#print axioms Farhi.Paper.Disk.origin
#print axioms Farhi.Paper.Disk.series_int
#print axioms Farhi.Paper.Disk.part_int
#print axioms Farhi.Paper.Disk.initial_series
#print axioms Farhi.Paper.Disk.head
#print axioms Farhi.Paper.Disk.tail
#print axioms Farhi.Paper.Disk.identify
#print axioms Farhi.Paper.Disk.disk_series
#print axioms Farhi.Paper.Disk.formula
#print axioms Farhi.Paper.Disk.continuation
#print axioms Farhi.Paper.Disk.lemma13
#print axioms Farhi.Paper.Disk.theorem2
