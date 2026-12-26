import BinaryCells
import Farhi.OddEuler

/- RegularPart -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

/- Subtract the integral over each unit interval before differentiating ζ(1+t). -/
def kernel (t x : ℝ) := x^(-(1+t))
def change (t x : ℝ) := -log x * kernel t x
def rate (a : ℝ) := 5*a^(-(3/2:ℝ))
def rem (a t : ℝ) := ∫ x in a..a+1, kernel t a-kernel t x

theorem dk (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun v => kernel v x) (change t x) t := by
  unfold change kernel
  convert HasDerivAt.const_rpow hx (((hasDerivAt_id' t).const_add 1).neg) using 1
  simp only [Pi.neg_apply]; ring

theorem dx (hx : 0 < x) (t : ℝ) :
    HasDerivAt (change t) (((1+t)*log x-1)*x^(-(1+t)-1)) x := by
  unfold change kernel
  convert ((Real.hasDerivAt_log hx.ne').neg.fun_mul
    (Real.hasDerivAt_rpow_const (p := -(1+t)) (Or.inl hx.ne'))) using 1
  simp only [Pi.neg_apply]; rw [rpow_sub_one hx.ne']; field_simp; ring

theorem dx_bound (ha : 1 ≤ a) (hx : a ≤ x) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖deriv (change t) x‖ ≤ rate a := by
  have hp : 0 < a := by linarith
  have hp' := hp.trans_le hx
  have h1 := ha.trans hx
  have ht0 := ht.1
  have ht1 := ht.2
  have hl := log_nonneg h1
  have he := log_le_rpow_div hp'.le (show (0:ℝ) < 1/2 by norm_num)
  have h2 := Real.one_le_rpow h1 (show (0:ℝ) ≤ 1/2 by norm_num)
  have hu : |(1+t)*log x-1| ≤ 5*x^((1:ℝ)/2) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [(dx hp' t).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hp' _)]
  refine (mul_le_mul hu (rpow_le_rpow_of_exponent_le h1
    (by linarith : -(1+t)-1 ≤ (-2:ℝ))) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← rpow_add hp',show (1:ℝ)/2 + -2 = -(3/2:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hx (by norm_num)) (by norm_num)

theorem diff_bound (ha : 1 ≤ a) (hx : x ∈ Icc a (a+1)) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖change t a-change t x‖ ≤ rate a := by
  have hp : 0 < a := by linarith
  have h := (convex_Icc a (a+1)).norm_image_sub_le_of_norm_deriv_le
    (f := change t) (fun v hv => (dx (hp.trans_le hv.1) t).differentiableAt)
    (fun _ hv => dx_bound ha hv.1 ht) hx (show a ∈ Icc a (a+1) by simp)
  apply h.trans
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.1)]
  exact mul_le_of_le_one_right (by unfold rate; positivity) (by linarith [hx.2])

theorem integrable (ha : 1 ≤ a) (t : ℝ) :
    IntervalIntegrable (kernel t) volume a (a+1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith : a ≤ a+1)]
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  exact (Real.hasDerivAt_rpow_const (p := -(1+t)) (Or.inl hp.ne')).continuousAt.continuousWithinAt

theorem lip (ha : 1 ≤ a) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖rem a t-rem a s‖ ≤ rate a * ‖t-s‖ := by
  have hp : 0 < a := by linarith
  have hi (v : ℝ) : IntervalIntegrable (fun x => kernel v a-kernel v x) volume a (a+1) :=
    (intervalIntegrable_const (c := kernel v a)).sub (integrable ha v)
  rw [rem,rem,← intervalIntegral.integral_sub (hi t) (hi s)]
  have hb (x : ℝ) (hx : x ∈ uIoc a (a+1)) :
      ‖(kernel t a-kernel t x)-(kernel s a-kernel s x)‖ ≤ rate a * ‖t-s‖ := by
    rw [uIoc_of_le (by linarith : a ≤ a+1)] at hx
    have hd (v : ℝ) := (dk hp v).sub (dk (hp.trans hx.1) v)
    apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := fun v => kernel v a-kernel v x) (fun v _ => (hd v).differentiableAt) _ hs ht
    intro v hv
    erw [(hd v).deriv]
    exact diff_bound ha (Ioc_subset_Icc_self hx) hv
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
end Farhi.Paper.Normalizer
end

/- Constant -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

def part (t : ℝ) := ∑' n : ℕ, rem (n+1) t
def bound := ∑' n : ℕ, rate (n+1)

theorem summable_rate : Summable (fun n : ℕ => rate (n+1)) := by
  have hp := summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)
  simpa [rate] using ((summable_nat_add_iff 1).mpr hp).mul_left 5

theorem at_zero (ha : 1 ≤ a) :
    rem a 0 = 1/a - (log (a+1)-log a) := by
  have hp : 0 < a := by linarith
  rw [rem,intervalIntegral.integral_sub intervalIntegrable_const (integrable ha 0),
    intervalIntegral.integral_const]
  simp only [kernel,add_zero,rpow_neg_one,add_sub_cancel_left,one_smul]
  rw [integral_inv_of_pos hp (by linarith),log_div (by positivity) hp.ne',one_div]

theorem value_zero : HasSum (fun n : ℕ => rem (n+1) 0) γ := by
  have hn (n : ℕ) : 0 ≤ rem (n+1) 0 := by
    rw [at_zero (by simp),sub_nonneg,← log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have hh (N : ℕ) : ∑ n ∈ Finset.range N, rem (n+1) 0 =
      (harmonic N : ℝ) - log ((N:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,at_zero (by simp),harmonic_succ]
      push_cast
      ring
  simp_rw [hh]
  exact tendsto_harmonic_sub_log_add_one

theorem summable (ht : t ∈ Icc (0:ℝ) 1) : Summable (fun n : ℕ => rem (n+1) t) := by
  have hd : Summable (fun n : ℕ => rem (n+1) t - rem (n+1) 0) :=
    (summable_rate.mul_right ‖t-0‖).of_norm_bounded
      (fun n => lip (by simp) ht (by simp))
  simpa only [Pi.add_apply,sub_add_cancel] using hd.add value_zero.summable

theorem part_bound (ht : t ∈ Icc (0:ℝ) 1) : |part t - γ| ≤ bound*t := by
  rw [part,← value_zero.tsum_eq,← (summable ht).tsum_sub value_zero.summable,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((summable ht).sub value_zero.summable).norm).trans ?_
  rw [bound,← tsum_mul_right]
  apply Summable.tsum_le_tsum _ ((summable ht).sub value_zero.summable).norm (summable_rate.mul_right _)
  intro n
  simpa only [Pi.sub_apply,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using
    lip (show 1 ≤ (n:ℝ)+1 by simp) ht (show (0:ℝ) ∈ Icc 0 1 by simp)

theorem positive_formula (ha : 1 ≤ a) (ht : 0 < t) :
    rem a t = kernel t a - (a^(-t)-(a+1)^(-t))/t := by
  have hp : 0 < a := by linarith
  rw [rem,intervalIntegral.integral_sub intervalIntegrable_const (integrable ha t),
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
  unfold kernel
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le (by linarith)]; simp [hp]⟩),
    show -(1+t)+1 = -t by ring]
  field_simp
  ring
end Farhi.Paper.Normalizer
end

/- Slope -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

theorem rem_diff (ha : 1 ≤ a) (ht : 0 < t) : DifferentiableAt ℝ (rem a) t := by
  have hp : 0 < a := by linarith
  have he : rem a =ᶠ[𝓝 t] fun u => kernel u a - (a^(-u)-(a+1)^(-u))/u := by
    filter_upwards [lt_mem_nhds ht] with u hu using positive_formula ha hu
  have hh := (hasDerivAt_id' t).neg
  exact ((dk hp t).differentiableAt.sub
    (((HasDerivAt.const_rpow hp hh).differentiableAt.sub
      (HasDerivAt.const_rpow (by positivity : 0 < a+1) hh).differentiableAt).div
      differentiableAt_id ht.ne')).congr_of_eventuallyEq he

theorem part_derivative (ht : t ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ part t ∧ |deriv part t| ≤ bound := by
  have ha := Ioo_subset_Icc_self ht
  have hs (n : ℕ) : Tendsto (slope (rem (n+1)) t) (𝓝[≠] t)
      (𝓝 (deriv (rem (n+1)) t)) :=
    hasDerivAt_iff_tendsto_slope.mp (rem_diff (by simp) ht.1).hasDerivAt
  have hl : ∀ᶠ z in 𝓝[≠] t, ∀ n : ℕ, ‖slope (rem (n+1)) t z‖ ≤ rate (n+1) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),self_mem_nhdsWithin]
      with z hz hn n
    have hn' : z ≠ t := hn
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn'))]
    exact lip (by simp) hz ha
  have h := tendsto_tsum_of_dominated_convergence (f := fun z (n : ℕ) => slope (rem (n+1)) t z)
    (g := fun n : ℕ => deriv (rem (n+1)) t) summable_rate hs hl
  have hd : HasDerivAt part (∑' n : ℕ, deriv (rem (n+1)) t) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine h.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with z hz
    simp only [slope_def_field,part,tsum_div_const,(summable hz).tsum_sub (summable ha)]
  have hb (n : ℕ) : ‖deriv (rem (n+1)) t‖ ≤ rate (n+1) :=
    le_of_tendsto (hs n).norm (hl.mono fun _ h => h n)
  have hi := summable_rate.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum hb summable_rate)

theorem zeta (ht : t ∈ Ioc (0:ℝ) 1) :
    (∑' n : ℕ, (n:ℝ)^(-(1+t))) = 1/t + part t := by
  have hp := ht.1
  let f := fun n : ℕ => (n:ℝ)^(-(1+t))
  have hf0 : f 0 = 0 := by simp only [f,Nat.cast_zero,Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
  have hf : Summable f := summable_nat_rpow.mpr (by linarith)
  let g := fun n : ℕ => ((n:ℝ)+1)^(-t)
  have he (N : ℕ) : ∑ n ∈ Finset.range N, f (n+1) = (1-g N)/t +
      ∑ n ∈ Finset.range N, rem (n+1) t := by
    have hg (n : ℕ) : f (n+1) = (g n-g (n+1))/t + rem (n+1) t := by
      rw [positive_formula (by simp) hp]
      simp only [f,g,kernel,Nat.cast_add,Nat.cast_one]
      ring
    simp_rw [hg,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_range_sub']
    simp [g]
  have ht' : Tendsto g atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hx := ((ht'.const_sub 1).div_const t).add
    ((summable (Ioc_subset_Icc_self ht)).hasSum.tendsto_sum_nat)
  have hh := ((summable_nat_add_iff 1).mpr hf).hasSum.tendsto_sum_nat
  simp_rw [he] at hh
  have ho := tendsto_nhds_unique hh hx
  change ∑' n, f n = _
  rw [hf.tsum_eq_zero_add,hf0,zero_add,ho,sub_zero]
  rfl
end Farhi.Paper.Normalizer
end

/- Zeta -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

theorem split_odd (ht : 0 < t) :
    oddZ t = (∑' n : ℕ, (n : ℝ) ^ (-(1 + t))) * (1 - (2 : ℝ) ^ (-(1 + t))) := by
  let f := fun n : ℕ => (n : ℝ) ^ (-(1 + t))
  have h : Function.Injective (fun k : ℕ => 2 * k) := by
    intro k l h
    dsimp only at h
    omega
  have he : Summable (fun k : ℕ => f (2 * k)) := (Real.summable_nat_rpow.mpr (by linarith : -(1+t) < -1)).comp_injective h
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    (oddTerm_summable ht).congr (oddTerm_eq t)
  have hev : (∑' k : ℕ, f (2 * k)) = (2 : ℝ) ^ (-(1 + t)) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp [f, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (k : ℝ))]
  have hs := tsum_even_add_odd (f := f) he ho
  rw [hev] at hs
  have hodd : oddZ t = ∑' k : ℕ, f (2 * k + 1) := tsum_congr (oddTerm_eq t)
  rw [← hodd] at hs
  change oddZ t = (∑' n : ℕ, f n) * _
  linarith


def denom (t : ℝ) := (2-exp (-(b*t)))*(1+t*part t)
def W (t : ℝ) := 1/(2*oddZ t)
def errorC := 3+6*bound

theorem denom_eq (ht : t ∈ Ioc (0:ℝ) 1) : denom t = 2*t*oddZ t := by
  have hp := ht.1
  have he : (2:ℝ)^(-(1+t)) = exp (-(b*t))/2 := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      show log 2* -(1+t) = -(b*t) + -log 2 by unfold b; ring,
      exp_add,exp_neg (log 2),exp_log (by norm_num),div_eq_mul_inv]
  rw [denom,split_odd hp,zeta ht,he]
  field_simp

theorem bound_nn : 0 ≤ bound := tsum_nonneg fun _ => by unfold rate; positivity

theorem error_pos : 0 < errorC := by have := bound_nn; unfold errorC; positivity

theorem part_pos (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ part t := by
  apply tsum_nonneg
  intro n
  rw [rem,intervalIntegral.integral_of_le (by linarith : (n:ℝ)+1 ≤ (n:ℝ)+1+1)]
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  exact sub_nonneg.mpr (rpow_le_rpow_of_nonpos (by positivity) hx.1.le (by linarith [ht.1]))

theorem part_top (ht : t ∈ Ioc (0:ℝ) 1) : part t ≤ γ+bound*t ∧ part t ≤ 1+bound := by
  have hh := (abs_le.mp (part_bound (Ioc_subset_Icc_self ht))).2
  have he : γ < 1 := eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have hb := mul_le_of_le_one_right bound_nn ht.2
  constructor <;> linarith

theorem gamma_pos : 0 < γ := lt_trans (by norm_num : (0:ℝ) < 1/2) one_half_lt_eulerMascheroniConstant
theorem kappa_pos : 0 < κ := add_pos gamma_pos b_pos
theorem kappa_small : κ ≤ 2 := by
  unfold κ γ; linarith [eulerMascheroniConstant_lt_two_thirds,Binary.b_one]

theorem denom_bounds (ht : t ∈ Ioc (0:ℝ) 1) : 1 ≤ denom t ∧ denom t ≤ 1+κ*t+errorC*t^2 := by
  have hb := b_pos
  have hp := ht.1
  have hp' := part_pos ht
  have hh : exp (-(b*t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hp).le)
  have h0 : 2-exp (-(b*t)) ≤ 1+b*t := by linarith [add_one_le_exp (-(b*t))]
  have hn := bound_nn
  rw [denom]
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 1+t*part t)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (part_top ht).1 hp.le
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul Binary.b_one (part_top ht).2 hp' zero_le_one)
    (sq_nonneg t)
  unfold κ errorC
  linarith only [h1,h2,sq_nonneg t,mul_nonneg hn (sq_nonneg t)]
end Farhi.Paper.Normalizer
end

/- Quotient -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

theorem dexp (t : ℝ) :
    HasDerivAt (fun u => 2-exp (-(b*u))) (b*exp (-(b*t))) t := by
  convert ((((hasDerivAt_id' t).const_mul b).neg.exp).const_sub 2) using 1
  simp only [Pi.neg_apply]; ring

theorem ddenom (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt denom (b*exp (-(b*t))*(1+t*part t) +
      (2-exp (-(b*t)))*(part t+t*deriv part t)) t := by
  have h := (part_derivative ht).1.hasDerivAt
  have hh := (dexp t).fun_mul (((hasDerivAt_id' t).fun_mul h).const_add 1)
  simpa only [one_mul,denom] using hh

theorem denom_slope (ht : t ∈ Ioo (0:ℝ) 1) : deriv denom t ≤ κ + errorC*t := by
  have ha := Ioo_subset_Ioc_self ht
  have hp := ht.1
  have hb := b_pos
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hp).le)
  have ha1 : b*exp (-(b*t))*(1+t*part t) ≤ b + t*(1+bound) := by
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_of_le_one_right hb.le he)
      ((mul_le_of_le_one_left (mul_nonneg hp.le (part_pos ha))
        ((mul_le_of_le_one_right hb.le he).trans Binary.b_one)).trans
        (mul_le_mul_of_nonneg_left (part_top ha).2 hp.le))
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (part_derivative ht).2).2 hp.le
  have h2 := mul_le_of_le_one_right bound_nn ht.2.le
  have hv : part t+t*deriv part t ≤ 1+2*bound := by linarith [(part_top ha).2]
  have hn : 0 ≤ 1-exp (-(b*t)) := sub_nonneg.mpr he
  have he' : 1-exp (-(b*t)) ≤ t := by
    linarith [add_one_le_exp (-(b*t)),mul_le_mul_of_nonneg_right Binary.b_one hp.le]
  have h3 := mul_le_mul_of_nonneg_right he' (show 0 ≤ 1+2*bound by have := bound_nn; positivity)
  have hh := (mul_le_mul_of_nonneg_left hv hn).trans h3
  rw [(ddenom ht).deriv]
  unfold κ errorC
  linarith only [ha1,hh,h1,(part_top ha).1,hp,mul_nonneg bound_nn hp.le]

theorem W_value (ht : t ∈ Ioc (0:ℝ) 1) : W t = t/denom t := by
  have hp := ht.1
  rw [W,denom_eq ht]
  have := oddZ_pos hp
  field_simp

theorem W_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv W t = 1 / denom t - t * deriv denom t / (denom t)^2 := by
  have hp := zero_lt_one.trans_le (denom_bounds (Ioo_subset_Ioc_self ht)).1
  have h : W =ᶠ[𝓝 t] (fun u => u/denom u) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using W_value (Ioo_subset_Ioc_self hu)
  have hh := (hasDerivAt_id' t).div (ddenom ht).differentiableAt.hasDerivAt hp.ne'
  rw [h.deriv_eq]
  erw [hh.deriv]
  field_simp

theorem W_bounds (ht : t ∈ Ioo (0:ℝ) 1) :
    1-κ*t-errorC*t^2 ≤ W t/t ∧ W t/t ≤ 1 ∧
    -(κ+errorC*t)*t ≤ deriv W t - W t/t := by
  have hp := ht.1
  have ha := Ioo_subset_Ioc_self ht
  obtain ⟨hl,hu⟩ := denom_bounds ha
  have hd := zero_lt_one.trans_le hl
  have he : W t/t = 1/denom t := by rw [W_value ha]; field_simp
  rw [he,W_deriv ht,sub_right_comm (1/denom t),sub_self,zero_sub]
  refine ⟨?_,(div_le_one hd).mpr hl,?_⟩
  · apply le_trans (b := 2-denom t) (by linarith)
    rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (denom t-1)]
  · have hq : 0 < κ + errorC*t := by have := kappa_pos; have := error_pos; positivity
    rw [neg_mul,neg_le_neg_iff,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (denom_slope ht) hp.le).trans
      ((mul_comm _ _).trans_le (le_mul_of_one_le_right (by positivity) (by nlinarith)))
end Farhi.Paper.Normalizer
end

/- Combine -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Normalizer
variable {x a t s : ℝ}

theorem algebra {H u v m A X : ℝ} (ht : 0 < t)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hl : 1-κ*t-errorC*t^2 ≤ u)
    (hv : -(κ+errorC*t)*t ≤ v) (hm : 1+t*X ≤ m)
    (h0 : 0 ≤ A) (ha : A ≤ 1+14*t*H^2) (hx : X ≤ 6*H^2) :
    1+t*X-2*((κ+errorC*t)*t)-20*((κ+errorC*t)*t)*t*H^2 ≤ u*m+v*A := by
  let a := (κ+errorC*t)*t
  have hn : 0 ≤ a := by have := kappa_pos; have := error_pos; unfold a; positivity
  have hb : 1-u ≤ a := by unfold a; linarith
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hx hb
    (sub_nonneg.mpr hu') (by positivity)) ht.le
  have h1 := mul_le_mul_of_nonneg_left hm hu
  have h2 := mul_le_mul_of_nonneg_right hv h0
  have h3 := mul_le_mul_of_nonneg_left ha hn
  unfold a at he h3 hb
  linarith only [h1,h2,h3,he,hb]

theorem absorb {H Z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hh : 10000 ≤ H) :
    1+t*(Z-(50+22*errorC)*t*H^2) ≤
    1+t*(Z+2*κ-4*t*H)-2*((κ+errorC*t)*t)-20*((κ+errorC*t)*t)*t*H^2 := by
  have hp := ht.1
  have he := error_pos
  have h1 := mul_le_mul_of_nonneg_right (show H ≤ H^2 by nlinarith) (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ H^2 by nlinarith)
    (show 0 ≤ errorC*t^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right kappa_small (mul_nonneg (sq_nonneg t) (sq_nonneg H))
  have h4 := mul_le_mul_of_nonneg_left ht.2.le
    (show 0 ≤ errorC*t^2*H^2 by positivity)
  linarith only [h1,h2,h3,h4,mul_nonneg (sq_nonneg t) (sq_nonneg H)]

theorem decay (ht : 0 < t) (hh : 10000 ≤ Odd.H t) :
    (50+22*errorC)*t*(Odd.H t)^2 ≤ 24*(50+22*errorC)/(Odd.H t)^2 := by
  have hp : 0 < Odd.H t := by linarith
  have h := pow_div_factorial_le_exp (Odd.H t) hp.le 4
  rw [show exp (Odd.H t) = 1/t by rw [Odd.H,exp_neg,exp_log ht,one_div]] at h
  norm_num [Nat.factorial] at h
  have he : 0 < 50+22*errorC := by have := error_pos; positivity
  field_simp at h ⊢
  linarith
end Farhi.Paper.Normalizer
end

/- BinaryD -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

def D (α : ℝ) (j : ℕ) (t : ℝ) :=
  deriv Normalizer.W t * C α j t - Normalizer.W t * deriv (B α (j+1)) t

def loss := 24*(50+22*Normalizer.errorC)

theorem loss_pos : 0 < loss := by have := Normalizer.error_pos; unfold loss; positivity

theorem D_lower {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (ht : t ∈ Ioc 0 (exp (-10000))) (he : (j:ℝ) ≤ exp (2*Odd.H t)/b)
    (hm : c*Odd.H t ≤ margin α ((j:ℝ)+1) (Odd.H t)) :
    1+t*(binaryTerm α (Odd.H t)+c/4*allowance (b*j*t) (Odd.H t)-loss/(Odd.H t)^2)
      ≤ exp (b*j*t)*D α j t := by
  let H := Odd.H t
  let x := b*j*t
  let r := c/4*allowance x H
  let Z := binaryTerm α H+r
  let X := Z+2*κ-4*t*H
  have hp := ht.1
  have hh : 10000 ≤ H := largeH hp ht.2
  have hh' : 0 < H := by linarith
  have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨hp,ht.2.trans_lt (exp_lt_one_iff.mpr (by norm_num))⟩
  have hb := b_pos
  have hM : 1+t*X ≤ exp x*M α j t := by
    unfold X Z r
    linarith only [M_uniform hc ha ha' hp hh hm]
  have hr : r ≤ H^2 := by
    unfold r allowance
    split
    · rw [← mul_assoc]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [min_le_right x (1:ℝ)]
    · simp; positivity
  have hx : X ≤ 6*H^2 := by
    unfold X Z
    rw [add_right_comm (binaryTerm α H) r,← lead_id α hh']
    have hg := lead_upper ha ha' hh
    nlinarith [mul_le_mul_of_nonneg_left (show lead α H - 1 ≤ 4*H by linarith) hb.le,b_one]
  have hpW : 0 ≤ Normalizer.W t/t := by
    have hz := oddZ_pos hp
    unfold Normalizer.W; positivity
  have hpC : 0 ≤ exp x*C α j t :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (B_step ha ha' ht j).le)
  obtain ⟨h₁,h₂,h₃⟩ := Normalizer.W_bounds ht1
  have hd := Normalizer.algebra hp hpW h₂ h₁ h₃ hM hpC (C_upper ha ht he) hx
  have h4 := Normalizer.absorb (Z := Z) ht1 hh
  have h5 := Normalizer.decay hp hh
  change 1+t*(Z-loss/H^2) ≤ exp x*D α j t
  refine le_trans (b := 1+t*(Z-(50+22*Normalizer.errorC)*t*H^2)) ?_ (le_trans h4 (hd.trans_eq ?_))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left h5 _) hp.le) _
  · unfold D M
    field_simp
    ring

theorem main_binary (ht : t ∈ Ioc 0 (exp (-10000))) (he : (j:ℝ) ≤ exp (2*Odd.H t)/b) :
    1-rho (b*j*t) ≤ exp (b*j*t)*C 0 j t ∧
    exp (b*j*t)*C 0 j t ≤ 1+14*t*(Odd.H t)^2 ∧
    1+t*(2*b*(Odd.H t-log (Odd.H t))+beta0+allowance (b*j*t) (Odd.H t)/4-loss/(Odd.H t)^2)
      ≤ exp (b*j*t)*D 0 j t := by
  refine ⟨C_lower le_rfl (by norm_num) ht j,C_upper le_rfl ht he,?_⟩
  have hm : 1*Odd.H t ≤ margin 0 ((j:ℝ)+1) (Odd.H t) := by
    unfold margin; linarith [largeH ht.1 ht.2]
  have hd := D_lower zero_lt_one le_rfl le_rfl (by norm_num) ht he hm
  simp only [binaryTerm,mul_zero,zero_mul,add_zero] at hd
  linarith only [hd]
end Farhi.Paper.Binary
end

/- LemmaTen -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

theorem lemma10 :
    Two (B 0) (exp (-10000)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioc (0:ℝ) (exp (-10000)), ∀ j : ℕ, (j:ℝ) ≤ t^(-2:ℝ)/b →
      1-rho (b*j*t) ≤ exp (b*j*t)*C 0 j t ∧
      exp (b*j*t)*C 0 j t ≤ 1+14*t*(Odd.H t)^2 ∧
      1+t*(2*b*(Odd.H t-log (Odd.H t))+beta0+allowance (b*j*t) (Odd.H t)/4-K/(Odd.H t)^2)
        ≤ exp (b*j*t)*D 0 j t := by
  refine ⟨binary_law le_rfl (by norm_num) le_rfl,loss,loss_pos,fun t ht j hj => main_binary ht ?_⟩
  rw [rpow_def_of_pos ht.1,show log t * -2 = 2*Odd.H t by unfold Odd.H; ring] at hj
  exact hj

def sigma (α : ℝ) := (1+min 2 (2/α))/2

theorem range (ha : 0 < α) (ha' : α < 2) :
    1 < sigma α ∧ sigma α ≤ 2 ∧ α*sigma α < 2 := by
  have hp := lt_min (show (1:ℝ) < 2 by norm_num) ((lt_div_iff₀ ha).mpr (by linarith : 1*α < 2))
  have hl := (le_div_iff₀ ha).mp (min_le_right (2:ℝ) (2/α))
  unfold sigma
  refine ⟨by linarith,by linarith [min_le_left (2:ℝ) (2/α)],by linarith⟩

theorem modified (ha : 0 < α) (ha' : α < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : ℕ, (j:ℝ) ≤ t^(-sigma α)/b →
      1-rho (b*j*t) ≤ exp (b*j*t)*C α j t ∧
      exp (b*j*t)*C α j t ≤ 1+14*t*(Odd.H t)^2 ∧
      1+t*(binaryTerm α (Odd.H t)+c*allowance (b*j*t) (Odd.H t)-loss/(Odd.H t)^2)
        ≤ exp (b*j*t)*D α j t := by
  obtain ⟨hs,h1,h2⟩ := range ha ha'
  obtain ⟨c,hc,hm⟩ := margin_eventual ha.le hs h2
  have hv : Tendsto Odd.H (𝓝[>] (0:ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hw := lt_min hc zero_lt_one
  refine ⟨min c 1/4,by positivity,?_⟩
  filter_upwards [hv.eventually hm,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-10000)))] with t hg ht' ht'' j hj
  have ht : t ∈ Ioc (0:ℝ) (exp (-10000)) := ⟨ht',(show t < exp (-10000) from ht'').le⟩
  have hh := largeH ht.1 ht.2
  rw [rpow_def_of_pos ht.1,show log t * -sigma α = sigma α * Odd.H t by unfold Odd.H; ring] at hj
  have hb := b_pos
  have he : (j:ℝ) ≤ exp (2*Odd.H t)/b := hj.trans
    (div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h1 (by linarith))) hb.le)
  refine ⟨C_lower ha.le ha'.le ht j,C_upper ha.le ht he,D_lower hw (min_le_right _ _) ha.le
    ha'.le ht he ?_⟩
  exact (mul_le_mul_of_nonneg_right (min_le_left c 1) (by linarith : 0 ≤ Odd.H t)).trans (hg j hj)
end Farhi.Paper.Binary
end

#print axioms Farhi.Paper.Normalizer.dk
#print axioms Farhi.Paper.Normalizer.dx
#print axioms Farhi.Paper.Normalizer.dx_bound
#print axioms Farhi.Paper.Normalizer.diff_bound
#print axioms Farhi.Paper.Normalizer.integrable
#print axioms Farhi.Paper.Normalizer.lip
#print axioms Farhi.Paper.Normalizer.summable_rate
#print axioms Farhi.Paper.Normalizer.at_zero
#print axioms Farhi.Paper.Normalizer.value_zero
#print axioms Farhi.Paper.Normalizer.summable
#print axioms Farhi.Paper.Normalizer.part_bound
#print axioms Farhi.Paper.Normalizer.positive_formula
#print axioms Farhi.Paper.Normalizer.rem_diff
#print axioms Farhi.Paper.Normalizer.part_derivative
#print axioms Farhi.Paper.Normalizer.zeta
#print axioms Farhi.Paper.Normalizer.split_odd
#print axioms Farhi.Paper.Normalizer.denom_eq
#print axioms Farhi.Paper.Normalizer.bound_nn
#print axioms Farhi.Paper.Normalizer.error_pos
#print axioms Farhi.Paper.Normalizer.part_pos
#print axioms Farhi.Paper.Normalizer.part_top
#print axioms Farhi.Paper.Normalizer.gamma_pos
#print axioms Farhi.Paper.Normalizer.kappa_pos
#print axioms Farhi.Paper.Normalizer.kappa_small
#print axioms Farhi.Paper.Normalizer.denom_bounds
#print axioms Farhi.Paper.Normalizer.dexp
#print axioms Farhi.Paper.Normalizer.ddenom
#print axioms Farhi.Paper.Normalizer.denom_slope
#print axioms Farhi.Paper.Normalizer.W_value
#print axioms Farhi.Paper.Normalizer.W_deriv
#print axioms Farhi.Paper.Normalizer.W_bounds
#print axioms Farhi.Paper.Normalizer.algebra
#print axioms Farhi.Paper.Normalizer.absorb
#print axioms Farhi.Paper.Normalizer.decay
#print axioms Farhi.Paper.Binary.loss_pos
#print axioms Farhi.Paper.Binary.D_lower
#print axioms Farhi.Paper.Binary.main_binary
#print axioms Farhi.Paper.Binary.lemma10
#print axioms Farhi.Paper.Binary.range
#print axioms Farhi.Paper.Binary.modified
