import LaplaceProof
import UniformJumps

/- SummableChain -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.Paper.Direct

/-- Only the upper bound from the uniform chain is used for convergence. -/
theorem zero_sum {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w 0 n.val) :=
  (Jumps.Argument.upper_at_or_below Jumps.Argument.from_jumps
    (le_refl (0:ℝ)) threshold_spec.nonneg ha).1

theorem weighted_sum (C D : ℝ) {A : Set ℕ} (ha : Primitive A) :
    converges (W C D) A := by
  have hs := (zero_sum ha).mul_left 2
  apply hs.of_norm_bounded_eventually
  have he : Tendsto (fun n : A => n.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [he.eventually (W_bounds C D)] with n hn
  rw [Real.norm_of_nonneg ((w_pos le_rfl (ha.1 n n.property)).le.trans hn.1)]
  exact hn.2

end Farhi.Paper.Direct
end

/- Series -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def powerChar (z : ℝ) (h : 0 < δ) : ℕ →* ℝ where
  toFun := dTerm z δ
  map_one' := dTerm_one z δ
  map_mul' := by
    intro m n
    by_cases hm : m = 0
    · simp [hm, dTerm_zero z h]
    by_cases hn : n = 0
    · simp [hn, dTerm_zero z h]
    unfold dTerm
    rw [ArithmeticFunction.cardFactors_mul hm hn,pow_add,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

theorem local_geom (hz : 0 < z) (h : 0 < δ) (hb : z < (2:ℝ)^(1+δ)) {p : ℕ} (hp : p.Prime) :
    dTerm z δ p ≤ z*(2:ℝ)^(-(1+δ)) ∧ z*(2:ℝ)^(-(1+δ)) < 1 := by
  rw [dTerm,ArithmeticFunction.cardFactors_apply_prime hp,pow_one]
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)) hz.le,?_⟩
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr hb

def envelope (δ z : ℝ) (p : ℕ) :=
  z*(p:ℝ)^(-(1+δ)) / (1-z*(2:ℝ)^(-(1+δ)))

theorem products (hz : 0 < z) (h : 0 < δ) (hb : z < (2:ℝ)^(1+δ)) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1-dTerm z δ p)⁻¹ ≤ exp (∑' p, envelope δ z p) := by
  have hp := sub_pos.mpr (local_geom hz h hb Nat.prime_two).2
  calc
    _ ≤ ∏ p ∈ N.primesBelow, exp (envelope δ z p) := by
      apply Finset.prod_le_prod
      · intro p ha
        have he := (local_geom hz h hb (Nat.mem_primesBelow.mp ha).2).1
        exact inv_nonneg.mpr (by linarith)
      intro p ha
      have hp' := (Nat.mem_primesBelow.mp ha).2
      have he := (local_geom hz h hb hp').1
      have ht : 0 < 1-dTerm z δ p := by linarith
      apply le_trans _ (add_one_le_exp _)
      rw [show (1-dTerm z δ p)⁻¹ = dTerm z δ p/(1-dTerm z δ p)+1 by field_simp; ring]
      apply add_le_add_left
      refine (div_le_div_of_nonneg_left (dTerm_nonneg hz.le _ _) hp (by linarith)).trans_eq ?_
      rw [envelope,dTerm,ArithmeticFunction.cardFactors_apply_prime hp',pow_one]
    _ ≤ _ := by
      rw [← exp_sum]
      have hs : Summable (envelope δ z) :=
        ((summable_nat_rpow.mpr (by linarith : -(1+δ) < -1)).mul_left z).div_const _
      exact exp_le_exp.mpr (hs.sum_le_tsum _ (fun _ _ => by unfold envelope; positivity))

theorem absolute (hz : 0 < z) (h : 0 < δ) (hb : z < (2:ℝ)^(1+δ)) :
    Summable (dTerm z δ) := by
  have hp : ∀ {p : ℕ}, p.Prime → ‖powerChar z h p‖ < 1 := by
    intro p hp
    change ‖dTerm z δ p‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (dTerm_nonneg hz.le _ _)]
    exact (local_geom hz h hb hp).1.trans_lt (local_geom hz h hb hp).2
  apply summable_of_sum_range_le (c := exp (∑' p, envelope δ z p)) (dTerm_nonneg hz.le _)
  intro N
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp N).2
  let S := (Finset.range N).erase 0
  have ha (n : ℕ) (hn : n ∈ S) : n ∈ N.smoothNumbers := by
    obtain ⟨hn0,hN⟩ := Finset.mem_erase.mp hn
    exact Nat.mem_smoothNumbers'.mpr fun _ _ hd =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans_lt (Finset.mem_range.mp hN)
  let f := fun n : S => (⟨n.val,ha _ n.property⟩ : N.smoothNumbers)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun n : N.smoothNumbers => n.val) he)
  have he : ∑ n ∈ S, dTerm z δ n = ∑ n ∈ Finset.range N, dTerm z δ n := by
    by_cases hn : 0 ∈ Finset.range N
    · simpa [S,dTerm_zero z h] using Finset.sum_erase_add (Finset.range N) (dTerm z δ) hn
    · simp [S,Finset.erase_eq_of_notMem hn]
  rw [← he]
  change ∑ n ∈ S, dTerm z δ n ≤ _
  rw [← Finset.sum_attach]
  have hx := hs.summable.sum_le_tsum (S.attach.image f) (fun n _ => dTerm_nonneg hz.le δ n.val)
  rw [Finset.sum_image hf.injOn] at hx
  exact hx.trans (hs.tsum_eq.trans_le (products hz h hb N))
end Farhi.Paper.Transfer
end

/- Cutoff -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def plainCut (δ : ℝ) (n : ℕ) :=
  (∫ t in Ioo (0:ℝ) δ, exp (-L n*t)) / n

theorem remove_cutoff (h : 0 < δ) (hn : 2 ≤ n) :
    w 0 n - plainCut δ n = (n:ℝ)^(-(1+δ))/L n := by
  have hl : 0 < L n := Farhi.log_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0
  have hd : Disjoint (Ioc (0:ℝ) δ) (Ioi δ) := disjoint_left.mpr fun _ ha hb => ha.2.not_gt hb
  have hh := setIntegral_union hd measurableSet_Ioi
    (hs.mono_set (show Ioc (0:ℝ) δ ⊆ Ioi 0 from fun _ ha => ha.1))
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) δ)
  rw [Ioc_union_Ioi_eq_Ioi h.le,integral_exp_mul_Ioi (neg_lt_zero.mpr hl),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hl),mul_zero,exp_zero,integral_Ioc_eq_integral_Ioo] at hh
  have he : (n:ℝ)^(-(1+δ)) = exp (-L n*δ)/n := by
    rw [rpow_def_of_pos hn',show log n * -(1+δ) = -L n*δ + -log n by unfold L; ring,
      exp_add,exp_neg,exp_log hn',div_eq_mul_inv]
  rw [he,w,add_zero,plainCut,eq_sub_iff_add_eq.mpr hh.symm]
  change 1/((n:ℝ)*L n)-_ = _
  field_simp
  ring

theorem layer_size (hk : 0 < k) (hn : n ∈ layer k) :
    2^k ≤ n ∧ (k:ℝ)*b ≤ L n := by
  have hp := (layer_primitive hk).1 n hn
  have h := List.pow_card_le_prod n.primeFactorsList 2
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0),← ArithmeticFunction.cardFactors_apply,
    show ArithmeticFunction.cardFactors n = k from hn] at h
  have he := Real.log_le_log (by positivity : 0 < (2:ℝ)^k)
    (show (2:ℝ)^k ≤ n by exact_mod_cast h)
  rw [log_pow] at he
  exact ⟨h,he⟩

theorem cutoff_bound (h : 0 < δ) (hk : 0 < k) (hz : 0 < z) (hb : z < (2:ℝ)^(1+δ)) :
    |F 0 (layer k) - value (plainCut δ) (layer k)| ≤ dirichlet z δ / (z^k*(k:ℝ)*b) := by
  have ha := layer_primitive hk
  have hw := Direct.zero_sum ha
  have hs := absolute hz h hb
  have hc : 0 < z^k*(k:ℝ)*b := by have := b_pos; positivity
  have he (n : layer k) : ‖w 0 n.val - plainCut δ n.val‖ ≤ dTerm z δ n.val/(z^k*(k:ℝ)*b) := by
    have hl := (layer_size hk n.property).2
    have h1 := b_pos
    have h2 : 0 < L n.val := Farhi.log_pos (ha.1 _ n.property)
    rw [remove_cutoff h (ha.1 _ n.property),norm_of_nonneg (by positivity),
      dTerm,show ArithmeticFunction.cardFactors n.val = k from n.property,
      mul_assoc (z^k),mul_div_mul_left _ _ (by positivity : z^k ≠ 0)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hl
  have hg := (hs.subtype (layer k)).div_const (z^k*(k:ℝ)*b)
  have hd := hg.of_nonneg_of_le (fun _ => norm_nonneg _) he
  have ht : Summable (fun n : layer k => plainCut δ n.val) := by
    simpa only [Pi.sub_apply,sub_sub_cancel] using hw.sub hd.of_norm
  rw [F,value,← hw.tsum_sub ht,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum he hg).trans ?_)
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right
    (Summable.tsum_subtype_le _ _ (dTerm_nonneg hz.le δ) hs) hc.le
end Farhi.Paper.Transfer
end

/- Auxiliary -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def integrand (n : ℕ) (t : ℝ) := exp (-L n*t)*t/Odd.H t

def V (δ : ℝ) (n : ℕ) := (∫ t in Ioo (0:ℝ) δ, integrand n t) / n

theorem integrand_bounds (hδ : log δ ≤ -1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) δ) (n : ℕ) :
    0 ≤ integrand n t ∧ integrand n t ≤ exp (-L n*t) := by
  have hh : 1 ≤ Odd.H t := by unfold Odd.H; linarith [log_lt_log ht.1 ht.2]
  have ht1 : t ≤ 1 := (log_neg_iff ht.1).mp (by linarith [log_lt_log ht.1 ht.2]) |>.le
  have ht' := ht.1
  have hh' : 0 < Odd.H t := by linarith
  refine ⟨by unfold integrand; positivity,?_⟩
  rw [integrand,div_le_iff₀ hh']
  exact mul_le_mul_of_nonneg_left (ht1.trans hh) (exp_pos _).le

theorem integrand_int (hδ : log δ ≤ -1) (hn : 2 ≤ n) :
    IntegrableOn (integrand n) (Ioo 0 δ) := by
  have hm : Measurable (integrand n) := by unfold integrand Odd.H; fun_prop
  have hp : 0 < L n := Farhi.log_pos hn
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).mono_set
    (show Ioo (0:ℝ) δ ⊆ Ioi 0 from fun _ ht => ht.1)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (integrand_bounds hδ ht n).1]
  exact (integrand_bounds hδ ht n).2

theorem V_bounds (hδ : log δ ≤ -1) (hn : 2 ≤ n) :
    0 ≤ V δ n ∧ V δ n ≤ w 0 n := by
  have hp : 0 < L n := Farhi.log_pos hn
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0
  have hs : Ioo (0:ℝ) δ ⊆ Ioi 0 := fun _ ht => ht.1
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioo
    (fun _ ht => (integrand_bounds hδ ht n).1)) (by positivity),?_⟩
  have hb := setIntegral_mono_on (integrand_int hδ hn) (hi.mono_set hs)
    measurableSet_Ioo (fun _ ht => (integrand_bounds hδ ht n).2)
  have he := hb.trans (setIntegral_mono_set hi (Eventually.of_forall (fun t => (exp_pos _).le))
    (Eventually.of_forall hs))
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hp),mul_zero,exp_zero,neg_div_neg_eq] at he
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ))).trans_eq ?_
  rw [w,add_zero,div_div,mul_comm]
  rfl

theorem V_sum (hδ : log δ ≤ -1) (hk : 0 < k) : converges (V δ) (layer k) := by
  have ha := layer_primitive hk
  exact (Direct.zero_sum ha).of_nonneg_of_le
    (fun n => (V_bounds hδ (ha.1 _ n.property)).1) (fun n => (V_bounds hδ (ha.1 _ n.property)).2)

theorem V_lower (hδ : log δ ≤ -1) (hn : 2 ≤ n) (hy : 0 < Y n) (hl : 2/L n ≤ δ) :
    exp (-2)/(n * L n ^ 2 * Y n) ≤ V δ n := by
  have hp : 0 < L n := Farhi.log_pos hn
  have hn' : 0 < n := by omega
  let S := Ioo (1/L n) (2/L n)
  have hs : S ⊆ Ioo (0:ℝ) δ := Ioo_subset_Ioo (by positivity) hl
  have hi := integrand_int hδ hn
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) δ), 0 ≤ integrand n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (integrand_bounds hδ ht n).1
  have he : (∫ _t in S, exp (-2)*(1/L n)/Y n) ≤ ∫ t in Ioo (0:ℝ) δ, integrand n t := by
    apply le_trans _ (setIntegral_mono_set hi h1 (Eventually.of_forall hs))
    apply setIntegral_mono_on (integrableOn_const (by unfold S; rw [volume_Ioo]; exact ENNReal.ofReal_ne_top)) (hi.mono_set hs)
      measurableSet_Ioo
    intro t ht
    have ht' : 0 < t := (hs ht).1
    have hx : 0 < Odd.H t := by unfold Odd.H; linarith [log_lt_log ht' (hs ht).2]
    have hu : Odd.H t ≤ Y n := by
      have hg := log_le_log (by positivity : 0 < 1/L n) ht.1.le
      rw [one_div,log_inv] at hg
      exact neg_le.mp hg
    have hw : -2 ≤ -L n*t := by linarith [(lt_div_iff₀ hp).mp ht.2]
    unfold integrand; gcongr
    exact ht.1.le
  unfold S at he
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,max_eq_left
    (sub_nonneg.mpr (div_le_div_of_nonneg_right (by norm_num) hp.le))] at he
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)))
  apply le_of_eq
  field_simp
  ring
end Farhi.Paper.Transfer
end

/- Comparison -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def U (δ C : ℝ) := test δ (C+shift) 0 0

theorem compare_single (C : ℝ) (h : 0 < δ) (hδ : log δ ≤ -1) :
    ∀ᶠ n in atTop, |W C 0 n - U δ C n| ≤ ((shift+1)/exp (-2)) * V δ n := by
  have hl := Laplace.test_residual (C+shift) 0 0 h hδ
  rw [add_sub_cancel_right,sub_zero] at hl
  have ht : Tendsto (fun n => 2/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop L_top
  filter_upwards [hl.eventually (Ioo_mem_nhds (show -(shift+1) < shift by linarith [shift_pos])
    (show shift < shift+1 by linarith)),ht.eventually (gt_mem_nhds h),eventually_ge_atTop 2,
    Y_top.eventually (eventually_gt_atTop 0)] with n hg hs hn hy
  have hx : 0 < L n := Farhi.log_pos hn
  have hn' : 0 < n := by omega
  have hab := (abs_lt.mpr (show -(shift+1) < Y n * (normalized (U δ C) n -
    coeff C 0 n) ∧ Y n * (normalized (U δ C) n - coeff C 0 n) < shift+1 from hg)).le
  rw [← norm_W C 0 n hn,normalized,normalized,← sub_mul,sub_sub_sub_cancel_right,
    abs_mul,abs_of_pos hy,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)*L n^2)] at hab
  have hw := V_lower hδ hn hy hs.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (shift+1)/exp (-2) by have := shift_pos; positivity))
  rw [div_mul_div_cancel₀ (exp_pos (-2)).ne']
  rw [le_div_iff₀ (by positivity),abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) hab

theorem compare_layers (C : ℝ) (h : 0 < δ) (hδ : log δ ≤ -1) :
    ∀ᶠ k in atTop, |value (W C 0) (layer k) - value (U δ C) (layer k)| ≤
      ((shift+1)/exp (-2)) * value (V δ) (layer k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (compare_single C h hδ)
  filter_upwards [layers_above N,eventually_gt_atTop 0] with k hl hk
  have hw : Summable (fun n : layer k => W C 0 n.val) := Direct.weighted_sum _ _ (layer_primitive hk)
  have hs : Summable (fun n : layer k => V δ n.val) := V_sum hδ hk
  have he (n : layer k) : ‖W C 0 n.val - U δ C n.val‖ ≤ ((shift+1)/exp (-2)) * V δ n.val := by
    rw [Real.norm_eq_abs]; exact hN _ (hl _ n.property)
  have hd := (hs.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) he
  have hu : Summable (fun n : layer k => U δ C n.val) := by
    simpa only [Pi.sub_apply,sub_sub_cancel] using hw.sub hd.of_norm
  rw [value,value,← hw.tsum_sub hu,← Real.norm_eq_abs,value,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum he (hs.mul_left _))
end Farhi.Paper.Transfer
end

/- Restore -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def truncatedPlain (δ : ℝ) (k : ℕ) := 2^k/P2 * (value (plainCut δ) (layer k)-1)
def truncatedWeight (δ C : ℝ) (k : ℕ) := 2^k/P2 * (value (U δ C) (layer k)-1)
def auxiliary (δ : ℝ) (k : ℕ) := 2^k/P2 * value (V δ) (layer k)

theorem log_top : Tendsto logk atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_le_loglog : logk =O[atTop] loglogScale := by
  apply IsBigO.of_bound'
  filter_upwards [log_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 1)] with k hk hh
  change 1 ≤ log k at hk
  change 1 ≤ log (log k) at hh
  have hp : 0 ≤ log k := by linarith
  simp only [Real.norm_eq_abs,logk,loglogScale,abs_of_nonneg hp,abs_mul,
    abs_of_pos (show 0 < log (log k) by linarith)]
  exact le_mul_of_one_le_right hp hh

theorem restore_plain (h : 0 < δ) :
    (fun k => normalPlain P2 k - truncatedPlain δ k) =O[atTop] logk := by
  let z : ℝ := 2^((1:ℝ)+δ/2)
  have hz : 2 < z := by
    simpa [z] using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by linarith : (1:ℝ)<1+δ/2)
  have hb : z < (2:ℝ)^(1+δ) := rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hp := euler_two.2
  have hb' := b_pos
  have hz' : 0 < z := by linarith
  have hd : 0 ≤ dirichlet z δ := tsum_nonneg (dTerm_nonneg hz'.le δ)
  apply IsBigO.of_bound (dirichlet z δ/(P2*b))
  filter_upwards [log_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with k hl hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk'' : (0:ℝ) < k := by linarith
  have h2 : 0 < (2:ℝ)^k := by positivity
  have hg := cutoff_bound h hk hz' hb
  rw [normalPlain,truncatedPlain,← mul_sub,sub_sub_sub_cancel_right,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0 < 2^k/P2),Real.norm_eq_abs,
    abs_of_pos (show 0 < logk k by linarith)]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hl)
  rw [div_mul_div_comm]
  have he : (2:ℝ)^k ≤ z^k * (k:ℝ) :=
    (pow_le_pow_left₀ (by norm_num) hz.le k).trans (le_mul_of_one_le_right (by positivity) hk')
  field_simp
  nlinarith

theorem restore_weight (C : ℝ) (h : 0 < δ) (hδ : log δ ≤ -1)
    (hv : auxiliary δ =O[atTop] logk) :
    (fun k => normalWeight P2 C k - truncatedWeight δ C k) =O[atTop] loglogScale := by
  let A := (shift+1)/exp (-2)
  have hA : 0 < A := by unfold A; have := shift_pos; positivity
  have hp := euler_two.2
  apply IsBigO.trans _ ((hv.const_mul_left A).trans log_le_loglog)
  apply IsBigO.of_bound'
  filter_upwards [compare_layers C h hδ] with k hk
  rw [normalWeight,truncatedWeight,← mul_sub,sub_sub_sub_cancel_right,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0 < 2^k/P2),Real.norm_eq_abs,auxiliary]
  apply le_trans _ (le_abs_self _)
  rw [mul_left_comm A]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem restore (h : 0 < δ) (hδ : log δ ≤ -1)
    (hp : (fun k => truncatedPlain δ k - jetPlain (deriv P 2 / P2) k) =O[atTop] logk)
    (hw : ∀ C, (fun k => truncatedWeight δ C k - jetWeight C k) =O[atTop] loglogScale)
    (hv : auxiliary δ =O[atTop] logk) : Theorem14 :=
  claim14 ⟨Layers.transfer (restore_plain h) hp,fun C => Layers.transfer (restore_weight C h hδ hv) (hw C)⟩
end Farhi.Paper.Transfer
end

/- Geometry -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def angle := 3*π/4
def polar (r θ : ℝ) : ℂ := (r:ℂ) * Complex.exp (θ * Complex.I)
def kernel (k : ℕ) (w : ℂ) := (2/(2-w))^k / (2-w)

theorem polar_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [polar,norm_mul,Complex.norm_of_nonneg hr,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem ray_modulus {r θ : ℝ} (hr : 0 ≤ r) (ha : θ = angle ∨ θ = -angle) :
    2+r/2 ≤ ‖2-polar r θ‖ := by
  have hc : cos angle ≤ -1/2 := by
    rw [show angle = π - π/4 by unfold angle; ring,cos_pi_sub,cos_pi_div_four]
    linarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)]
  have hc' : cos θ ≤ -1/2 := by
    rcases ha with rfl|rfl
    · exact hc
    · rwa [cos_neg]
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.sub_re,Complex.re_ofNat,polar,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
  nlinarith

theorem kernel_bound {w : ℂ} {t : ℝ} (k : ℕ) (hw : 1 ≤ ‖2-w‖)
    (hb : 2/‖2-w‖ ≤ exp t) : ‖kernel k w‖ ≤ exp ((k:ℝ)*t) := by
  rw [kernel,norm_div,norm_pow,norm_div,Complex.norm_ofNat,exp_nat_mul]
  exact (div_le_self (by positivity) hw).trans (pow_le_pow_left₀ (by positivity) hb k)

theorem ray_bound {r θ : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : θ = angle ∨ θ = -angle) (k : ℕ) :
    ‖kernel k (polar r θ)‖ ≤ exp ((-(k:ℝ)/8)*r) := by
  have hh := ray_modulus hr.le ha
  rw [show (-(k:ℝ)/8)*r = (k:ℝ)*(-(r/8)) by ring]
  apply kernel_bound k (by linarith)
  have he := add_one_le_exp (-(r/8))
  rw [div_le_iff₀ (by linarith : 0 < ‖2-polar r θ‖)]
  exact le_trans (b := (1-r/8)*(2+r/2)) (by nlinarith)
    (mul_le_mul (by linarith) hh (by linarith) (exp_pos _).le)

theorem arc_bound (hk : 1 ≤ k) (θ : ℝ) : ‖kernel k (polar (1/k) θ)‖ ≤ exp 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hr := one_div_le_one_div_of_le zero_lt_one hk'
  have he := norm_sub_norm_le (2:ℂ) (polar (1/k) θ)
  rw [Complex.norm_ofNat,polar_norm (by positivity)] at he
  have hh : 1 ≤ ‖2 - polar (1/(k:ℝ)) θ‖ := by linarith
  refine (kernel_bound (t := 1/k) k hh ?_).trans_eq (by rw [mul_one_div_cancel hp.ne'])
  rw [div_le_iff₀ (by linarith : 0 < ‖2 - polar (1/(k:ℝ)) θ‖)]
  have ht : 0 < 1/(k:ℝ) := by positivity
  refine le_trans (b := (1/(k:ℝ)+1)*(2-1/(k:ℝ))) ?_
    (mul_le_mul (add_one_le_exp _) he (by linarith) (exp_pos _).le)
  nlinarith
end Farhi.Paper.Transfer
end

/- Contour -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

def Rlog (r : ℝ) := log (1/r)

def factor (t x : ℝ) := x*(1+t*log x)

def Sector (F : ℂ → ℂ) (t δ M : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ δ → ∀ θ ∈ Icc (-angle) angle,
    ‖F (polar r θ)‖ ≤ M * factor t (Rlog r) / r

def ray (F : ℂ → ℂ) (δ θ : ℝ) (k : ℕ) :=
  ∫ r in Ioo (1/(k:ℝ)) δ, F (polar r θ) * kernel k (polar r θ) * Complex.exp (θ * Complex.I)

def arc (F : ℂ → ℂ) (k : ℕ) :=
  ∫ θ in Ioo (-angle) angle, F (polar (1/k) θ) * kernel k (polar (1/k) θ) *
    (Complex.I * polar (1/k) θ)

variable {t M : ℝ} {F : ℂ → ℂ}

theorem angle_pos : 0 < angle := by unfold angle; positivity

theorem factor_ge (ht : 0 ≤ t) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ factor t x := by
  have := log_nonneg hx
  unfold factor
  exact one_le_mul_of_one_le_of_one_le hx (by linarith [mul_nonneg ht this])

theorem sector_bound (hf : Sector F t δ M) (ht : 0 ≤ t) (hm : 0 ≤ M)
    (hd : log δ ≤ -1) (hk : 1 ≤ k) {r θ : ℝ} (hr : 1/(k:ℝ) ≤ r) (hr' : r ≤ δ)
    (ha : θ ∈ Icc (-angle) angle) :
    ‖F (polar r θ)‖ ≤ M * factor t (logk k) * k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr0 := lt_of_lt_of_le (by positivity : 0 < 1/(k:ℝ)) hr
  have hr1 : 1 ≤ Rlog r := by
    rw [Rlog,one_div,log_inv]; linarith [log_le_log hr0 hr']
  have hr2 : Rlog r ≤ logk k := log_le_log (by positivity) ((div_le_iff₀ hr0).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hr))
  have hj : 0 ≤ log (Rlog r) := log_nonneg hr1
  have h0 : 0 < Rlog r := by linarith
  have h1 : factor t (Rlog r) ≤ factor t (logk k) := by unfold factor; gcongr; linarith
  have hs : 0 ≤ M * factor t (logk k) := mul_nonneg hm ((zero_le_one.trans
    (factor_ge ht hr1)).trans h1)
  refine (hf r hr0 hr' θ ha).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hm)
    ((div_le_iff₀ hr0).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hr)) (by positivity) hs

theorem small_arc (hf : Sector F t δ M) (ht : 0 ≤ t) (hm : 0 ≤ M) (hd : log δ ≤ -1)
    (hk : 1 ≤ k) (hk' : 1/(k:ℝ) ≤ δ) :
    ‖arc F k‖ ≤ 2*angle*exp 1 * (M*factor t (logk k)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl := angle_pos
  let A := M*factor t (logk k)
  have he (θ : ℝ) (hθ : θ ∈ Ioo (-angle) angle) :
      ‖F (polar (1/k) θ) * kernel k (polar (1/k) θ) * (Complex.I * polar (1/k) θ)‖ ≤
        A*exp 1 := by
    have hg := sector_bound hf ht hm hd hk le_rfl hk' (Ioo_subset_Icc_self hθ)
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,polar_norm (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hg (arc_bound hk θ)
      (norm_nonneg _) ((norm_nonneg _).trans hg)) (by positivity)).trans_eq
        (by unfold A; field_simp)
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top) he).trans_eq ?_
  rw [volume_real_Ioo,max_eq_left (by linarith)]
  unfold A; ring
end Farhi.Paper.Transfer
end

/- Rays -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Transfer
open Farhi.Paper.Layers
variable {δ z : ℝ} {n k : ℕ}

variable {t M : ℝ} {F : ℂ → ℂ}

theorem ray_integral (hf : Sector F t δ M) (ht : 0 ≤ t) (hm : 0 ≤ M) (hd : log δ ≤ -1)
    (hk : 1 ≤ k) (hk' : 1 ≤ logk k) {θ : ℝ} (ha : θ = angle ∨ θ = -angle) :
    ‖ray F δ θ k‖ ≤ 8 * (M*factor t (logk k)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl := angle_pos
  have ha' : θ ∈ Icc (-angle) angle := by
    rcases ha with rfl|rfl <;> constructor <;> linarith
  let S := Ioo (1/(k:ℝ)) δ
  let A := M*factor t (logk k)
  have hn : 0 ≤ A := mul_nonneg hm (zero_le_one.trans (factor_ge ht hk'))
  have hsub : S ⊆ Ioi (0:ℝ) := fun _ h => lt_trans (by positivity) h.1
  have hneg : -(k:ℝ)/8 < 0 := by linarith
  let g := fun r => (A*k)*exp ((-(k:ℝ)/8)*r)
  have hg : IntegrableOn g (Ioi 0) := (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hs : ∀ᵐ r ∂volume.restrict S,
      ‖F (polar r θ) * kernel k (polar r θ) * Complex.exp (θ * Complex.I)‖ ≤ g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hp' : 0 < r := hsub hr
    have hr1 : r ≤ 1 := ((log_neg_iff hp').mp
      (by linarith [log_lt_log hp' hr.2])).le
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul]
    exact mul_le_mul (sector_bound hf ht hm hd hk hr.1.le hr.2.le ha')
      (ray_bound hp' hr1 ha k) (norm_nonneg _) (by change 0 ≤ A*k; positivity)
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := Eventually.of_forall
    fun x => mul_nonneg (by positivity) (exp_pos _).le
  refine (norm_integral_le_of_norm_le (hg.mono_set hsub) hs).trans
    ((setIntegral_mono_set hg hn' (Eventually.of_forall hsub)).trans_eq ?_)
  unfold g A
  rw [integral_const_mul,integral_exp_mul_Ioi hneg,mul_zero,exp_zero]
  field_simp

/-- The remaining Cauchy step. The coefficient has already been scaled by 2^k.
The outer circle contributes at most B times a geometric sequence. -/
def Deformation (a : ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (δ M B q : ℝ), 0 < δ ∧ log δ ≤ -1 ∧ 0 ≤ M ∧ 0 ≤ B ∧
    0 ≤ q ∧ q < 1 ∧ Sector F t δ M ∧
    ∀ᶠ k in atTop, |a k| ≤ B*q^k + ‖ray F δ angle k‖ + ‖ray F δ (-angle) k‖ + ‖arc F k‖

theorem coefficient {a : ℕ → ℝ} (ht : 0 ≤ t) (h : Deformation a t) :
    a =O[atTop] (fun k => factor t (logk k)) := by
  obtain ⟨F,δ,M,B,q,hδ,hd,hm,hb,hq,hq',hf,he⟩ := h
  have htop : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound (B+(16+2*angle*exp 1)*M)
  filter_upwards [he,eventually_ge_atTop 1,log_top.eventually (eventually_ge_atTop 1),
    htop.eventually (gt_mem_nhds hδ)] with k hk hk1 hlog hsmall
  have h1 := ray_integral hf ht hm hd hk1 hlog (Or.inl rfl)
  have h2 := ray_integral hf ht hm hd hk1 hlog (Or.inr rfl)
  have h3 := small_arc hf ht hm hd hk1 hsmall.le
  have h4 := mul_le_mul_of_nonneg_left
    ((pow_le_one₀ hq hq'.le (n := k)).trans (factor_ge ht hlog)) hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (factor_ge ht hlog))]
  linarith

theorem transfer_zero {a : ℕ → ℝ} (h : Deformation a 0) : a =O[atTop] logk := by
  simpa [factor] using coefficient le_rfl h

theorem transfer_one {a : ℕ → ℝ} (h : Deformation a 1) : a =O[atTop] loglogScale := by
  have h1 : (fun k => factor 1 (logk k)) = fun k => logk k + loglogScale k := by
    funext k; unfold factor logk loglogScale; ring
  have ht := coefficient zero_le_one h
  rw [h1] at ht
  exact ht.trans (log_le_loglog.add (isBigO_refl _ _))

theorem theorem14 (h : 0 < δ) (hδ : log δ ≤ -1)
    (hp : Deformation (fun k => truncatedPlain δ k - jetPlain (deriv P 2 / P2) k) 0)
    (hw : ∀ C, Deformation (fun k => truncatedWeight δ C k - jetWeight C k) 1)
    (hv : Deformation (auxiliary δ) 0) : Theorem14 :=
  restore h hδ (transfer_zero hp) (fun C => transfer_one (hw C)) (transfer_zero hv)
end Farhi.Paper.Transfer
end

#print axioms Farhi.Paper.Direct.zero_sum
#print axioms Farhi.Paper.Direct.weighted_sum
#print axioms Farhi.Paper.Transfer.local_geom
#print axioms Farhi.Paper.Transfer.products
#print axioms Farhi.Paper.Transfer.absolute
#print axioms Farhi.Paper.Transfer.remove_cutoff
#print axioms Farhi.Paper.Transfer.layer_size
#print axioms Farhi.Paper.Transfer.cutoff_bound
#print axioms Farhi.Paper.Transfer.integrand_bounds
#print axioms Farhi.Paper.Transfer.integrand_int
#print axioms Farhi.Paper.Transfer.V_bounds
#print axioms Farhi.Paper.Transfer.V_sum
#print axioms Farhi.Paper.Transfer.V_lower
#print axioms Farhi.Paper.Transfer.compare_single
#print axioms Farhi.Paper.Transfer.compare_layers
#print axioms Farhi.Paper.Transfer.log_top
#print axioms Farhi.Paper.Transfer.log_le_loglog
#print axioms Farhi.Paper.Transfer.restore_plain
#print axioms Farhi.Paper.Transfer.restore_weight
#print axioms Farhi.Paper.Transfer.restore
#print axioms Farhi.Paper.Transfer.polar_norm
#print axioms Farhi.Paper.Transfer.ray_modulus
#print axioms Farhi.Paper.Transfer.kernel_bound
#print axioms Farhi.Paper.Transfer.ray_bound
#print axioms Farhi.Paper.Transfer.arc_bound
#print axioms Farhi.Paper.Transfer.angle_pos
#print axioms Farhi.Paper.Transfer.factor_ge
#print axioms Farhi.Paper.Transfer.sector_bound
#print axioms Farhi.Paper.Transfer.small_arc
#print axioms Farhi.Paper.Transfer.ray_integral
#print axioms Farhi.Paper.Transfer.coefficient
#print axioms Farhi.Paper.Transfer.transfer_zero
#print axioms Farhi.Paper.Transfer.transfer_one
#print axioms Farhi.Paper.Transfer.theorem14
