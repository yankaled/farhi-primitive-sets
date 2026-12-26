import EndpointUpper

/- LogSeries -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def geo (p : OddPrime) (t : ℝ) := r p.val t * log p.val / (1-r p.val t)
def ell (p : OddPrime) (t : ℝ) := log (1-r p.val t)
def major (s : ℝ) (p : OddPrime) := 8/s * (p.val:ℝ)^(-(1+s/2))
def total (t : ℝ) := ∑' p, ell p t

theorem geometric (p : OddPrime) (ht : 0 < t) : 0 < geo p t := by
  have h := p3 p
  exact div_pos (mul_pos (exp_pos _) (Real.log_pos (by linarith))) (by linarith [r_lt h ht])

theorem log_diff (p : OddPrime) (ht : 0 < t) : HasDerivAt (ell p) (geo p t) t := by
  have h := ((((hasDerivAt_id' t).const_add 1).neg.mul_const (log p.val)).exp).const_sub 1
  have hr : 0 < 1-r p.val t := by linarith [r_lt (p3 p) ht]
  convert h.log hr.ne' using 1
  simp only [geo,r,Pi.neg_apply]
  ring

theorem log_norm (p : OddPrime) (hs : 0 < s) (ht : s ≤ t) : ‖geo p t‖ ≤ major s p := by
  have hp := p3 p
  have hl := Real.log_pos (show (1:ℝ) < p.val by linarith)
  have hu := hs.trans_le ht
  have hr : r p.val t ≤ r p.val s := exp_le_exp.mpr (by nlinarith)
  have hr' := mul_le_mul_of_nonneg_right hr hl.le
  rw [Real.norm_eq_abs,abs_of_pos (geometric p hu)]
  apply le_trans _ (majorants hp hs).2
  have hi : 0 < r p.val s := exp_pos _
  rw [geo,div_le_iff₀ (by linarith [r_lt hp hu] : 0 < 1-r p.val t)]
  nlinarith [mul_le_mul_of_nonneg_left (r_lt hp hu).le (show 0 ≤ r p.val s*log p.val by positivity)]

theorem major_sum (hs : 0 < s) : Summable (major s) :=
  ((summable_nat_rpow.mpr (by linarith : -(1+s/2) < -1)).comp_injective
    (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ 2 < p))).mul_left (8/s)

theorem geo_sum (ht : 0 < t) : Summable (fun p => geo p t) :=
  (major_sum ht).of_norm_bounded (fun p => log_norm p ht le_rfl)

theorem ell_sum (ht : 0 < t) : Summable (fun p => ell p t) := by
  have hs : Summable (fun p : OddPrime => r p.val t) := by
    refine ((summable_nat_rpow.mpr (by linarith : -(1+t) < -1)).comp_injective
      (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ 2 < p))).congr ?_
    exact fun p => (majorants (p3 p) ht).1.symm
  exact Real.summable_log_one_add_of_summable hs.neg

theorem derivative (ht : 0 < t) : HasDerivAt total (∑' p, geo p t) t := by
  have hs : 0 < t/2 := by positivity
  have hn : Ioi (t/2) ∈ 𝓝 t := lt_mem_nhds (by linarith)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hb : ∀ᶠ z in 𝓝[≠] t, ∀ p, ‖slope (ell p) t z‖ ≤ major (t/2) p := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with z hz hne p
    have hne' : z ≠ t := hne
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne'))]
    apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Ioi _) (mem_of_mem_nhds hn) hz
    · exact fun v hv => (log_diff p (hs.trans hv)).differentiableAt
    · intro v hv
      rw [(log_diff p (hs.trans hv)).deriv]
      exact log_norm p hs (le_of_lt hv)
  have hu := tendsto_tsum_of_dominated_convergence (f := fun z p => slope (ell p) t z)
    (g := fun p => geo p t) (major_sum hs)
    (fun p => hasDerivAt_iff_tendsto_slope.mp (log_diff p ht)) hb
  refine hu.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with z hz
  simp only [slope_def_field,total,tsum_div_const,(ell_sum (hs.trans hz)).tsum_sub (ell_sum ht)]
end Farhi.Paper.OddProof
end

/- LogW -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

open Normalizer

theorem series_exp {ι : Type} (f : ι → ℝ) (hp : ∀ i, 0 < f i)
    (hs : Summable (fun i => log (f i))) :
    HasProd f (exp (∑' i, log (f i))) := by
  have h : Tendsto (fun S : Finset ι => ∑ i ∈ S, log (f i)) atTop (𝓝 (∑' i, log (f i))) :=
    hs.hasSum
  have he : Tendsto (fun S : Finset ι => exp (∑ i ∈ S, log (f i))) atTop
      (𝓝 (exp (∑' i, log (f i)))) := (continuous_exp.tendsto _).comp h
  change Tendsto (fun S : Finset ι => ∏ i ∈ S, f i) atTop _
  refine he.congr' (Eventually.of_forall fun S => ?_)
  rw [exp_sum]
  exact Finset.prod_congr rfl (fun i _ => exp_log (hp i))

theorem normalize (ht : 0 < t) : Normalizer.W t = exp (total t)/2 := by
  have he : exp (total t) = (oddZ t)⁻¹ :=
    (series_exp (fun p : OddPrime => 1-r p.val t)
      (fun p => by linarith [r_lt (p3 p) ht]) (ell_sum ht)).unique (base_odd ht)
  rw [he,Normalizer.W]
  ring

theorem logarithmic (ht : 0 < t) :
    ∑' p, geo p t = deriv Normalizer.W t/Normalizer.W t := by
  have h : Normalizer.W =ᶠ[𝓝 t] (fun u => exp (total u)/2) := by
    filter_upwards [lt_mem_nhds ht] with u hu using normalize hu
  rw [h.deriv_eq,normalize ht,((derivative ht).exp.div_const 2).deriv]
  field_simp

theorem lower_denom (ht : t ∈ Ioo (0:ℝ) 1) : -(2*Normalizer.bound) ≤ deriv denom t := by
  have hn := Ioo_subset_Ioc_self ht
  have hp := ht.1
  have hb := b_pos
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hp).le)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (part_derivative ht).2).1 hp.le
  have h2 := mul_le_of_le_one_right bound_nn ht.2.le
  have ha := part_pos hn
  have h3 : -Normalizer.bound ≤ part t+t*deriv part t := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2-exp (-(b*t)))
  rw [(ddenom ht).deriv]
  linarith only [h4,show 0 ≤ exp (-(b*t))*Normalizer.bound by have := bound_nn; positivity,
    show 0 ≤ b*exp (-(b*t))*(1+t*part t) by positivity]

theorem geo_bound (ht : t ∈ Ioo (0:ℝ) 1) :
    ∑' p, geo p t ≤ 1/t+2*Normalizer.bound := by
  have hp := ht.1
  have hn := Ioo_subset_Ioc_self ht
  have hd := (denom_bounds hn).1
  have hd' := zero_lt_one.trans_le hd
  rw [logarithmic hp,W_deriv ht,W_value hn,
    show (1/denom t-t*deriv denom t/(denom t)^2)/(t/denom t) =
      1/t-deriv denom t/denom t by field_simp]
  have h : -(2*Normalizer.bound) ≤ deriv denom t/denom t := by
    rw [le_div_iff₀ hd']
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hd bound_nn]) (lower_denom ht)
  linarith
end Farhi.Paper.OddProof
end

/- Pool -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def square (p : OddPrime) := log p.val ^ 2 / (p.val:ℝ)^2
def logPower (n p : ℕ) := (n.factorization p:ℝ)*log p
def pool (n : ℕ) (H : ℝ) (p : OddPrime) :=
  square p + 3*geo p (1/(2*H)) + logPower n p.val / exp (2*H)
def constM := |∑' p, square p| + 6*Normalizer.bound + 8

theorem lp (hp : 3 ≤ p) : 1 ≤ log p :=
  (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans hp)

theorem square_sum : Summable square := by
  have hs := ((summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).comp_injective
    (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ 2 < p))).mul_left 16
  refine hs.of_nonneg_of_le (fun p => by unfold square; positivity) ?_
  intro p
  have h0 : 0 < (p.val:ℝ) := by linarith [p3 p]
  have hl := lp (p3 p)
  have h := log_le_rpow_div h0.le (by norm_num : (0:ℝ) < 1/4)
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ log p.val) h 2
  change log p.val ^ 2 / (p.val:ℝ)^2 ≤ 16*(p.val:ℝ)^(-(3/2:ℝ))
  apply (div_le_div_of_nonneg_right hx (by positivity)).trans
  rw [div_pow,← rpow_mul_natCast h0.le,show (p.val:ℝ)^2 = (p.val:ℝ)^(2:ℝ) by norm_cast,
    div_right_comm,← rpow_sub h0]
  norm_num
  linarith

theorem power_cost (hn : 2 ≤ n) :
    Summable (fun p : OddPrime => logPower n p.val) ∧ (∑' p : OddPrime, logPower n p.val) ≤ L n := by
  have he : ∀ p ∉ n.primeFactors, logPower n p = 0 := by
    intro p hp
    have h : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
    simp [logPower,h]
  have hs : Summable (logPower n) := summable_of_ne_finset_zero he
  have hs' : Summable (fun p : OddPrime => logPower n p.val) := hs.comp_injective Subtype.val_injective
  refine ⟨hs',?_⟩
  rw [← factor_logs (by omega : n ≠ 0)]
  change _ ≤ ∑ p ∈ n.primeFactors, logPower n p
  rw [← (show ∑' p, logPower n p = ∑ p ∈ n.primeFactors, logPower n p from tsum_eq_sum he)]
  apply Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective _ (fun i => le_rfl) hs' hs
  intro p _
  by_cases h : p ∈ n.primeFactors
  · have hl := (Nat.mem_primeFactors.mp h).1.one_lt
    have : 0 ≤ log p := log_nonneg (by exact_mod_cast hl.le)
    unfold logPower; positivity
  · exact (he p h).ge

theorem const_pos : 0 < constM := by unfold constM; have := Normalizer.bound_nn; positivity

theorem pool_total (hh : 1 ≤ H) (hn : 2 ≤ n) (hL : L n ≤ exp (2*H)) :
    Summable (pool n H) ∧ (∑' p, pool n H p) ≤ constM*H := by
  have hp : 0 < H := by linarith
  have ht : 1/(2*H) ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨hs,hl⟩ := power_cost hn
  have hi := (geo_sum ht.1).mul_left 3
  have hj := hs.div_const (exp (2*H))
  refine ⟨(square_sum.add hi).add hj,?_⟩
  unfold pool
  rw [(square_sum.add hi).tsum_add hj,square_sum.tsum_add hi,tsum_mul_left,tsum_div_const]
  have hg := geo_bound ht
  rw [show 1/(1/(2*H)) = 2*H by field_simp] at hg
  have hb := (div_le_one (exp_pos (2*H))).mpr (hl.trans hL)
  unfold constM
  nlinarith [le_abs_self (∑' p, square p),
    mul_le_mul_of_nonneg_left hh (abs_nonneg (∑' p, square p)),
    mul_le_mul_of_nonneg_left hh Normalizer.bound_nn]
end Farhi.Paper.OddProof
end

/- Mertens -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def cut (p : ℝ) (h : ℕ) := if h = 0 then 1/p else 1
def wt (p : ℝ) (h : ℕ) := log p/p*cut p h
def weights (n : ℕ) (p : OddPrime) := wt p.val (n.factorization p.val)

theorem cut_bounds (hp : 3 ≤ p) (h : ℕ) : 1/p ≤ cut p h ∧ cut p h ≤ 1 := by
  have : 1/p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold cut; split
  · exact ⟨le_rfl,this⟩
  · exact ⟨this,le_rfl⟩

theorem wt_bounds (hp : 3 ≤ p) (h : ℕ) : 0 < wt p h ∧ wt p h ≤ 1 := by
  have h0 : 0 < p := by linarith
  have h1 := lp hp
  have hl : 0 < log p := by linarith
  have hc := (cut_bounds hp h).1
  have hc' := (cut_bounds hp h).2
  have hc0 : 0 < cut p h := lt_of_lt_of_le (by positivity) hc
  unfold wt
  exact ⟨by positivity,mul_le_one₀ ((div_le_one h0).mpr (by linarith [log_le_sub_one_of_pos h0])) hc0.le hc'⟩

theorem small_prime (p : OddPrime) (hh : 1 ≤ H) (hs : (p.val:ℝ) ≤ exp (2*H)) :
    log p.val / p.val ≤ 3*geo p (1/(2*H)) := by
  have hp := p3 p
  have h0 : 0 < (p.val:ℝ) := by linarith
  have hl := lp hp
  have h1 : 0 < log p.val := by linarith
  have ht : 0 < H := by linarith
  let s := 1/(2*H)
  have hs' : s*log p.val ≤ 1 := by
    have hu := (log_le_iff_le_exp h0).mpr hs
    unfold s
    rw [one_div,inv_mul_le_iff₀ (by positivity)]; linarith
  have hr : 0 < r p.val s := exp_pos _
  have he : 1 ≤ 3*r p.val s*p.val := by
    have hv : exp (s*log p.val) * r p.val s * p.val = 1 := by
      rw [r,← exp_add,show s*log p.val+ -(1+s)*log p.val = -log p.val by ring,
        exp_neg,exp_log h0,inv_mul_cancel₀ h0.ne']
    exact hv.ge.trans (by gcongr; exact (exp_le_exp.mpr hs').trans exp_one_lt_three.le)
  have hz := r_lt hp (by unfold s; positivity : 0 < s)
  change _ ≤ 3*geo p s
  rw [geo,← mul_div_assoc,div_le_div_iff₀ h0 (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right he h1.le]

theorem point (p : OddPrime) (n : ℕ) (hh : 1 ≤ H) :
    weights n p ≤ pool n H p ∧ log p.val * weights n p ≤ 2*H*pool n H p := by
  have hp := p3 p
  have h0 : 0 < (p.val:ℝ) := by linarith
  have hl := lp hp
  have h1 : 0 < log p.val := by linarith
  have ht : 0 < H := by linarith
  have hs : 0 ≤ square p := by unfold square; positivity
  have hg := geometric p (by positivity : 0 < 1/(2*H))
  have hq : 0 ≤ logPower n p.val / exp (2*H) := by unfold logPower; positivity
  have hw := (wt_bounds hp (n.factorization p.val)).1
  change 0 < weights n p at hw
  have hu : logPower n p.val / exp (2*H) ≤ pool n H p := by unfold pool; linarith
  by_cases he : n.factorization p.val = 0
  · have hv : log p.val * weights n p = square p := by
      simp only [weights,wt,cut,if_pos he,square]; ring
    have ha : square p ≤ pool n H p := by unfold pool; linarith
    exact ⟨(le_mul_of_one_le_left hw.le hl).trans (hv.le.trans ha),
      hv.le.trans (ha.trans (le_mul_of_one_le_left (hq.trans hu) (by linarith)))⟩
  have hw' : weights n p = log p.val / p.val := by simp [weights,wt,cut,he]
  by_cases hs' : (p.val:ℝ) ≤ exp (2*H)
  · have ha : weights n p ≤ pool n H p := by
      rw [hw']; apply (small_prime p hh hs').trans; unfold pool; linarith
    exact ⟨ha,mul_le_mul ((log_le_iff_le_exp h0).mpr hs') ha hw.le (by positivity)⟩
  have he' : (1:ℝ) ≤ n.factorization p.val := by exact_mod_cast (show 1 ≤ n.factorization p.val by omega)
  have ha : log p.val / exp (2*H) ≤ pool n H p :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left h1.le he') (exp_pos _).le).trans hu
  have hh' : exp (2*H) ≤ (p.val:ℝ) := le_of_not_ge hs'
  rw [hw']
  refine ⟨(div_le_div_of_nonneg_left h1.le (exp_pos _) hh').trans ha,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*H))
  have hy := log_le_sub_one_of_pos (div_pos h0 (exp_pos (2*H)))
  rw [log_div h0.ne' (exp_pos _).ne',log_exp] at hy
  have hq' := (one_le_div (exp_pos (2*H))).mpr hh'
  have hv : log p.val ≤ 2*H*(p.val/exp (2*H)) := by nlinarith
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h0 (exp_pos _)]
  rw [← mul_div_assoc,le_div_iff₀ (exp_pos _)] at hv
  nlinarith [mul_le_mul_of_nonneg_right hv h1.le]
end Farhi.Paper.OddProof
end

/- Sums -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def high (n : ℕ) (p : OddPrime) := log p.val * weights n p

theorem mertens (hh : 1 ≤ H) (hn : 2 ≤ n) (hL : L n ≤ exp (2*H)) :
    Summable (weights n) ∧ Summable (high n) ∧
    (∑' p, weights n p) ≤ constM*H ∧ (∑' p, high n p) ≤ 2*constM*H^2 := by
  obtain ⟨hs,hl⟩ := pool_total hh hn hL
  have h0 (p : OddPrime) : 0 ≤ weights n p := (wt_bounds (p3 p) _).1.le
  have hs' := hs.of_nonneg_of_le h0 (fun p => (point p n hh).1)
  have hi : Summable (high n) := (hs.mul_left (2*H)).of_nonneg_of_le
    (fun p => mul_nonneg (by linarith [lp (p3 p)]) (h0 p)) (fun p => (point p n hh).2)
  refine ⟨hs',hi,(hs'.tsum_le_tsum (fun p => (point p n hh).1) hs).trans hl,?_⟩
  apply (hi.tsum_le_tsum (fun p => (point p n hh).2) (hs.mul_left _)).trans
  rw [tsum_mul_left]
  linarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2*H)]

theorem mb (hh : 100 ≤ H) :
    1 ≤ (M H:ℝ) ∧ (M H:ℝ) ≤ 101*log H ∧ (M H:ℝ) ≤ 101*H := by
  have hm := cap_min hh
  have hl := lp (by linarith : 3 ≤ H)
  have hu : (M H:ℝ) < 100*log H + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have ht := log_le_sub_one_of_pos (by linarith : 0 < H)
  refine ⟨?_,by linarith,by linarith⟩
  exact_mod_cast (show 1 ≤ M H by omega)
end Farhi.Paper.OddProof
end

#print axioms Farhi.Paper.OddProof.geometric
#print axioms Farhi.Paper.OddProof.log_diff
#print axioms Farhi.Paper.OddProof.log_norm
#print axioms Farhi.Paper.OddProof.major_sum
#print axioms Farhi.Paper.OddProof.geo_sum
#print axioms Farhi.Paper.OddProof.ell_sum
#print axioms Farhi.Paper.OddProof.derivative
#print axioms Farhi.Paper.OddProof.series_exp
#print axioms Farhi.Paper.OddProof.normalize
#print axioms Farhi.Paper.OddProof.logarithmic
#print axioms Farhi.Paper.OddProof.lower_denom
#print axioms Farhi.Paper.OddProof.geo_bound
#print axioms Farhi.Paper.OddProof.lp
#print axioms Farhi.Paper.OddProof.square_sum
#print axioms Farhi.Paper.OddProof.power_cost
#print axioms Farhi.Paper.OddProof.const_pos
#print axioms Farhi.Paper.OddProof.pool_total
#print axioms Farhi.Paper.OddProof.cut_bounds
#print axioms Farhi.Paper.OddProof.wt_bounds
#print axioms Farhi.Paper.OddProof.small_prime
#print axioms Farhi.Paper.OddProof.point
#print axioms Farhi.Paper.OddProof.mertens
#print axioms Farhi.Paper.OddProof.mb
