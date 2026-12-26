import Farhi.Main

/- PrimeKernel -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

def logp (p : primes) := log p.val
def recips (x : ℝ) (p : primes) := if logp p ≤ x then 1/(p.val:ℝ) else 0
def partialSum (x : ℝ) := ∑' p, recips x p
def short (T h : ℝ) (p : primes) := if logp p ≤ T then w h p.val else 0
def rest (T h : ℝ) (p : primes) := if T < logp p then w h p.val else 0
def term (T h : ℝ) (p : primes) (x : ℝ) :=
  if T < logp p then (Ici (logp p)).indicator (fun u => 1/(p.val:ℝ)*(1/(u+h)^2)) x else 0

theorem sum_recips (hx : 0 ≤ x) : Summable (recips x) := by
  refine ((prime_summable (show (0:ℝ) ≤ 1 by norm_num)).mul_left (x+1)).of_nonneg_of_le ?_ ?_
  · intro p
    unfold recips
    split <;> positivity
  intro p
  have hn := primes_primitive.1 p p.property
  have hp := Farhi.log_pos hn
  have hp' : (0:ℝ) < p.val := by exact_mod_cast show 0 < p.val by omega
  change recips x p ≤ (x+1)*w 1 p.val
  unfold recips logp w
  split
  · field_simp
    linarith
  · positivity

theorem sum_rest (T : ℝ) (hh : 0 < h) : Summable (rest T h) :=
  (prime_summable hh.le).indicator {p | T < logp p}

theorem split (T : ℝ) (hh : 0 < h) : piSum h = (∑' p, short T h p) + ∑' p, rest T h p := by
  have hs : Summable (short T h) := (prime_summable hh.le).indicator {p | logp p ≤ T}
  rw [← hs.tsum_add (sum_rest T hh)]
  apply tsum_congr
  intro p
  unfold short rest
  rcases le_or_gt (logp p) T with hl|hl
  · simp [hl,hl.not_gt]
  · simp [hl,hl.not_ge]

theorem one_kernel (ha : 0 < a) (hh : 0 < h) :
    IntegrableOn (fun u => 1/(u+h)^2) (Ioi a) ∧
    (∫ u in Ioi a, 1/(u+h)^2) = 1/(a+h) := by
  have hd (u : ℝ) (hu : u ∈ Ici a) :
      HasDerivAt (fun z => -(1/(z+h))) (1/(u+h)^2) u := by
    have hp := ha.trans_le (show a ≤ u from hu)
    convert ((hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id' u).add_const h)
      (show u+h ≠ 0 by positivity)).neg using 1
    ring
  have hl : Tendsto (fun z => -(1/(z+h))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_atTop_add_const_right _ h tendsto_id)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) hl
  exact ⟨hi,by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]; simp⟩
end Farhi.AppendixB
end

/- PrimeInterchange -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

theorem one_term (hT : 0 < T) (hh : 0 < h) (p : primes) :
    IntegrableOn (term T h p) (Ioi T) ∧
    (∫ x in Ioi T, term T h p x) = rest T h p := by
  by_cases hl : T < logp p
  · obtain ⟨hi,he⟩ := one_kernel (hT.trans hl) hh
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici] at hi
    have hv : IntegrableOn (fun u => 1/(p.val:ℝ)*(1/(u+h)^2)) (Ici (logp p)) := hi.const_mul _
    have hs : Ici (logp p) ⊆ Ioi T := fun _ hx => hl.trans_le hx
    unfold term rest
    simp only [if_pos hl]
    refine ⟨(hv.integrable_indicator measurableSet_Ici).integrableOn,?_⟩
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr hs,
      integral_Ici_eq_integral_Ioi,integral_const_mul,he,w,logp]
    rw [one_div,one_div,one_div,mul_inv]
  · unfold term rest
    simp [hl]

theorem series_at (hT : 0 < T) (hx : T ≤ x) (h : ℝ) :
    ∑' p, term T h p x = (partialSum x - partialSum T)*(1/(x+h)^2) := by
  rw [partialSum,partialSum,← (sum_recips (hT.le.trans hx)).tsum_sub (sum_recips hT.le),
    ← tsum_mul_right]
  apply tsum_congr
  intro p
  rcases le_or_gt (logp p) T with hp|hp
  · simp [recips,term,hp,hp.not_gt,hp.trans hx]
  · by_cases hl : logp p ≤ x <;> simp [recips,term,hp,hp.not_ge,indicator,hl]

theorem partial_summation (hT : 0 < T) (hh : 0 < h) :
    IntegrableOn (fun x => (partialSum x - partialSum T)*(1/(x+h)^2)) (Ioi T) ∧
    piSum h - (∑' p, short T h p) =
      ∫ x in Ioi T, (partialSum x - partialSum T)*(1/(x+h)^2) := by
  have hi := fun p => (one_term hT hh p).1
  have hsum : Summable (fun p => ∫ x in Ioi T, ‖term T h p x‖) := by
    apply (sum_rest T hh).congr
    intro p
    rw [← (one_term hT hh p).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (by
      unfold term indicator; split_ifs <;> positivity : 0 ≤ term T h p x)).symm
  have he : (fun x => ∑' p, term T h p x) =ᵐ[volume.restrict (Ioi T)]
      fun x => (partialSum x - partialSum T)*(1/(x+h)^2) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => series_at hT (le_of_lt hx) h
  rw [split T hh,add_sub_cancel_left]
  have hv : ∑' p, rest T h p = ∫ x in Ioi T, (partialSum x - partialSum T)*(1/(x+h)^2) := by
    rw [← integral_congr_ae he, ← integral_tsum_of_summable_integral_norm hi hsum]
    exact tsum_congr fun p => (one_term hT hh p).2.symm
  refine ⟨?_,hv⟩
  by_contra hn
  rw [integral_undef hn] at hv
  obtain ⟨m,hm⟩ := exists_nat_gt (exp T)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes m
  have hu : T < log q := (Real.lt_log_iff_exp_lt (by exact_mod_cast hq'.pos)).mpr
    (hm.trans_le (by exact_mod_cast hq))
  apply ne_of_gt ((sum_rest T hh).tsum_pos _ (⟨q,hq'⟩ : primes) _) hv
  · intro p
    unfold rest
    split
    · exact (w_pos hh.le (primes_primitive.1 _ p.property)).le
    · exact le_rfl
  · rw [rest,if_pos (show T < logp ⟨q,hq'⟩ from hu)]
    exact w_pos hh.le hq'.two_le
end Farhi.AppendixB
end

/- PrimeModel -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

def mainTerm (T h : ℝ) := log (1+h/T)/h
def primitive (T h x : ℝ) := -(log x-log T)/(x+h) - mainTerm x h

theorem model_deriv (T : ℝ) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (primitive T h) ((log x - log T)*(1/(x+h)^2)) x := by
  have hi := hasDerivAt_id' x
  have hp : 0 < x+h := by positivity
  have hl := ((hasDerivAt_const x h).div hi hx.ne').const_add 1
  convert ((((Real.hasDerivAt_log hx.ne').sub_const (log T)).neg).div
    (hi.add_const h) hp.ne').sub ((hl.log (show 1+h/x ≠ 0 by positivity)).div_const h) using 1
  simp only [Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

theorem model_limit (T h : ℝ) : Tendsto (primitive T h) atTop (𝓝 0) := by
  have hx := (tendsto_const_nhds (x:=h)).div_atTop (tendsto_id (α:=ℝ))
  have hg := (hx.const_add 1).log (by norm_num : (1:ℝ)+0 ≠ 0)
  have hl := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.sub
    ((tendsto_const_nhds (x:=log T)).div_atTop tendsto_id)).neg.div
      (hx.const_add 1) (by norm_num)
  have hu := hl.sub (hg.div_const h)
  simp only [add_zero,log_one,sub_zero,neg_zero,zero_div,id_eq,Pi.div_apply] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-h)] with x hx hh
  have hpos : 0 < x+h := by linarith
  unfold primitive mainTerm
  congr 1
  field_simp

theorem integral_model (hT : 0 < T) (hh : 0 < h) :
    IntegrableOn (fun x => (log x-log T)*(1/(x+h)^2)) (Ioi T) ∧
    (∫ x in Ioi T, (log x-log T)*(1/(x+h)^2)) = mainTerm T h := by
  have hd := fun x (hx : x ∈ Ici T) => model_deriv T hh (hT.trans_le hx)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun x hx => mul_nonneg (sub_nonneg.mpr (Real.log_le_log hT (le_of_lt hx))) (by positivity))
    (model_limit T h)
  exact ⟨hi,by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (model_limit T h)]; simp [primitive]⟩

theorem integral_error (hT : 0 < T) :
    IntegrableOn (fun x => 1/(2*x^4)) (Ioi T) ∧
    (∫ x in Ioi T, 1/(2*x^4)) = 1/(6*T^3) := by
  have hd (x : ℝ) (hx : x ∈ Ici T) :
      HasDerivAt (fun u => (-1:ℝ)/(6*u^3)) (1/(2*x^4)) x := by
    have hp := hT.trans_le (show T ≤ x from hx)
    convert (hasDerivAt_const x (-1:ℝ)).div (((hasDerivAt_id' x).pow 3).const_mul 6)
      (show 6*x^3 ≠ 0 by positivity) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hl : Tendsto (fun u : ℝ => (-1:ℝ)/(6*u^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n:=3) (by decide)).const_mul_atTop (by norm_num))
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) hl
  exact ⟨hi,by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]; ring⟩
end Farhi.AppendixB
end

/- RSError -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

/-- The estimate cited in Appendix B, in u = log x coordinates. -/
def reciprocalEstimate : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, log 286 ≤ x → |partialSum x - log x - B| < 1/(2*x^2)

theorem after_cut (hr : reciprocalEstimate) (hT : 0 < T) (ht : log 286 ≤ T) (hh : 0 < h) :
    |piSum h - (∑' p, short T h p) - mainTerm T h| ≤
      1/(2*T^2*(T+h)) + 1/(6*T^3) := by
  obtain ⟨B,hB⟩ := hr
  obtain ⟨hi,he⟩ := partial_summation hT hh
  obtain ⟨hm,hv⟩ := integral_model hT hh
  obtain ⟨hu,hw⟩ := one_kernel hT hh
  obtain ⟨hz,hk⟩ := integral_error hT
  rw [he,← hv,← integral_sub hi hm,← Real.norm_eq_abs]
  have heq : 1/(2*T^2*(T+h)) + 1/(6*T^3) =
      ∫ x in Ioi T, 1/(2*T^2)*(1/(x+h)^2) + 1/(2*x^4) := by
    rw [integral_add (hu.const_mul _) hz,integral_const_mul,hw,hk]
    field_simp
  rw [heq]
  apply norm_integral_le_of_norm_le ((hu.const_mul _).add hz)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hxt : T < x := hx
  have hx' := hT.trans hxt
  have hp : |partialSum x-partialSum T - (log x-log T)| ≤ 1/(2*T^2)+1/(2*x^2) := by
    rw [show partialSum x-partialSum T - (log x-log T) =
      (partialSum x-log x-B)-(partialSum T-log T-B) by ring,add_comm]
    exact (abs_sub _ _).trans (add_le_add (hB _ (ht.trans hxt.le)).le (hB _ ht).le)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(x+h)^2)]
  apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
  rw [add_mul]
  apply add_le_add le_rfl
  field_simp
  nlinarith

theorem numeric_tail (hr : reciprocalEstimate) (hT : 5.70 < log 300) (hh : 0 < h) :
    |piSum h - (∑' p, short (log 300) h p) - mainTerm (log 300) h| < 0.004 := by
  have hp : 0 < log 300 := by linarith
  apply lt_of_le_of_lt (after_cut hr hp (Real.log_le_log (by norm_num) (by norm_num)) hh)
  calc
    _ ≤ 1/(2*(log 300)^2*log 300) + 1/(6*(log 300)^3) := by gcongr; linarith
    _ = 2/(3*(log 300)^3) := by field_simp; ring
    _ ≤ 2/(3*5.70^3) := by gcongr
    _ < _ := by norm_num
end Farhi.AppendixB
end

/- RationalLog -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

def oddSum (u : ℝ) := ∑ k ∈ Finset.range 12, 2 * (1/(2*(k:ℝ)+1)) * u^(2*k+1)
def error (u : ℝ) := 2*u^25/(25*(1-u^2))

theorem log_series (ha : 1 ≤ a) :
    0 ≤ log a - oddSum ((a-1)/(a+1)) ∧
    log a - oddSum ((a-1)/(a+1)) ≤ error ((a-1)/(a+1)) := by
  let u := (a-1)/(a+1)
  have hp : 0 < a+1 := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) hp.le
  have hl : u < 1 := (div_lt_one hp).mpr (by linarith)
  have hi : u^2 < 1 := pow_lt_one₀ hu hl (by decide)
  have he := Real.hasSum_log_one_add (show 0 ≤ a-1 by linarith)
  rw [show 1+(a-1) = a by ring,show a-1+2 = a+1 by ring] at he
  have ht := (hasSum_nat_add_iff' 12).mpr he
  refine ⟨?_,?_⟩
  · rw [show log a - oddSum ((a-1)/(a+1)) = _ from ht.tsum_eq.symm]
    apply tsum_nonneg
    intro k
    change 0 ≤ 2*(1/(2*(↑(k+12:ℕ):ℝ)+1))*u^(2*(k+12)+1)
    positivity
  · have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hi).mul_left (2*(1/25)*u^25)
    have hj : 2*(1/25)*u^25*(1-u^2)⁻¹ = error u := by unfold error; rw [div_eq_mul_inv _ (25*_ : ℝ),mul_inv]; ring
    rw [hj] at hg
    refine hasSum_le (fun k => ?_) ht hg
    change 2*(1/(2*(↑(k+12:ℕ):ℝ)+1))*u^(2*(k+12)+1) ≤ 2*(1/25)*u^25*(u^2)^k
    rw [show 2*(k+12)+1=25+2*k by omega,pow_add,pow_mul,mul_assoc (2*(1/25))]
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
end Farhi.AppendixB
end

/- SmallLog -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

def low (z : ℝ) := oddSum ((z-1)/(z+1))
def high (z : ℝ) := low z + error ((z-1)/(z+1))

theorem log_bounds {z : ℝ} (hz : 1 ≤ z) : low z ≤ log z ∧ log z ≤ high z := by
  obtain ⟨h₁,h₂⟩ := log_series hz
  unfold high low
  constructor <;> linarith

theorem log_two : 0.693147180 ≤ log 2 ∧ log 2 ≤ 0.693147181 := by
  obtain ⟨hl,hu⟩ := log_bounds (by norm_num : (1:ℝ) ≤ 2)
  exact ⟨le_trans (by norm_num [low,oddSum,Finset.sum_range_succ]) hl,
    hu.trans (by norm_num [high,low,oddSum,error,Finset.sum_range_succ])⟩

theorem log_scaled (p k : ℕ) (h : (1:ℝ) ≤ p/2^k) :
    (k:ℝ)*0.693147180+low (p/2^k) ≤ log p ∧ log p ≤ (k:ℝ)*0.693147181+high (p/2^k) := by
  obtain ⟨hl,hu⟩ := log_bounds h
  have hp := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^k)).mp (zero_lt_one.trans_le h)
  rw [log_div hp.ne' (by positivity),log_pow] at hl hu
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α:=ℝ) k)]
  · linarith only [hu,mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α:=ℝ) k)]

def good (s : List ℕ) (l u : ℝ) :=
  l ≤ (s.map (w 0.78)).sum ∧ (s.map (w 0.90)).sum ≤ u

theorem step (p k : ℕ) (l u a b : ℝ) (s : List ℕ)
    (hp : 1 ≤ (p:ℝ)/2^k) (hp' : 0 < (p:ℝ)) (ha : 0 < (k:ℝ)*0.693147180+low (p/2^k)+0.90)
    (hl : l ≤ 1/(p*((k:ℝ)*0.693147181+high (p/2^k)+0.78))+a)
    (hu : 1/(p*((k:ℝ)*0.693147180+low (p/2^k)+0.90))+b ≤ u)
    (hs : good s a b) : good (p::s) l u := by
  obtain ⟨h₁,h₂⟩ := log_scaled p k hp
  have he : 0 < log p + 0.78 := by
    have hv : 1 ≤ (p:ℝ) := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ((one_le_div (by positivity)).mp hp)
    linarith [Real.log_nonneg hv]
  simp only [good,List.map_cons,List.sum_cons]
  constructor
  · refine hl.trans (add_le_add ?_ hs.1)
    unfold w
    gcongr
  · refine le_trans (add_le_add ?_ hs.2) hu
    unfold w
    gcongr
end Farhi.AppendixB
end

/- FinitePrimes -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

theorem from_293 : good (293::[]) 0.0005282 0.0005188 := by
  refine step 293 8 _ _ 0 0 _ (by norm_num) (by norm_num) ?_ ?_ ?_ (show good [] 0 0 by simp [good])
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_283 : good (283::293::[]) 0.0010780 0.0010588 := by
  refine step 283 8 _ _ 0.0005282 0.0005188 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_293
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_281 : good (281::283::293::[]) 0.0016323 0.0016032 := by
  refine step 281 8 _ _ 0.0010780 0.0010588 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_283
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_277 : good (277::281::283::293::[]) 0.0021959 0.0021567 := by
  refine step 277 8 _ _ 0.0016323 0.0016032 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_281
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_271 : good (271::277::281::283::293::[]) 0.0027739 0.0027244 := by
  refine step 271 8 _ _ 0.0021959 0.0021567 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_277
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_269 : good (269::271::277::281::283::293::[]) 0.0033569 0.0032969 := by
  refine step 269 8 _ _ 0.0027739 0.0027244 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_271
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_263 : good (263::269::271::277::281::283::293::[]) 0.0039553 0.0038845 := by
  refine step 263 8 _ _ 0.0033569 0.0032969 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_269
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_257 : good (257::263::269::271::277::281::283::293::[]) 0.0045699 0.0044880 := by
  refine step 257 8 _ _ 0.0039553 0.0038845 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_263
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_251 : good (251::257::263::269::271::277::281::283::293::[]) 0.0052016 0.0051082 := by
  refine step 251 7 _ _ 0.0045699 0.0044880 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_257
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_241 : good (241::251::257::263::269::271::277::281::283::293::[]) 0.0058638 0.0057582 := by
  refine step 241 7 _ _ 0.0052016 0.0051082 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_251
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_239 : good (239::241::251::257::263::269::271::277::281::283::293::[]) 0.0065324 0.0064145 := by
  refine step 239 7 _ _ 0.0058638 0.0057582 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_241
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_233 : good (233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0072210 0.0070904 := by
  refine step 233 7 _ _ 0.0065324 0.0064145 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_239
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_229 : good (229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0079236 0.0077800 := by
  refine step 229 7 _ _ 0.0072210 0.0070904 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_233
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_227 : good (227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0086334 0.0084766 := by
  refine step 227 7 _ _ 0.0079236 0.0077800 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_229
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_223 : good (223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0093580 0.0091877 := by
  refine step 223 7 _ _ 0.0086334 0.0084766 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_227
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_211 : good (211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0101308 0.0099459 := by
  refine step 211 7 _ _ 0.0093580 0.0091877 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_223
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_199 : good (199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0109581 0.0107574 := by
  refine step 199 7 _ _ 0.0101308 0.0099459 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_211
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_197 : good (197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0117952 0.0115785 := by
  refine step 197 7 _ _ 0.0109581 0.0107574 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_199
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_193 : good (193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0126525 0.0124194 := by
  refine step 193 7 _ _ 0.0117952 0.0115785 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_197
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_191 : good (191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0135203 0.0132706 := by
  refine step 191 7 _ _ 0.0126525 0.0124194 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_193
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_181 : good (181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0144443 0.0141767 := by
  refine step 181 7 _ _ 0.0135203 0.0132706 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_191
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_179 : good (179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0153803 0.0150946 := by
  refine step 179 7 _ _ 0.0144443 0.0141767 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_181
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_173 : good (173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0163544 0.0160497 := by
  refine step 173 7 _ _ 0.0153803 0.0150946 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_179
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_167 : good (167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0173695 0.0170449 := by
  refine step 167 7 _ _ 0.0163544 0.0160497 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_173
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_163 : good (163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0184138 0.0180686 := by
  refine step 163 7 _ _ 0.0173695 0.0170449 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_167
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_157 : good (157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0195050 0.0191381 := by
  refine step 157 7 _ _ 0.0184138 0.0180686 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_163
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_151 : good (151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0206472 0.0202574 := by
  refine step 151 7 _ _ 0.0195050 0.0191381 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_157
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_149 : good (149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0218074 0.0213943 := by
  refine step 149 7 _ _ 0.0206472 0.0202574 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_151
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_139 : good (139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0230662 0.0226275 := by
  refine step 139 7 _ _ 0.0218074 0.0213943 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_149
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_137 : good (137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0243466 0.0238818 := by
  refine step 137 7 _ _ 0.0230662 0.0226275 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_139
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_131 : good (131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0256963 0.0252037 := by
  refine step 131 7 _ _ 0.0243466 0.0238818 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_137
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_127 : good (127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0270962 0.0265746 := by
  refine step 127 6 _ _ 0.0256963 0.0252037 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_131
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_113 : good (113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0287029 0.0281473 := by
  refine step 113 6 _ _ 0.0270962 0.0265746 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_127
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_109 : good (109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0303795 0.0297883 := by
  refine step 109 6 _ _ 0.0287029 0.0281473 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_113
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_107 : good (107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0320933 0.0314655 := by
  refine step 107 6 _ _ 0.0303795 0.0297883 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_109
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_103 : good (103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0338862 0.0332198 := by
  refine step 103 6 _ _ 0.0320933 0.0314655 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_107
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_101 : good (101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0357212 0.0350152 := by
  refine step 101 6 _ _ 0.0338862 0.0332198 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_103
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_97 : good (97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0376463 0.0368984 := by
  refine step 97 6 _ _ 0.0357212 0.0350152 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_101
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_89 : good (89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0397788 0.0389837 := by
  refine step 89 6 _ _ 0.0376463 0.0368984 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_97
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_83 : good (83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0420961 0.0412490 := by
  refine step 83 6 _ _ 0.0397788 0.0389837 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_89
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_79 : good (79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0445541 0.0436513 := by
  refine step 79 6 _ _ 0.0420961 0.0412490 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_83
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_73 : good (73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0472556 0.0462906 := by
  refine step 73 6 _ _ 0.0445541 0.0436513 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_79
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_71 : good (71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0500485 0.0490189 := by
  refine step 71 6 _ _ 0.0472556 0.0462906 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_73
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_67 : good (67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0530426 0.0519429 := by
  refine step 67 6 _ _ 0.0500485 0.0490189 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_71
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_61 : good (61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0563943 0.0552146 := by
  refine step 61 5 _ _ 0.0530426 0.0519429 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_67
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_59 : good (59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0598834 0.0586199 := by
  refine step 59 5 _ _ 0.0563943 0.0552146 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_61
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_53 : good (53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0638552 0.0624941 := by
  refine step 53 5 _ _ 0.0598834 0.0586199 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_59
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_47 : good (47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0684503 0.0669734 := by
  refine step 47 5 _ _ 0.0638552 0.0624941 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_53
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_43 : good (43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0735712 0.0719628 := by
  refine step 43 5 _ _ 0.0684503 0.0669734 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_47
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_41 : good (41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0789989 0.0772496 := by
  refine step 41 5 _ _ 0.0735712 0.0719628 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_43
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_37 : good (37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0851540 0.0832412 := by
  refine step 37 5 _ _ 0.0789989 0.0772496 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_41
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_31 : good (31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.0928088 0.0906844 := by
  refine step 31 4 _ _ 0.0851540 0.0832412 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_37
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_29 : good (29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1011232 0.0987653 := by
  refine step 29 4 _ _ 0.0928088 0.0906844 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_31
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_23 : good (23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1122272 0.1095394 := by
  refine step 23 4 _ _ 0.1011232 0.0987653 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_29
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_19 : good (19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1263585 0.1232299 := by
  refine step 19 4 _ _ 0.1122272 0.1095394 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_23
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_17 : good (17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1426385 0.1389869 := by
  refine step 17 4 _ _ 0.1263585 0.1232299 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_19
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_13 : good (13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1656351 0.1611874 := by
  refine step 13 3 _ _ 0.1426385 0.1389869 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_17
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_11 : good (11::13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.1942416 0.1887533 := by
  refine step 11 3 _ _ 0.1656351 0.1611874 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_13
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_7 : good (7::11::13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.2466486 0.2389508 := by
  refine step 7 2 _ _ 0.1942416 0.1887533 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_11
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_5 : good (5::7::11::13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.3303501 0.3186501 := by
  refine step 5 2 _ _ 0.2466486 0.2389508 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_7
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_3 : good (3::5::7::11::13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.5077859 0.4854326 := by
  refine step 3 1 _ _ 0.3303501 0.3186501 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_5
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem from_2 : good (2::3::5::7::11::13::17::19::23::29::31::37::41::43::47::53::59::61::67::71::73::79::83::89::97::101::103::107::109::113::127::131::137::139::149::151::157::163::167::173::179::181::191::193::197::199::211::223::227::229::233::239::241::251::257::263::269::271::277::281::283::293::[]) 0.8471951 0.7992769 := by
  refine step 2 1 _ _ 0.5077859 0.4854326 _ (by norm_num) (by norm_num) ?_ ?_ ?_ from_3
  all_goals norm_num [high,low,oddSum,error,Finset.sum_range_succ]
end Farhi.AppendixB
end

/- PrimeList -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

def through300 := (List.range 301).filter (fun p => decide (Nat.Prime p))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem enumerate : through300 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293] := by
  decide +kernel

theorem short_eq (h : ℝ) :
    ∑' p, short (log 300) h p = (through300.map (w h)).sum := by
  have hn : through300.Nodup := List.nodup_range.filter _
  have he : through300.toFinset = (Finset.range 301).filter Nat.Prime := by
    ext p
    simp [through300]
  have hw (p : primes) : logp p ≤ log 300 ↔ p.val < 301 := by
    have hp : Nat.Prime p.val := p.property
    rw [logp, Real.log_le_log_iff (by exact_mod_cast hp.pos) (by norm_num)]
    exact_mod_cast (show p.val ≤ 300 ↔ p.val < 301 by omega)
  rw [← List.sum_toFinset (w h) hn,he,← Finset.sum_subtype_eq_sum_filter]
  let S : Finset primes := (Finset.range 301).subtype Nat.Prime
  have hmem (p : primes) : p ∈ S ↔ p.val < 301 := by
    change (⟨p.val,p.property⟩ : {n : ℕ // n.Prime}) ∈ (Finset.range 301).subtype Nat.Prime ↔ _
    rw [Finset.mem_subtype,Finset.mem_range]
  have hf : ∀ p ∉ S, short (log 300) h p = 0 := fun p hp =>
    if_neg fun he => hp ((hmem p).mpr ((hw p).mp he))
  rw [tsum_eq_sum hf]
  exact Finset.sum_congr rfl fun p hp => if_pos ((hw p).mpr ((hmem p).mp hp))

theorem finite_sum :
    0.847 < ∑' p, short (log 300) 0.78 p ∧
    (∑' p, short (log 300) 0.90 p) < 0.800 := by
  rw [short_eq,short_eq,enumerate]
  exact ⟨lt_of_lt_of_le (by norm_num : (0.847:ℝ)<0.8471951) from_2.1,
    lt_of_le_of_lt from_2.2 (by norm_num)⟩
end Farhi.AppendixB
end

/- MainBound -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

theorem log_cut : 5.70 < log 300 ∧ log 300 < 5.71 := by
  obtain ⟨h1,h2⟩ := log_scaled 300 8 (by norm_num)
  norm_num at h1 h2
  refine ⟨lt_of_lt_of_le ?_ h1,lt_of_le_of_lt h2 ?_⟩ <;>
    norm_num [high,low,oddSum,error,Finset.sum_range_succ]

theorem main_bounds :
    0.164 < mainTerm (log 300) 0.78 ∧ mainTerm (log 300) 0.90 < 0.163 := by
  obtain ⟨hl,hu⟩ := log_cut
  have hpos : 0 < log 300 := by linarith
  unfold mainTerm
  constructor
  · apply lt_of_lt_of_le _ (show log (1+0.78/5.71)/0.78 ≤ log (1+0.78/log 300)/0.78 by gcongr)
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
      (log_bounds (by norm_num : (1:ℝ) ≤ 1+0.78/5.71)).1 (by norm_num))
    norm_num [low,oddSum,Finset.sum_range_succ]
  · apply lt_of_le_of_lt (show log (1+0.90/log 300)/0.90 ≤ log (1+0.90/5.70)/0.90 by gcongr)
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_bounds (by norm_num : (1:ℝ) ≤ 1+0.90/5.70)).2 (by norm_num))
    norm_num [high,low,oddSum,error,Finset.sum_range_succ]
end Farhi.AppendixB
end

/- Enclosure -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.AppendixB
variable {x h u a T : ℝ}

/-- The exact partial summation proof in Appendix B, from its cited theorem. -/
theorem from_citation (hr : reciprocalEstimate) :
    ∃ t, 0.78 < t ∧ t < 0.90 ∧ piSum t = 1 := by
  apply crossing
  · have hv := (abs_lt.mp (numeric_tail hr log_cut.1 (by norm_num : (0:ℝ)<0.78))).1
    linarith only [hv,finite_sum.1,main_bounds.1]
  · have hv := (abs_lt.mp (numeric_tail hr log_cut.1 (by norm_num : (0:ℝ)<0.90))).2
    linarith only [hv,finite_sum.2,main_bounds.2]
end Farhi.AppendixB
end

#print axioms Farhi.AppendixB.sum_recips
#print axioms Farhi.AppendixB.sum_rest
#print axioms Farhi.AppendixB.split
#print axioms Farhi.AppendixB.one_kernel
#print axioms Farhi.AppendixB.one_term
#print axioms Farhi.AppendixB.series_at
#print axioms Farhi.AppendixB.partial_summation
#print axioms Farhi.AppendixB.model_deriv
#print axioms Farhi.AppendixB.model_limit
#print axioms Farhi.AppendixB.integral_model
#print axioms Farhi.AppendixB.integral_error
#print axioms Farhi.AppendixB.after_cut
#print axioms Farhi.AppendixB.numeric_tail
#print axioms Farhi.AppendixB.log_series
#print axioms Farhi.AppendixB.log_bounds
#print axioms Farhi.AppendixB.log_two
#print axioms Farhi.AppendixB.log_scaled
#print axioms Farhi.AppendixB.step
#print axioms Farhi.AppendixB.from_293
#print axioms Farhi.AppendixB.from_283
#print axioms Farhi.AppendixB.from_281
#print axioms Farhi.AppendixB.from_277
#print axioms Farhi.AppendixB.from_271
#print axioms Farhi.AppendixB.from_269
#print axioms Farhi.AppendixB.from_263
#print axioms Farhi.AppendixB.from_257
#print axioms Farhi.AppendixB.from_251
#print axioms Farhi.AppendixB.from_241
#print axioms Farhi.AppendixB.from_239
#print axioms Farhi.AppendixB.from_233
#print axioms Farhi.AppendixB.from_229
#print axioms Farhi.AppendixB.from_227
#print axioms Farhi.AppendixB.from_223
#print axioms Farhi.AppendixB.from_211
#print axioms Farhi.AppendixB.from_199
#print axioms Farhi.AppendixB.from_197
#print axioms Farhi.AppendixB.from_193
#print axioms Farhi.AppendixB.from_191
#print axioms Farhi.AppendixB.from_181
#print axioms Farhi.AppendixB.from_179
#print axioms Farhi.AppendixB.from_173
#print axioms Farhi.AppendixB.from_167
#print axioms Farhi.AppendixB.from_163
#print axioms Farhi.AppendixB.from_157
#print axioms Farhi.AppendixB.from_151
#print axioms Farhi.AppendixB.from_149
#print axioms Farhi.AppendixB.from_139
#print axioms Farhi.AppendixB.from_137
#print axioms Farhi.AppendixB.from_131
#print axioms Farhi.AppendixB.from_127
#print axioms Farhi.AppendixB.from_113
#print axioms Farhi.AppendixB.from_109
#print axioms Farhi.AppendixB.from_107
#print axioms Farhi.AppendixB.from_103
#print axioms Farhi.AppendixB.from_101
#print axioms Farhi.AppendixB.from_97
#print axioms Farhi.AppendixB.from_89
#print axioms Farhi.AppendixB.from_83
#print axioms Farhi.AppendixB.from_79
#print axioms Farhi.AppendixB.from_73
#print axioms Farhi.AppendixB.from_71
#print axioms Farhi.AppendixB.from_67
#print axioms Farhi.AppendixB.from_61
#print axioms Farhi.AppendixB.from_59
#print axioms Farhi.AppendixB.from_53
#print axioms Farhi.AppendixB.from_47
#print axioms Farhi.AppendixB.from_43
#print axioms Farhi.AppendixB.from_41
#print axioms Farhi.AppendixB.from_37
#print axioms Farhi.AppendixB.from_31
#print axioms Farhi.AppendixB.from_29
#print axioms Farhi.AppendixB.from_23
#print axioms Farhi.AppendixB.from_19
#print axioms Farhi.AppendixB.from_17
#print axioms Farhi.AppendixB.from_13
#print axioms Farhi.AppendixB.from_11
#print axioms Farhi.AppendixB.from_7
#print axioms Farhi.AppendixB.from_5
#print axioms Farhi.AppendixB.from_3
#print axioms Farhi.AppendixB.from_2
#print axioms Farhi.AppendixB.enumerate
#print axioms Farhi.AppendixB.short_eq
#print axioms Farhi.AppendixB.finite_sum
#print axioms Farhi.AppendixB.log_cut
#print axioms Farhi.AppendixB.main_bounds
#print axioms Farhi.AppendixB.from_citation
