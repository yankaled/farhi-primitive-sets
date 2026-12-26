import PrimeErrors
import AbelEstimates

/- ProductError -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

variable {ι : Type} {f g : ι → ℝ}

theorem abs_sum (hf : Summable f) : |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.norm

theorem sum_bound (hg : Summable g) (h : ∀ i, |f i| ≤ g i) :
    Summable f ∧ (∑' i, |f i|) ≤ ∑' i, g i := by
  have hf : Summable f := hg.of_norm_bounded (fun i => by rw [Real.norm_eq_abs]; exact h i)
  exact ⟨hf,hf.abs.tsum_le_tsum h hg⟩

theorem log_error (hx : |x| ≤ u) (hu : u ≤ 1/2) :
    |x+log (1-x)| ≤ 2*u*|x| := by
  have h := Real.abs_log_sub_add_sum_range_le (by linarith : |x| < 1) 1
  norm_num at h
  apply h.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  have h0 := abs_nonneg x
  have h1 := mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1-|x|)
    (show 0 ≤ 2*u*|x| from mul_nonneg (by linarith) h0)
  nlinarith [mul_le_mul_of_nonneg_right hx h0,sq_abs x]

theorem product_error (hf : Summable f) (hx : (∑' i, |f i|) ≤ u) (hu : u ≤ 1/2) :
    |(∏' i, (1-f i)) - (1-∑' i, f i)| ≤ 6*u^2 := by
  let g := fun i => log (1-f i)
  have h0 := (abs_nonneg _).trans ((abs_sum hf).trans hx)
  have hb (i : ι) : |f i| ≤ u := (hf.abs.le_tsum i (fun j _ => abs_nonneg _)).trans hx
  have hg : Summable g := Real.summable_log_one_add_of_summable hf.neg
  have hp (i : ι) : 0 < 1-f i := by linarith [le_abs_self (f i),hb i]
  obtain ⟨ha,h⟩ := sum_bound (f := fun i => f i+g i) (hf.abs.mul_left (2*u))
    (fun i => log_error (hb i) hu)
  have h1 := (abs_sum ha).trans h
  rw [hf.tsum_add hg,tsum_mul_left] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*u))
  have h3 : |∑' i, g i| ≤ 2*u := by
    have hi := (abs_sum hf).trans hx
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp hi).1,(abs_le.mp hi).2]
  have h4 := Real.abs_exp_sub_one_sub_id_le (h3.trans (by linarith))
  rw [(series_exp (fun i => 1-f i) hp hg).tprod_eq]
  change |exp (∑' i, g i) - (1-∑' i, f i)| ≤ _
  have h5 : (∑' i, g i)^2 ≤ (2*u)^2 := sq_le_sq.mpr (h3.trans (le_abs_self _))
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h2).1,(abs_le.mp h2).2,h5]
end Farhi.Paper.OddProof
end

/- SumErrors -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def coeffA (n : ℕ) (t : ℝ) (p : OddPrime) := αp p.val (n.factorization p.val) t
def smallC := 1000*constM
def bigC := 6*smallC^2 + 5000000*constM

theorem c_pos : 0 < smallC := mul_pos (by norm_num) const_pos
theorem c_le : smallC ≤ bigC := by
  unfold bigC smallC
  nlinarith [const_pos]

theorem sum_errors (hn : 2 ≤ n) (ht : 0 < t) (hh : 100 ≤ Odd.H t) (hL : L n ≤ exp (2*Odd.H t)) :
    let H := Odd.H t
    Summable (coeffA n t) ∧ (∑' p, |coeffA n t p|) ≤ smallC*H*log H ∧
    (∑' p, |A n H p|) ≤ smallC*H*log H ∧ (∑' p, |Odd.V n H p|) ≤ smallC*H*log H ∧
    |(∑' p, coeffA n t p) - Ao n t| ≤ 2500*constM*t*H^3 := by
  let H := Odd.H t
  have hH : 1 ≤ H := by unfold H; linarith
  have h0 : 0 < H := by linarith
  have hl := log_nonneg hH
  obtain ⟨hs,hi,h1,h2⟩ := mertens hH hn hL
  have hm := mb hh
  have hb : ∀ a : ℝ, 0 ≤ a → a ≤ 9 →
      (∑' p, a*M H*weights n p) ≤ smallC*H*log H := by
    intro a ha ha'
    rw [tsum_mul_left]
    have hc := const_pos
    have hw : 0 ≤ ∑' p, weights n p := tsum_nonneg (fun p => (wt_bounds (p3 p) _).1.le)
    apply (mul_le_mul (mul_le_mul ha' hm.2.1 (by positivity) (by norm_num)) h1 hw (by positivity)).trans
    unfold smallC
    change 9*(101*log H)*(constM*H) ≤ _
    linarith only [show 0 ≤ constM*H*log H by positivity]
  obtain ⟨hf,hf'⟩ := sum_bound (f := coeffA n t) (hs.mul_left ((9:ℝ)*M H))
    (fun p => (approx (p3 p) ht hh _).2.1)
  have ha (p : OddPrime) : |A n H p| ≤ 9*M H*weights n p := by
    rw [a_eq]; exact (approx (p3 p) ht hh _).1
  have hv (p : OddPrime) : |Odd.V n H p| ≤ 8*M H*weights n p := by
    rw [v_eq]; exact v_size (p3 p) hh _
  have ha' := sum_bound (hs.mul_left _) ha
  have hv' := sum_bound (hs.mul_left _) hv
  refine ⟨hf,hf'.trans (hb 9 (by norm_num) le_rfl),
    ha'.2.trans (hb 9 (by norm_num) le_rfl),hv'.2.trans (hb 8 (by norm_num) (by norm_num)),?_⟩
  have he (p : OddPrime) : |coeffA n t p-A n H p| ≤ 12*t*M H*high n p := by
    rw [a_eq]; exact (approx (p3 p) ht hh _).2.2
  obtain ⟨hg,hg'⟩ := sum_bound (hi.mul_left _) he
  have h := (abs_sum hg).trans hg'
  rw [hf.tsum_sub ha'.1,tsum_mul_left] at h
  apply h.trans
  have hn' : 0 ≤ ∑' p, high n p := tsum_nonneg (fun p =>
    mul_nonneg (by linarith [lp (p3 p)]) (wt_bounds (p3 p) _).1.le)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hm.2.2 (by positivity : 0 ≤ 12*t)) h2 hn' (by positivity)).trans
  have := const_pos
  linarith only [show 0 < constM*t*(Odd.H t)^3 by have : 0 < Odd.H t := h0; positivity]
end Farhi.Paper.OddProof
end

/- Expand -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem expanded (hn : 2 ≤ n) (ht : 0 < t) (hh : 100 ≤ Odd.H t) (hL : L n ≤ exp (2*Odd.H t))
    (hs : t*smallC*(Odd.H t)^2 ≤ 1/2) :
    |Endpoint.prod n t-(1-t*Ao n t)| ≤ bigC*t^2*(Odd.H t)^5 := by
  let H := Odd.H t
  have h1 : 1 ≤ H := by unfold H; linarith
  have hp : 0 < H := by linarith
  obtain ⟨hf,hb,_,_,he⟩ := sum_errors hn ht hh hL
  have hx : (∑' p, |t*coeffA n t p|) ≤ t*smallC*H^2 := by
    simp only [abs_mul,abs_of_pos ht,tsum_mul_left]
    have hi := c_pos
    have hu := mul_le_mul_of_nonneg_left (show log H ≤ H by linarith [log_le_sub_one_of_pos hp])
      (show 0 ≤ smallC*H by positivity)
    exact (mul_le_mul_of_nonneg_left (hb.trans hu) ht.le).trans_eq (by ring)
  have h := product_error (hf.mul_left t) hx hs
  rw [tsum_mul_left] at h
  apply (abs_sub_le _ (1-t*∑' p, coeffA n t p) _).trans
  apply (add_le_add h le_rfl).trans
  rw [show (1-t*∑' p, coeffA n t p)-(1-t*Ao n t) = -(t*((∑' p, coeffA n t p)-Ao n t)) by ring,
    abs_neg,abs_mul,abs_of_pos ht]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he ht.le)).trans
  have hm := const_pos
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 4 ≤ 5))
    (show 0 ≤ smallC^2*t^2 by positivity)
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 3 ≤ 5))
    (show 0 ≤ constM*t^2 by positivity)
  change 6*(t*smallC*H^2)^2+t*(2500*constM*t*H^3) ≤ bigC*t^2*H^5
  unfold bigC
  linarith only [ha,hb',show 0 < constM*t^2*H^5 by positivity]

theorem rate_bound (hn : 2 ≤ n) (ht : 0 < t) (ht' : t ≤ exp (-1000))
    (hL : L n ≤ exp (2*Odd.H t)) (hs : 18*t*M (Odd.H t) ≤ 1) :
    Vo n t-bigC*t*(Odd.H t)^5 ≤ Endpoint.extra n t := by
  let H := Odd.H t
  have hh : 100 ≤ H := by unfold H; linarith [Hbound ht ht']
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  obtain ⟨_,hi,_,h2⟩ := mertens h1 hn hL
  apply le_trans _ (speed_lower n ht ht' hs hi)
  apply sub_le_sub_left
  have hn' : 0 ≤ ∑' p, high n p := tsum_nonneg (fun p =>
    mul_nonneg (by linarith [lp (p3 p)]) (wt_bounds (p3 p) _).1.le)
  have hi' := pow_le_pow_left₀ (show (0:ℝ) ≤ M H by positivity) (mb hh).2.2 2
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 208*t)) h2 hn' (by positivity)).trans
  have hm := const_pos
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 4 ≤ 5))
    (show 0 ≤ constM*t by positivity)
  change _ ≤ bigC*t*H^5
  unfold bigC
  linarith only [h3,show 0 ≤ smallC^2*t*H^5 by positivity,show 0 < constM*t*H^5 by positivity]
end Farhi.Paper.OddProof
end

/- Twelve -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem lemma12 :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ exp (-10000) ∧
    ∀ t ∈ Ioc (0:ℝ) δ, ∀ n : ℕ, 2 ≤ n → L n ≤ t^(-2:ℝ) →
      (∑' p, (|A n (Odd.H t) p|+|Odd.V n (Odd.H t) p|)) ≤ K*Odd.H t*log (Odd.H t) ∧
      |Endpoint.prod n t-(1-t*Ao n t)| ≤ K*t^2*(Odd.H t)^5 ∧
      Vo n t-K*t*(Odd.H t)^5 ≤ Endpoint.extra n t := by
  have hm := c_pos
  have hm' := hm.trans_le c_le
  have htiny := (tiny 2 (by positivity : 0 < 1/(2*smallC))).and
    (tiny 1 (by norm_num : (0:ℝ) < 1/1818))
  obtain ⟨s,hs,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htiny
  have hs' : 0 < s := hs
  refine ⟨2*bigC,min (s/2) (exp (-10000)),by positivity,by positivity,min_le_right _ _,?_⟩
  intro t ht n hn hL
  have hp := ht.1
  have he := le_min_iff.mp ht.2
  have ht' := he.2.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  have hh : 100 ≤ Odd.H t := by linarith [Hbound hp ht']
  have h0 : 0 < Odd.H t := by linarith
  have hl := log_nonneg (show 1 ≤ Odd.H t by linarith)
  rw [rpow_def_of_pos hp,show log t * -2 = 2*Odd.H t by unfold Odd.H; ring] at hL
  obtain ⟨h1,h2⟩ := h (show t ∈ Ioo 0 s from ⟨hp,by linarith [he.1]⟩)
  rw [le_div_iff₀ (by positivity : 0 < 2*smallC)] at h1
  rw [pow_one] at h2
  have hc : 18*t*M (Odd.H t) ≤ 1 := by
    linarith only [h2,mul_le_mul_of_nonneg_left (mb hh).2.2 hp.le]
  have hf := expanded hn hp hh hL (by linarith only [h1])
  have hg := rate_bound hn hp ht' hL hc
  obtain ⟨ha,hv⟩ := av_summable n hh
  obtain ⟨_,_,ha',hv',_⟩ := sum_errors hn hp hh hL
  rw [ha.abs.tsum_add hv.abs]
  exact ⟨by linarith only [ha',hv',mul_le_mul_of_nonneg_right c_le (show 0 ≤ Odd.H t*log (Odd.H t) by positivity)],
    hf.trans (by linarith [show 0 < bigC*t^2*(Odd.H t)^5 by positivity]),
    le_trans (by linarith [show 0 < bigC*t*(Odd.H t)^5 by positivity]) hg⟩

theorem odd_bounds : OddBounds := by
  obtain ⟨K,δ,hk,hd,hr,hs⟩ := lemma12
  refine ⟨K,hk.le,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with t h0 hu n hn hL
  have ht : 0 < t := h0
  have he : t ≤ δ := (show t < δ from hu).le
  have hh : 100 ≤ Odd.H t := by linarith [Binary.largeH ht (he.trans hr)]
  have hx := hs t ⟨ht,he⟩ n hn (by
    rw [rpow_def_of_pos ht,show log t * -2 = 2*Odd.H t by unfold Odd.H; ring]
    exact hL)
  obtain ⟨ha,hv⟩ := av_summable n hh
  obtain ⟨hb,hp,hq⟩ := hx
  rw [ha.abs.tsum_add hv.abs] at hb
  exact ⟨(abs_sum ha).trans ((le_add_of_nonneg_right (tsum_nonneg fun _ => abs_nonneg _)).trans hb),
    (abs_sum hv).trans ((le_add_of_nonneg_left (tsum_nonneg fun _ => abs_nonneg _)).trans hb),hp,hq⟩
end Farhi.Paper.OddProof
end

/- UpperResults -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem exit_zero : Laplace.ExitBound 0 := first_bound odd_bounds

theorem exit_modified {α : ℝ} (ha : 0 < α) (ha' : α < 2) :
    Laplace.ExitBound α := second_bound odd_bounds ha ha'

theorem theorem2_upper : ∀ᶠ X in atTop, strictTail (W Cstar 0) X :=
  (upper_reduction le_rfl (by norm_num) (Laplace.upper le_rfl exit_zero) le_rfl
    (by simp)).mono (fun _ h => h.1)

theorem corollary3_weighted : WeightedCorollary3 :=
  fun _ hc => upper_reduction le_rfl (by norm_num) (Laplace.upper le_rfl exit_zero) hc (by simp)

theorem theorem15_upper {D : ℝ} (hd : D < 4*b) :
    ∀ᶠ X in atTop, sharpTail (W Cstar D) X := by
  have hb := b_pos
  have hx : max 0 (D/(2*b)) < 2 := max_lt (by norm_num)
    ((div_lt_iff₀ (by positivity : 0 < 2*b)).mpr (by linarith))
  obtain ⟨α,ha,ha'⟩ := exists_between hx
  obtain ⟨h0,h1⟩ := max_lt_iff.mp ha
  have he : D ≤ 2*b*α := by linarith [(div_lt_iff₀ (by positivity : 0 < 2*b)).mp h1]
  exact upper_reduction h0.le ha'.le (Laplace.upper h0.le (exit_modified h0 ha')) le_rfl he

theorem theorem2 (hl : ∀ β > betaStar, PoleProof.Replacement β) :
    Theorem2 ∧ WeightedCorollary3 := PoleProof.theorem2_reduced exit_zero hl

theorem theorem15 {δ K : ℝ} (hr : 0 < δ) (hr' : log δ ≤ -1) (hk : shift < K)
    (h : AtEquality.Base δ) (hg : AtEquality.Added δ K) : Theorem15 :=
  AtEquality.theorem15_reduced (fun _ ha ha' => exit_modified ha ha') hr hr' hk h hg
end Farhi.Paper.OddProof
end

#print axioms Farhi.Paper.OddProof.abs_sum
#print axioms Farhi.Paper.OddProof.sum_bound
#print axioms Farhi.Paper.OddProof.log_error
#print axioms Farhi.Paper.OddProof.product_error
#print axioms Farhi.Paper.OddProof.c_pos
#print axioms Farhi.Paper.OddProof.c_le
#print axioms Farhi.Paper.OddProof.sum_errors
#print axioms Farhi.Paper.OddProof.expanded
#print axioms Farhi.Paper.OddProof.rate_bound
#print axioms Farhi.Paper.OddProof.lemma12
#print axioms Farhi.Paper.OddProof.odd_bounds
#print axioms Farhi.Paper.OddProof.exit_zero
#print axioms Farhi.Paper.OddProof.exit_modified
#print axioms Farhi.Paper.OddProof.theorem2_upper
#print axioms Farhi.Paper.OddProof.corollary3_weighted
#print axioms Farhi.Paper.OddProof.theorem15_upper
#print axioms Farhi.Paper.OddProof.theorem2
#print axioms Farhi.Paper.OddProof.theorem15
