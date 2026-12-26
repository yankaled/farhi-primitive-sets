import PrimeBounds

/- PrimeCell -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem d_dot (hp : 3 ≤ p) (hh : 100 ≤ H) (h : ℕ) :
    0 ≤ d p h H ∧ d p h H ≤ 3*(M H:ℝ)*(log p/p) ∧
    0 ≤ dot p h H ∧ dot p h H ≤ 3*(M H:ℝ)*(log p/p) := by
  have hp' : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  have ha := apos hp hh h
  have hn : 0 ≤ d p h H := le_max_right _ _
  by_cases hb : a p h H < h*δ p
  · have he : d p h H = h*δ p - a p h H := max_eq_left (by linarith)
    have hm : h ≤ M H := by
      by_contra h'
      have hz := vanishes hp hh (le_of_not_ge h')
      linarith
    have hδ : δ p ≤ 3*(log p/p) := by
      unfold δ
      have : 0 < p-2 := by linarith
      field_simp
      nlinarith
    have hu : (h:ℝ)*δ p ≤ 3*(M H:ℝ)*(log p/p) :=
      (mul_le_mul (by exact_mod_cast hm : (h:ℝ) ≤ M H) hδ (δpos hp).le (by positivity)).trans_eq (by ring)
    have hd : 3*a p h H/(H+1+h) ≤ a p h H := by
      rw [div_le_iff₀ (by linarith : 0 < H+1+h)]
      nlinarith [show 0 ≤ a p h H*h by positivity]
    rw [dot,if_pos hb]
    exact ⟨hn,by linarith,div_nonneg (by positivity) (by linarith),by linarith⟩
  · have he : d p h H = 0 := max_eq_right (by linarith)
    rw [dot,if_neg hb,he]
    exact ⟨le_rfl,by positivity,le_rfl,by positivity⟩

def R (p t : ℝ) := r p t/(1-r p t)
def R₀ (p : ℝ) := 1/(p-1)

theorem R_bounds (hp : 3 ≤ p) (ht : 0 < t) :
    0 ≤ R p t ∧ R p t ≤ R₀ p ∧ R₀ p ≤ 2/p ∧
    |R p t - R₀ p| ≤ 4*t*(log p/p) := by
  have hp' : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  have hr : 0 < r p t := exp_pos _
  have he : 1/2 ≤ 1-r p t := by linarith [r_lt hp ht]
  have hr' : 0 < 1-r p t := by linarith
  have h1 : 0 < p-1 := by linarith
  have hx : p*r p t = exp (-(t*log p)) := by
    rw [r,show -(1+t)*log p = -log p+ -(t*log p) by ring,exp_add,exp_neg,exp_log hp']
    field_simp
  have hu : p*r p t ≤ 1 := hx.le.trans (exp_le_one_iff.mpr (by nlinarith))
  have hu' : R p t ≤ R₀ p := by
    rw [R,R₀,div_le_div_iff₀ hr' h1]
    linarith
  refine ⟨div_nonneg hr.le hr'.le,hu',?_,?_⟩
  · rw [R₀,div_le_div_iff₀ h1 hp']; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hu'),neg_sub,R,R₀,div_sub_div _ _ h1.ne' hr'.ne',
      div_le_iff₀ (by positivity)]
    have hh : p/4 ≤ (p-1)*(1-r p t) := by nlinarith
    have hi := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*t*(log p/p) by positivity)
    have ht' : 4*t*(log p/p)*(p/4) = t*log p := by field_simp
    linarith only [hi,ht',add_one_le_exp (-(t*log p)),hx]

theorem difference (hp : 3 ≤ p) (hh : 100 ≤ H) (h : ℕ) :
    |d p h H-d p (h+1) H| ≤ 3*(M H:ℝ)*(log p/p) := by
  obtain ⟨h1,h2,_⟩ := d_dot hp hh h
  obtain ⟨h3,h4,_⟩ := d_dot hp hh (h+1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem weight_cmp (hp : 3 ≤ p) (h : ℕ) :
    log p/p*(1/p) ≤ wt p h ∧ wt p h ≤ log p/p ∧ log p/p ≤ log p*cut p h := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < log p := by linarith [lp hp]
  obtain ⟨hl,hu⟩ := cut_bounds hp h
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),mul_le_of_le_one_right (by positivity) hu,
    by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hl h1.le⟩
end Farhi.Paper.OddProof
end

/- ApproxA -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def aa (p : ℝ) (h : ℕ) (H : ℝ) := d p h H + R₀ p*(d p h H-d p (h+1) H)
def X (p : ℝ) (h : ℕ) (H : ℝ) :=
  (min h (M H):ℕ)*log p + d p (h+1) H - dot p (h+1) H
def vv (p : ℝ) (h : ℕ) (H : ℝ) := R₀ p * X p h H

theorem a_eq (p : OddPrime) (n : ℕ) (H : ℝ) :
    A n H p = aa p.val (n.factorization p.val) H := by
  have h : 0 < (p.val:ℝ)-1 := by linarith [p3 p]
  simp only [A,aa,R₀]
  field_simp; ring
theorem v_eq (p : OddPrime) (n : ℕ) (H : ℝ) :
    Odd.V n H p = vv p.val (n.factorization p.val) H := by
  simp only [Odd.V,vv,X,R₀]; ring

theorem α_eq (hp : 3 ≤ p) (ht : 0 < t) (h : ℕ) :
    αp p h t = d p h (Odd.H t) + R p t*(d p h (Odd.H t)-d p (h+1) (Odd.H t)) := by
  have he : 0 < 1-r p t := by linarith [r_lt hp ht]
  unfold αp R
  field_simp; ring

theorem a_size (hp : 3 ≤ p) (hh : 100 ≤ H) (h : ℕ) (hu : |u| ≤ 2/p) :
    |d p h H+u*(d p h H-d p (h+1) H)| ≤ 9*M H*wt p h := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < log p := by linarith [lp hp]
  have hd : |d p h H| ≤ 3*(M H:ℝ)*wt p h := by
    rw [abs_of_nonneg (d_dot hp hh h).1]
    by_cases he : h = 0
    · subst h
      have h0 : d p 0 H = 0 := by simp [d,(apos hp hh 0).le]
      rw [h0]; have := (wt_bounds hp 0).1; positivity
    · simpa [wt,cut,he] using (d_dot hp hh h).2.1
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hi := mul_le_mul hu (difference hp hh h) (abs_nonneg _) (by positivity)
  have hj := mul_le_mul_of_nonneg_left (weight_cmp hp h).1 (show 0 ≤ (M H:ℝ) by positivity)
  linarith only [hd,hi,hj,show 2/p*(3*(M H:ℝ)*(log p/p)) = 6*(M H:ℝ)*(log p/p*(1/p)) by ring]

theorem approx (hp : 3 ≤ p) (ht : 0 < t) (hh : 100 ≤ Odd.H t) (h : ℕ) :
    |aa p h (Odd.H t)| ≤ 9*M (Odd.H t)*wt p h ∧ |αp p h t| ≤ 9*M (Odd.H t)*wt p h ∧
    |αp p h t-aa p h (Odd.H t)| ≤ 12*t*M (Odd.H t)*(log p*wt p h) := by
  obtain ⟨h1,h2,h3,h4⟩ := R_bounds hp ht
  have h0 : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  rw [α_eq hp ht h,aa]
  refine ⟨a_size hp hh h ((abs_of_nonneg (h1.trans h2)).le.trans h3),
    a_size hp hh h ((abs_of_nonneg h1).le.trans (h2.trans h3)),?_⟩
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  apply (mul_le_mul h4 (difference hp hh h) (abs_nonneg _) (by positivity)).trans
  have he := mul_le_mul_of_nonneg_left (weight_cmp hp h).1
    (show 0 ≤ 12*t*(M (Odd.H t):ℝ)*log p by positivity)
  convert he using 1 <;> ring
end Farhi.Paper.OddProof
end

/- ApproxV -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem x_bound (hp : 3 ≤ p) (hh : 100 ≤ H) (h : ℕ) :
    |X p h H| ≤ 4*(M H:ℝ)*(log p*cut p h) := by
  have h0 : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  have hm : ((min h (M H) : ℕ) : ℝ) ≤ M H*cut p h := by
    by_cases he : h = 0
    · simp [he,cut]; positivity
    · simp [cut,he]
  have hw := mul_le_mul_of_nonneg_right hm hl.le
  have hc := mul_le_mul_of_nonneg_left (weight_cmp hp h).2.2 (Nat.cast_nonneg (α := ℝ) (M H))
  obtain ⟨h1,h2,h3,h4⟩ := d_dot hp hh (h+1)
  unfold X
  apply abs_le.mpr
  constructor <;> linarith [show 0 ≤ ((min h (M H):ℕ):ℝ)*log p by positivity]

theorem v_size (hp : 3 ≤ p) (hh : 100 ≤ H) (h : ℕ) :
    |vv p h H| ≤ 8*M H*wt p h := by
  have hr0 : 0 < R₀ p := div_pos zero_lt_one (by linarith)
  have h0 : 0 < p := by linarith
  rw [vv,abs_mul,abs_of_pos hr0]
  apply (mul_le_mul (R_bounds hp zero_lt_one).2.2.1 (x_bound hp hh h) (abs_nonneg _) (by positivity)).trans
  unfold wt; exact le_of_eq (by ring)

theorem y_bound (hp : 3 ≤ p) (ht : 0 < t) (hh : 100 ≤ Odd.H t) (h : ℕ) :
    |((h:ℝ)+1)*d p (h+1) (Odd.H t)-αp p h t| ≤
      12*(M (Odd.H t):ℝ)^2*(log p*cut p h) := by
  let m : ℝ := M (Odd.H t)
  have hm : 1 ≤ m := (mb hh).1
  have hm' : 0 < m := by linarith
  have h0 : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  have hw := (weight_cmp hp h).2
  have hx : ((h:ℝ)+1)*d p (h+1) (Odd.H t) ≤ 3*m^2*(log p/p) := by
    by_cases hg : M (Odd.H t) ≤ h+1
    · rw [vanishes hp hh hg,mul_zero]; positivity
    have hi : (h:ℝ)+1 ≤ m := by unfold m; exact_mod_cast (show h+1 ≤ M (Odd.H t) by omega)
    obtain ⟨hd,hd',_⟩ := d_dot hp hh (h+1)
    exact (mul_le_mul hi hd' hd hm'.le).trans_eq (by unfold m; ring)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (by positivity) (d_dot hp hh (h+1)).1)]
  apply (add_le_add hx (approx hp ht hh h).2.1).trans
  have hz := mul_le_mul_of_nonneg_left hw.2 (sq_nonneg m)
  have h3 := mul_le_mul_of_nonneg_left hw.1 hm'.le
  have h4 := mul_le_mul_of_nonneg_right (show m ≤ m^2 by nlinarith) (by positivity : 0 ≤ log p/p)
  change 3*m^2*(log p/p)+9*m*wt p h ≤ 12*m^2*(log p*cut p h)
  linarith only [hz,h3,h4]
end Farhi.Paper.OddProof
end

/- RateRatio -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

def ratio (p : ℝ) (h : ℕ) (t : ℝ) := R p t/cp p h t
theorem safe (hp : 3 ≤ p) (ht : 0 < t) (hh : 100 ≤ Odd.H t)
    (hs : 18*t*M (Odd.H t) ≤ 1) (h : ℕ) :
    |t*αp p h t| ≤ 1/2 := by
  rw [abs_mul,abs_of_pos ht]
  have hu := (approx hp ht hh h).2.1
  have hi := mul_le_mul_of_nonneg_left (wt_bounds hp h).2 (show 0 ≤ 9*(M (Odd.H t):ℝ) by positivity)
  exact (mul_le_mul_of_nonneg_left (hu.trans hi) ht.le).trans (by linarith)

theorem ratio_bounds (hp : 3 ≤ p) (ht : 0 < t) (hh : 100 ≤ Odd.H t)
    (hs : 18*t*M (Odd.H t) ≤ 1) (h : ℕ) :
    0 ≤ ratio p h t ∧ ratio p h t ≤ 4/p ∧
    |ratio p h t-R₀ p| ≤ 40*t*M (Odd.H t)*(log p/p) := by
  let m : ℝ := M (Odd.H t)
  have hm : 1 ≤ m := (mb hh).1
  have hp' : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  obtain ⟨h1,h2,h3,h4⟩ := R_bounds hp ht
  have hc : 1/2 ≤ cp p h t := by rw [cp]; linarith [(abs_le.mp (safe hp ht hh hs h)).2]
  have hc' : 0 < cp p h t := by linarith
  have hR : R p t ≤ 2/p := h2.trans h3
  have hR' : R p t ≤ 2 := hR.trans ((div_le_iff₀ hp').mpr (by linarith))
  have hu : ratio p h t ≤ 2*R p t := by
    rw [ratio,div_le_iff₀ hc']; nlinarith
  have hn : 0 ≤ ratio p h t := div_nonneg h1 hc'.le
  refine ⟨hn,hu.trans (by linarith [show 4/p = 2*(2/p) by ring]),?_⟩
  have he : ratio p h t - R p t = ratio p h t * (t*αp p h t) := by
    have hv : ratio p h t*cp p h t = R p t := div_mul_cancel₀ _ hc'.ne'
    unfold cp at hv
    linarith
  have ha : |αp p h t| ≤ 9*m*(log p/p) :=
    (approx hp ht hh h).2.1.trans (mul_le_mul_of_nonneg_left (weight_cmp hp h).2.1 (by positivity))
  apply (abs_sub_le _ (R p t) _).trans
  rw [he,abs_mul,abs_of_nonneg hn,abs_mul,abs_of_pos ht]
  apply (add_le_add (mul_le_mul (show ratio p h t ≤ 4 by linarith)
    (mul_le_mul_of_nonneg_left ha ht.le) (by positivity) (by norm_num)) h4).trans
  change _ ≤ 40*t*m*(log p/p)
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ t*(log p/p) by positivity)]

theorem truncate_X (p : ℝ) (h : ℕ) (H : ℝ) (hp : 3 ≤ p) :
    X p h H ≤ h*log p + d p (h+1) H - dot p (h+1) H := by
  have hh : ((min h (M H):ℕ):ℝ) ≤ h := by exact_mod_cast min_le_left h (M H)
  unfold X
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ log p by linarith [lp hp])]
end Farhi.Paper.OddProof
end

/- Speed -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.OddProof
open Endpoint Odd
variable {p H x y s t u m : ℝ} {n h : ℕ}

theorem one_excess (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000))
    (hs : 18*t*M (Odd.H t) ≤ 1) (h : ℕ) :
    vv p h (Odd.H t) - 208*t*(M (Odd.H t):ℝ)^2*(log p*wt p h) ≤
      out p (h+1) t / Odd.q p h t - r p t*log p/(1-r p t) := by
  let H := Odd.H t
  let m : ℝ := M H
  let Y := ((h:ℝ)+1)*d p (h+1) H-αp p h t
  let F := ratio p h t
  have hh : 100 ≤ H := by unfold H; linarith [Hbound ht ht']
  have h0 : 0 < p := by linarith
  have hl : 0 < log p := by linarith [lp hp]
  obtain ⟨hn,hu,he⟩ := ratio_bounds hp ht hh hs h
  have h1 : |(F-R₀ p)*X p h H| ≤ 160*t*m^2*(log p*wt p h) := by
    rw [abs_mul]
    apply (mul_le_mul he (x_bound hp hh h) (abs_nonneg _) (by positivity)).trans
    unfold wt m H
    exact le_of_eq (by ring)
  have h2 : |F*(t*log p*Y)| ≤ 48*t*m^2*(log p*wt p h) := by
    rw [abs_mul,abs_of_nonneg hn,abs_mul,abs_of_pos (mul_pos ht hl)]
    apply (mul_le_mul hu (mul_le_mul_of_nonneg_left (y_bound hp ht hh h)
      (mul_pos ht hl).le) (by positivity) (by positivity)).trans
    unfold wt m H
    exact le_of_eq (by ring)
  rw [excess hp ht ht' h,show r p t / ((1-r p t)*cp p h t) = F by
    unfold F ratio R; rw [div_div]]
  have h3 := mul_le_mul_of_nonneg_left (truncate_X p h H hp) hn
  change R₀ p*X p h H-208*t*m^2*(log p*wt p h) ≤
    F*(h*log p+d p (h+1) H-dot p (h+1) H-t*log p*Y)
  change F*X p h H ≤ F*_ at h3
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,h3]

def speed (n : ℕ) (t : ℝ) (p : OddPrime) :=
  out p.val (n.factorization p.val+1) t / Odd.q p.val (n.factorization p.val) t

theorem speed_sum (n : ℕ) (ht : 0 < t) (ht' : t ≤ exp (-1000)) : Summable (speed n t) := by
  have hz : ∀ᶠ p : OddPrime in cofinite, n.factorization p.val = 0 := by
    have he : Tendsto (fun p : OddPrime => p.val) cofinite cofinite := Subtype.val_injective.tendsto_cofinite
    refine he.eventually (p := fun q => n.factorization q = 0) ?_
    rw [eventually_cofinite]
    simpa only [← ne_eq,← Finsupp.mem_support_iff] using n.factorization.support.finite_toSet
  apply (major_sum ht).of_norm_bounded_eventually
  filter_upwards [hz] with p hp
  rw [speed,hp,zero_add]
  exact (zero_bounds (p3 p) ht ht').2.trans (majorants (p3 p) ht).2

theorem speed_lower (n : ℕ) (ht : 0 < t) (ht' : t ≤ exp (-1000))
    (hs : 18*t*M (Odd.H t) ≤ 1) (hi : Summable (high n)) :
    Vo n t-208*t*(M (Odd.H t):ℝ)^2*(∑' p, high n p) ≤ Endpoint.extra n t := by
  have hh : 100 ≤ Odd.H t := by linarith [Hbound ht ht']
  have ha := (av_summable n hh).2
  have hb := hi.mul_left (208*t*(M (Odd.H t):ℝ)^2)
  have hu := speed_sum n ht ht'
  have hc := geo_sum ht
  change (∑' p, Odd.V n (Odd.H t) p)-_ ≤ (∑' p, speed n t p) - deriv Normalizer.W t/Normalizer.W t
  rw [← logarithmic ht,← hu.tsum_sub hc,← tsum_mul_left,← ha.tsum_sub hb]
  apply Summable.tsum_le_tsum _ (ha.sub hb) (hu.sub hc)
  intro p
  rw [v_eq]
  exact one_excess (p3 p) ht ht' hs _
end Farhi.Paper.OddProof
end

#print axioms Farhi.Paper.OddProof.d_dot
#print axioms Farhi.Paper.OddProof.R_bounds
#print axioms Farhi.Paper.OddProof.difference
#print axioms Farhi.Paper.OddProof.weight_cmp
#print axioms Farhi.Paper.OddProof.a_eq
#print axioms Farhi.Paper.OddProof.v_eq
#print axioms Farhi.Paper.OddProof.α_eq
#print axioms Farhi.Paper.OddProof.a_size
#print axioms Farhi.Paper.OddProof.approx
#print axioms Farhi.Paper.OddProof.x_bound
#print axioms Farhi.Paper.OddProof.v_size
#print axioms Farhi.Paper.OddProof.y_bound
#print axioms Farhi.Paper.OddProof.safe
#print axioms Farhi.Paper.OddProof.ratio_bounds
#print axioms Farhi.Paper.OddProof.truncate_X
#print axioms Farhi.Paper.OddProof.one_excess
#print axioms Farhi.Paper.OddProof.speed_sum
#print axioms Farhi.Paper.OddProof.speed_lower
