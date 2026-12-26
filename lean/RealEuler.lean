import SharpUpper

/- EulerSlope -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

def fac (p z t : ℝ) := Odd.r p t / (1-z*Odd.r p t)
def line (p : OddPrime) (z t : ℝ) :=
  z*log (1-Odd.r p.val t)-log (1-z*Odd.r p.val t)
def slopeT (p : OddPrime) (z t : ℝ) :=
  -(z*(z-1)*log p.val)*(fac p.val 1 t*fac p.val z t)
def Xi (z : ℝ) := z*κ + ∑' p, slopeT p z 0
def reg (z t : ℝ) := t^z * ∏' p : OddPrime, (1-z*Odd.r p.val t)⁻¹

theorem size_r (hp : 3 ≤ p) (ht : 0 ≤ t) :
    0 < Odd.r p t ∧ p*Odd.r p t ≤ 1 ∧ 1-p*Odd.r p t ≤ t*log p := by
  have h0 : 0 < p := by linarith
  have hl := lp hp
  have he : p*Odd.r p t = exp (-(t*log p)) := by
    rw [Odd.r,show -(1+t)*log p = -log p+ -(t*log p) by ring,exp_add,exp_neg,exp_log h0]
    field_simp
  rw [he]
  exact ⟨exp_pos _,exp_le_one_iff.mpr (by nlinarith),by linarith [add_one_le_exp (-(t*log p))]⟩

theorem sep (hp : 3 ≤ p) (ht : 0 ≤ t) (hz : z ≤ 2) :
    1/3 ≤ 1-z*Odd.r p t := by
  obtain ⟨hr,hu,_⟩ := size_r hp ht
  nlinarith

theorem fac0 (hp : 3 ≤ p) (hz : z ≤ 2) : fac p z 0 = 1/(p-z) := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < p-z := by linarith
  have he : Odd.r p 0 = p⁻¹ := by simp [Odd.r,exp_neg,exp_log h0]
  rw [fac,he,div_eq_div_iff (by rw [← he]; linarith [sep hp le_rfl hz]) h1.ne']
  field_simp

theorem fac_bounds (hp : 3 ≤ p) (ht : 0 ≤ t) (hz : z ≤ 2) :
    0 < fac p z t ∧ fac p z t ≤ 3/p ∧ fac p z t ≤ fac p z 0 ∧
    fac p z 0 - fac p z t ≤ 9*t*log p/p := by
  obtain ⟨hr,hu,he⟩ := size_r hp ht
  have h0 : 0 < p := by linarith
  have hi := sep hp ht hz
  have h1 : 0 < p-z := by linarith
  have hd : 0 < 1-z*Odd.r p t := by linarith
  rw [fac0 hp hz,fac]
  refine ⟨div_pos hr hd,(div_le_div_iff₀ hd h0).mpr (by linarith),
    (div_le_div_iff₀ hd h1).mpr (by linarith),?_⟩
  rw [div_sub_div _ _ h1.ne' hd.ne',div_le_div_iff₀ (by positivity) h0]
  have hb : p/9 ≤ (p-z)*(1-z*Odd.r p t) := by nlinarith
  have hl := lp hp
  have hl' : 0 < log p := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right he h0.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 9*t*log p by positivity)]

theorem line_diff (p : OddPrime) (hz : z ≤ 2) (ht : 0 ≤ t) :
    HasDerivAt (line p z) (slopeT p z t) t := by
  have h1 : 0 < 1-z*Odd.r p.val t := by linarith [sep (p3 p) ht hz]
  have h2 : 0 < 1-Odd.r p.val t := by linarith [sep (p3 p) ht (by norm_num : (1:ℝ)≤2)]
  have hr : HasDerivAt (Odd.r p.val) (Odd.r p.val t * (-log p.val)) t := by
    convert (((hasDerivAt_id' t).const_add 1).neg.mul_const (log p.val)).exp using 1
    simp only [Odd.r,Pi.neg_apply,neg_mul,one_mul]
  have hu := (((hr.const_sub 1).log h2.ne').const_mul z).sub
    ((((hr.const_mul z).const_sub 1).log h1.ne'))
  convert hu using 1
  simp only [slopeT,fac,one_mul]
  field_simp
  ring
end Farhi.Paper.RegularEuler
end

/- Xi -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

theorem zero_slope (p : OddPrime) (hz : z ∈ Icc (1:ℝ) 2) :
    |slopeT p z 0| ≤ 2*term p ∧ |slopeT p z 0+2*term p| ≤ 5*(2-z)*term p := by
  have hp := p3 p
  have h1 := hz.1
  have h2 := hz.2
  have h3 : 0 < (p.val:ℝ)-1 := by linarith
  have h4 : 0 < (p.val:ℝ)-2 := by linarith
  have h5 : 0 < (p.val:ℝ)-z := by linarith
  have ht := (term_bounds p).1.le.trans (term_bounds p).2.1
  let k := z*(z-1)*((p.val:ℝ)-2)/((p.val:ℝ)-z)
  have he : slopeT p z 0 = -(k*term p) := by
    rw [slopeT,fac0 hp (by norm_num),fac0 hp h2]
    unfold k term
    field_simp
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (by nlinarith) h4.le) h5.le
  have hf : 2-k = (2-z)*((z+1)+z*(z-1)/((p.val:ℝ)-z)) := by
    unfold k; field_simp; ring
  have hn : 0 ≤ z*(z-1)/((p.val:ℝ)-z) := div_nonneg (by nlinarith) h5.le
  have hu : z*(z-1)/((p.val:ℝ)-z) ≤ 2 := (div_le_iff₀ h5).mpr (by nlinarith)
  have hg : 0 ≤ 2-k := hf.ge.trans' (mul_nonneg (by linarith) (by linarith))
  have hi : 2-k ≤ 5*(2-z) := by rw [hf]; nlinarith
  rw [he,abs_neg,abs_of_nonneg (mul_nonneg hk ht),
    show -(k*term p)+2*term p = (2-k)*term p by ring,abs_of_nonneg (mul_nonneg hg ht)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) ht,mul_le_mul_of_nonneg_right hi ht⟩

theorem slope_sum (hz : z ∈ Icc (1:ℝ) 2) :
    Summable (fun p => slopeT p z 0) :=
  (sum_bound (So_summable.mul_left 2) (fun p => (zero_slope p hz).1)).1

theorem so_nn : 0 ≤ So :=
  tsum_nonneg fun p => (term_bounds p).1.le.trans (term_bounds p).2.1

theorem xi_control (hz : z ∈ Icc (1:ℝ) 2) :
    |Xi z-Xi2| ≤ (κ+5*So)*(2-z) := by
  have h := (sum_bound (f := fun p => slopeT p z 0+2*term p) (So_summable.mul_left (5*(2-z)))
    (fun p => (zero_slope p hz).2))
  have hi := (abs_sum h.1).trans h.2
  rw [(slope_sum hz).tsum_add (So_summable.mul_left 2),tsum_mul_left,tsum_mul_left] at hi
  have hk := Normalizer.kappa_pos
  have hu := mul_le_mul_of_nonneg_right hz.2 hk.le
  unfold Xi Xi2 So
  apply abs_le.mpr
  constructor <;> linarith only [hu,(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem xi_two : Xi 2 = 2*κ-2*So := by
  have h := xi_control (show (2:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)
  rw [sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h
end Farhi.Paper.RegularEuler
end

/- EulerError -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

theorem delta_fac (hp : 3 ≤ p) (ht : 0 ≤ t) (hz : z ≤ 2) :
    |fac p 1 t*fac p z t-fac p 1 0*fac p z 0| ≤ 54*t*log p / p^2 := by
  obtain ⟨h1,h2,h3,h4⟩ := fac_bounds hp ht (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨h5,h6,h7,h8⟩ := fac_bounds hp ht hz
  have hp' : 0 < p := by linarith
  have h9 := (fac_bounds hp le_rfl (by norm_num : (1:ℝ) ≤ 2)).2.1
  have hl : 0 < log p := by linarith [lp hp]
  have ha := mul_le_mul h4 h6 h5.le (by positivity)
  have hb := mul_le_mul h9 h8 (sub_nonneg.mpr h7) (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul h3 h7 h5.le (h1.le.trans h3)))]
  linarith only [ha,hb,show 54*t*log p /p^2 = 2*(9*t*log p/p)*(3/p) by ring]

theorem delta_slope (p : OddPrime) (ht : 0 ≤ t) (hz : z ∈ Icc (1:ℝ) 2) :
    |slopeT p z t-slopeT p z 0| ≤ 108*t*square p := by
  have h1 := hz.1
  have h2 := hz.2
  have h3 : 0 < log p.val := by linarith [lp (p3 p)]
  have ha : 0 ≤ z*(z-1) := by nlinarith
  have hb : z*(z-1) ≤ 2 := by nlinarith
  unfold slopeT
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg ha h3.le)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hb h3.le) (delta_fac (p3 p) ht h2)
    (abs_nonneg _) (by positivity)).trans
  unfold square; exact le_of_eq (by ring)

theorem line_zero (p : OddPrime) (z : ℝ) : line p z 0 = AtEquality.ell p z := by
  have hp : (0:ℝ) < p.val := by linarith [p3 p]
  simp [line,AtEquality.ell,Odd.r,exp_neg,exp_log hp,div_eq_mul_inv]

theorem line_error (p : OddPrime) (ht : 0 < t) (hz : z ∈ Icc (1:ℝ) 2) :
    |line p z t - AtEquality.ell p z - t*slopeT p z 0| ≤ 108*t^2*square p := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (line p z) (slopeT p z) ht
    (fun s hs => (line_diff p hz.2 hs.1).continuousAt.continuousWithinAt)
    (fun s hs => line_diff p hz.2 hs.1.le)
  rw [sub_zero,line_zero,eq_div_iff ht.ne'] at he
  rw [← he,mul_comm t,← sub_mul,abs_mul,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_right (delta_slope p hu.1.le hz) ht.le).trans
  have hs : 0 ≤ square p := by unfold square; positivity
  linarith only [mul_le_mul_of_nonneg_right hu.2.le (show 0 ≤ t*square p by positivity)]

def total (z t : ℝ) := ∑' p, line p z t
def c := 108*(∑' p, square p)

theorem c_nn : 0 ≤ c := mul_nonneg (by norm_num) (tsum_nonneg fun p => by unfold square; positivity)

theorem sum_lines (ht : 0 < t) (hz : z ∈ Icc (1:ℝ) 2) :
    Summable (fun p => line p z t) ∧
    |total z t - AtEquality.series z - t*(∑' p, slopeT p z 0)| ≤ c*t^2 := by
  have ha := AtEquality.log_sum (show z ∈ AtEquality.J from ⟨hz.1,by linarith [hz.2]⟩)
  have hb := (slope_sum hz).mul_left t
  obtain ⟨he,hg⟩ := sum_bound (f := fun p => line p z t-AtEquality.ell p z-t*slopeT p z 0)
    (square_sum.mul_left (108*t^2)) (fun p => line_error p ht hz)
  have hl : Summable (fun p => line p z t) := by
    simpa only [sub_add_cancel] using ((he.add hb).add ha)
  have h := (abs_sum he).trans hg
  rw [(hl.sub ha).tsum_sub hb,hl.tsum_sub ha,tsum_mul_left,tsum_mul_left] at h
  exact ⟨hl,h.trans_eq (by unfold c; ring)⟩
end Farhi.Paper.RegularEuler
end

/- RegProduct -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

theorem euler (ht : 0 < t) (hz : z ∈ Icc (1:ℝ) 2) :
    HasProd (fun p : OddPrime => (1-z*Odd.r p.val t)⁻¹)
      (exp (total z t-z*OddProof.total t)) := by
  have hl := (sum_lines ht hz).1
  have he := (ell_sum ht).mul_left z
  have hu (p : OddPrime) : 0 < 1-z*Odd.r p.val t := by linarith [sep (p3 p) ht.le hz.2]
  have ha (p : OddPrime) : log (1-z*Odd.r p.val t)⁻¹ = line p z t-z*OddProof.ell p t := by
    rw [log_inv,line,OddProof.ell]; ring
  have hs := series_exp (fun p : OddPrime => (1-z*Odd.r p.val t)⁻¹)
    (fun p => inv_pos.mpr (hu p)) ((hl.sub he).congr (fun p => (ha p).symm))
  simp_rw [ha,hl.tsum_sub he,tsum_mul_left] at hs
  exact hs

def delta (z t : ℝ) := z*log (Normalizer.denom t) + total z t - AtEquality.series z

theorem representation (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc (1:ℝ) 2) :
    reg z t = P z * exp (delta z t) := by
  have hp := ht.1
  have hn := oddZ_pos hp
  have he : exp (OddProof.total t) = (oddZ t)⁻¹ := by
    have h := normalize hp
    rw [Normalizer.W] at h
    rw [show exp (OddProof.total t) = 2 * (1/(2*oddZ t)) by linarith]
    field_simp
  have hh := congrArg log he
  rw [log_exp,log_inv] at hh
  have hd : log (Normalizer.denom t) = b+log t+log (oddZ t) := by
    rw [Normalizer.denom_eq ht,log_mul (by positivity) hn.ne',log_mul (by norm_num) hp.ne',b]
  rw [reg,(euler hp hz).tprod_eq,AtEquality.P_exp ⟨hz.1,by linarith [hz.2]⟩,
    rpow_def_of_pos hp,← exp_add,← exp_add,delta,hd,hh]
  congr 1
  ring
end Farhi.Paper.RegularEuler
end

/- DenomLog -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

open Normalizer

theorem denom_lower (ht : t ∈ Ioc (0:ℝ) 1) :
    1+κ*t-errorC*t^2 ≤ denom t := by
  have hp := ht.1
  have hb := b_pos
  have hi := Binary.b_one
  have hx : |-(b*t)| ≤ 1 := by
    rw [abs_neg,abs_of_pos (mul_pos hb hp)]
    exact mul_le_one₀ hi hp.le ht.2
  have hy := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  have hs := pow_le_pow_left₀ (mul_pos hb hp).le (mul_le_of_le_one_left hp.le hi) 2
  have hw := (abs_le.mp (part_bound (Ioc_subset_Icc_self ht))).1
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hp).le)
  have ha := mul_le_mul_of_nonneg_right (show 1 ≤ 2-exp (-(b*t)) by linarith)
    (mul_nonneg hp.le (part_pos ht))
  unfold denom κ errorC
  linarith only [hy,hs,ha,mul_le_mul_of_nonneg_left hw hp.le,
    sq_nonneg t,mul_nonneg bound_nn (sq_nonneg t)]

theorem log_linear (hu : 1 ≤ u) : u-1-(u-1)^2 ≤ log u ∧ log u ≤ u-1 := by
  have hp : 0 < u := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have he : 1/u ≤ 1-u+1+(u-1)^2 := by
    rw [div_le_iff₀ hp]
    linarith only [show 0 ≤ (u-1)^3 from pow_nonneg (by linarith) _]
  rw [one_div] at he
  exact ⟨by linarith,log_le_sub_one_of_pos hp⟩

def err := errorC+(κ+errorC)^2
theorem err_pos : 0 < err := by unfold err; have := error_pos; positivity

theorem denom_log (ht : t ∈ Ioc (0:ℝ) 1) :
    |log (denom t)-κ*t| ≤ err*t^2 := by
  obtain ⟨hl,hu⟩ := denom_bounds ht
  have hh := log_linear hl
  have hp := ht.1
  have ht' := mul_le_of_le_one_right hp.le ht.2
  have h0 := error_pos
  have hs : denom t-1 ≤ (κ+errorC)*t := by nlinarith
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hl) hs 2
  unfold err
  apply abs_le.mpr
  constructor <;> linarith only [hh.1,hh.2,hu,denom_lower ht,he,sq_nonneg ((κ+errorC)*t)]

def E := 2*err+c
def B := |Xi2|+(κ+5*So)+E
theorem E_pos : 0 < E := by unfold E; linarith [err_pos,c_nn]
theorem B_pos : 0 < B := by unfold B; have := E_pos; have := kappa_pos; have := so_nn; positivity

theorem delta_error (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc (1:ℝ) 2) :
    |delta z t - t*Xi z| ≤ E*t^2 := by
  have hz0 : 0 ≤ z := by linarith [hz.1]
  have hv := (sum_lines ht.1 hz).2
  have hi := mul_le_mul hz.2 (denom_log ht) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hz0,← abs_mul] at hi
  unfold delta Xi E
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hi).1,(abs_le.mp hi).2]
end Farhi.Paper.RegularEuler
end

/- Expansion -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.RegularEuler
open OddProof
variable {p z t s u v a : ℝ}

theorem delta_size (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc (1:ℝ) 2) :
    |delta z t| ≤ B*t := by
  have hp := ht.1
  have he := delta_error ht hz
  have hx := xi_control hz
  have hh := mul_le_of_le_one_right (show 0 ≤ κ+5*So by linarith [Normalizer.kappa_pos,so_nn])
    (by linarith [hz.1] : 2-z ≤ 1)
  have hX : |Xi z| ≤ |Xi2|+(κ+5*So) := by
    have hi := abs_sub_le (Xi z) Xi2 0
    rw [sub_zero,sub_zero] at hi
    linarith
  have hu := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le ht.2) E_pos.le
  have h := abs_sub_le (delta z t) (t*Xi z) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hp] at h
  unfold B
  linarith only [hu,he,h,mul_le_mul_of_nonneg_left hX hp.le]

theorem first_order (ht : t ∈ Ioc (0:ℝ) 1) (hs : B*t ≤ 1) (hz : z ∈ Icc (1:ℝ) 2) :
    |exp (delta z t) - (1+t*Xi z)| ≤ (B^2+E)*t^2 := by
  have h := delta_size ht hz
  have he := abs_exp_sub_one_sub_id_le (h.trans hs)
  have hg : (delta z t)^2 ≤ (B*t)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have hh := delta_error ht hz
  apply abs_le.mpr
  constructor <;> linarith only [hg,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

theorem P_pos (hz : z ∈ Icc (1:ℝ) 2) : 0 < P z := by
  rw [AtEquality.P_exp ⟨hz.1,by linarith [hz.2]⟩]
  exact exp_pos _

theorem expansion :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Ioc (0:ℝ) δ, ∀ z ∈ Icc (1:ℝ) 2,
      |reg z t / P z - (1+t*Xi z)| ≤ C*t^2 := by
  have h := B_pos
  have he := E_pos
  refine ⟨B^2+E,min 1 (1/B),by positivity,by positivity,min_le_left _ _,?_⟩
  intro t ht z hz
  have hu := le_min_iff.mp ht.2
  have ht' := show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,hu.1⟩
  have hl : B*t ≤ 1 := by linarith [(le_div_iff₀ h).mp hu.2]
  rw [representation ht' hz,mul_div_cancel_left₀ _ (P_pos hz).ne']
  exact first_order ht' hl hz

theorem log_derivative (hz : z ∈ Icc (1:ℝ) 2) :
    Xi z = z*κ+∑' p : OddPrime, z*log p.val*(1/((p.val:ℝ)-1)-1/(p.val-z)) := by
  unfold Xi
  congr 1
  apply tsum_congr
  intro p
  have hp := p3 p
  have h1 : 0 < (p.val:ℝ)-1 := by linarith
  have h2 : 0 < (p.val:ℝ)-z := by linarith [hz.2]
  rw [slopeT,fac0 hp (by norm_num),fac0 hp hz.2]
  field_simp
  ring
end Farhi.Paper.RegularEuler
end

#print axioms Farhi.Paper.RegularEuler.size_r
#print axioms Farhi.Paper.RegularEuler.sep
#print axioms Farhi.Paper.RegularEuler.fac0
#print axioms Farhi.Paper.RegularEuler.fac_bounds
#print axioms Farhi.Paper.RegularEuler.line_diff
#print axioms Farhi.Paper.RegularEuler.zero_slope
#print axioms Farhi.Paper.RegularEuler.slope_sum
#print axioms Farhi.Paper.RegularEuler.so_nn
#print axioms Farhi.Paper.RegularEuler.xi_control
#print axioms Farhi.Paper.RegularEuler.xi_two
#print axioms Farhi.Paper.RegularEuler.delta_fac
#print axioms Farhi.Paper.RegularEuler.delta_slope
#print axioms Farhi.Paper.RegularEuler.line_zero
#print axioms Farhi.Paper.RegularEuler.line_error
#print axioms Farhi.Paper.RegularEuler.c_nn
#print axioms Farhi.Paper.RegularEuler.sum_lines
#print axioms Farhi.Paper.RegularEuler.euler
#print axioms Farhi.Paper.RegularEuler.representation
#print axioms Farhi.Paper.RegularEuler.denom_lower
#print axioms Farhi.Paper.RegularEuler.log_linear
#print axioms Farhi.Paper.RegularEuler.err_pos
#print axioms Farhi.Paper.RegularEuler.denom_log
#print axioms Farhi.Paper.RegularEuler.E_pos
#print axioms Farhi.Paper.RegularEuler.B_pos
#print axioms Farhi.Paper.RegularEuler.delta_error
#print axioms Farhi.Paper.RegularEuler.delta_size
#print axioms Farhi.Paper.RegularEuler.first_order
#print axioms Farhi.Paper.RegularEuler.P_pos
#print axioms Farhi.Paper.RegularEuler.expansion
#print axioms Farhi.Paper.RegularEuler.log_derivative
