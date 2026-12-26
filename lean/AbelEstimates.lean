import LaplaceProof
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- Split -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.AtEquality
variable {ℓ A x K : ℝ}

def term (K x : ℝ) := (4*b*log x-K)/x
def damp (ℓ K x : ℝ) := exp (-ℓ*x) * term K x
def antideriv (K x : ℝ) := 2*b*(log x)^2-K*log x
def maj (ℓ K : ℝ) := 4*b*(log (1/ℓ)+1)+|K|
def extraIntegral (A K ℓ : ℝ) := ∫ x in Ioi A, damp ℓ K x

theorem exact_cut (K : ℝ) (ha : 1 ≤ A) (he : A ≤ 1/ℓ) :
    IntegrableOn (term K) (Ioc A (1/ℓ)) ∧
    (∫ x in Ioc A (1/ℓ), term K x) = antideriv K (1/ℓ) - antideriv K A := by
  have h : ContinuousOn (term K) (uIcc A (1/ℓ)) := by
    rw [uIcc_of_le he]
    intro x hx
    have hp : 0 < x := by linarith [hx.1]
    unfold term; apply ContinuousAt.continuousWithinAt; fun_prop (disch := exact hp.ne')
  refine ⟨h.intervalIntegrable.1,?_⟩
  rw [← intervalIntegral.integral_of_le he]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ h.intervalIntegrable
  rw [uIcc_of_le he]
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  have hd := Real.hasDerivAt_log hp.ne'
  unfold antideriv term
  convert (((hd.pow 2).const_mul (2*b)).sub (hd.const_mul K)) using 1
  field_simp
  ring

theorem close_range (K : ℝ) (h : 0 < ℓ) (ha : 1 ≤ A) (he : A ≤ 1/ℓ) :
    IntegrableOn (damp ℓ K) (Ioc A (1/ℓ)) ∧
    |(∫ x in Ioc A (1/ℓ), damp ℓ K x) - (antideriv K (1/ℓ) - antideriv K A)| ≤ maj ℓ K := by
  have hb := b_pos
  have hr := log_nonneg (ha.trans he)
  have hm : 0 ≤ maj ℓ K := by unfold maj; positivity
  have hh : ContinuousOn (damp ℓ K) (Icc A (1/ℓ)) := by
    intro x hx
    have hp : 0 < x := by linarith [hx.1]
    unfold damp term; apply ContinuousAt.continuousWithinAt; fun_prop (disch := exact hp.ne')
  have hg : IntegrableOn (damp ℓ K) (Ioc A (1/ℓ)) := hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hs,hi⟩ := exact_cut K ha he
  refine ⟨hg,?_⟩
  have hg' (x : ℝ) (hx : x ∈ Ioc A (1/ℓ)) :
      ‖damp ℓ K x - term K x‖ ≤ ℓ * maj ℓ K := by
    have hx' : 0 < x := by linarith [hx.1]
    have hlog := log_nonneg (ha.trans hx.1.le)
    have hl : |4*b*log x - K| ≤ maj ℓ K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 4*b*log x)]
      unfold maj; nlinarith [log_le_log hx' hx.2]
    have he' : exp (-ℓ*x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hd : |exp (-ℓ*x)-1| ≤ ℓ*x := by
      rw [abs_of_nonpos (sub_nonpos.mpr he')]
      linarith [add_one_le_exp (-ℓ*x)]
    rw [Real.norm_eq_abs,damp,← sub_one_mul,abs_mul,term,abs_div,abs_of_pos hx']
    exact (mul_le_mul hd (div_le_div_of_nonneg_right hl hx'.le) (by positivity)
      (by positivity)).trans_eq (by field_simp)
  rw [← hi,← integral_sub hg hs,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (by rw [volume_Ioc]; exact ENNReal.ofReal_lt_top) hg').trans ?_
  rw [volume_real_Ioc,max_eq_left (sub_nonneg.mpr he)]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by linarith : 0 ≤ A)) (by positivity))
  exact le_of_eq (by field_simp)
end Farhi.Paper.AtEquality
end

/- Damping -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.AtEquality
variable {ℓ A x K : ℝ}

theorem far_range (K : ℝ) (h : 0 < ℓ) (he : 1 ≤ 1/ℓ) :
    IntegrableOn (damp ℓ K) (Ioi (1/ℓ)) ∧
    |∫ x in Ioi (1/ℓ), damp ℓ K x| ≤ maj ℓ K := by
  have hb := b_pos
  have hr := log_nonneg he
  have hm : 0 ≤ maj ℓ K := by unfold maj; positivity
  have h0 : ∀ᵐ x ∂volume.restrict (Ioi (1/ℓ)), ‖damp ℓ K x‖ ≤ exp (-ℓ*x)*(ℓ*maj ℓ K) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1/ℓ < x := hx
    have hx' := zero_lt_one.trans (he.trans_lt hx1)
    have hlog := log_nonneg (he.trans hx1.le)
    have hl : log x ≤ ℓ*x*(log (1/ℓ)+1) := by
      have ha := log_le_sub_one_of_pos (mul_pos h hx')
      rw [log_mul h.ne' hx'.ne'] at ha
      have hh : 1 ≤ ℓ*x := by linarith [(div_lt_iff₀ h).mp hx1]
      have he' := le_mul_of_one_le_left hr hh
      rw [one_div,log_inv] at he' ⊢
      linarith
    rw [Real.norm_eq_abs,damp,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [term,abs_div,abs_of_pos hx',div_le_iff₀ hx']
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*b*log x)]
    have hk := le_mul_of_one_le_right (abs_nonneg K) ((div_lt_iff₀ h).mp hx1).le
    unfold maj; linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*b)]
  have hg := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (1/ℓ)).mul_const (ℓ*maj ℓ K)
  refine ⟨hg.mono' (by unfold damp term; fun_prop) h0,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg h0).trans ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr h),neg_div_neg_eq,
    show -ℓ*(1/ℓ) = -1 by field_simp]
  rw [show exp (-1)/ℓ*(ℓ*maj ℓ K) = exp (-1)*maj ℓ K by field_simp]
  exact mul_le_of_le_one_left hm (exp_le_one_iff.mpr (by norm_num))

theorem truncate (K : ℝ) (h : 0 < ℓ) (ha : 1 ≤ A) (he : A ≤ 1/ℓ) :
    |extraIntegral A K ℓ - (antideriv K (1/ℓ) - antideriv K A)| ≤ 2*maj ℓ K := by
  obtain ⟨hi,hi'⟩ := close_range K h ha he
  obtain ⟨hj,hj'⟩ := far_range K h (ha.trans he)
  have hd : Disjoint (Ioc A (1/ℓ)) (Ioi (1/ℓ)) := disjoint_left.mpr fun _ ha hb => ha.2.not_gt hb
  rw [extraIntegral,← Ioc_union_Ioi_eq_Ioi he,setIntegral_union hd measurableSet_Ioi hi hj,
    add_sub_right_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hi' hj')

theorem damped_estimate (K : ℝ) (ha : 1 ≤ A) :
    (fun z => extraIntegral A K (2-z) - 2*b*(R z)^2) =O[𝓝[<] (2:ℝ)] R := by
  let C := 16*b+3*|K|+|antideriv K A|
  have hb := b_pos
  apply IsBigO.of_bound C
  filter_upwards [R_top.eventually (eventually_ge_atTop 1),
    R_top.eventually (eventually_ge_atTop (log A)),
    show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin] with z h1 h2 hz
  have hp := sub_pos.mpr hz
  have he := (log_le_log_iff (by linarith : 0 < A) (by positivity : 0 < 1/(2-z))).mp h2
  have hv := truncate K hp ha he
  rw [antideriv,maj] at hv
  change |extraIntegral A K (2-z) - (2*b*R z^2-K*R z-antideriv K A)| ≤
    2*(4*b*(R z+1)+|K|) at hv
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp (le_refl |K|)).2 (by linarith : 0 ≤ R z)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < R z)]
  have ht := mul_le_mul_of_nonneg_right (neg_abs_le K) (by linarith : 0 ≤ R z)
  have hw := le_mul_of_one_le_right (abs_nonneg (antideriv K A)) h1
  have hk := le_mul_of_one_le_right (abs_nonneg K) h1
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  unfold C
  apply abs_le.mpr
  constructor <;> nlinarith [neg_abs_le (antideriv K A),le_abs_self (antideriv K A)]
end Farhi.Paper.AtEquality
end

/- Last -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.AtEquality
variable {ℓ A x K : ℝ}

open Farhi.Paper.Laplace

def Added (r K : ℝ) :=
  (fun z => (2-z) * (finalSeries r K z - baseSeries r z) -
    2*P z * extraIntegral (-log r) K (2-z)) =O[𝓝[<] (2:ℝ)] R

def Base (r : ℝ) :=
  (fun z => (2-z)*baseSeries r z - P2*(-4*b*R z^2+4*b*R z*log (R z))) =O[𝓝[<] (2:ℝ)] R

def Regular := (fun z => P z-P2) =O[𝓝[<] (2:ℝ)] (fun z => 2-z)

theorem slow (hz : Regular) :
    (fun z => (P z-P2)*R z^2) =O[𝓝[<] (2:ℝ)] R := by
  obtain ⟨C,hC,h⟩ := hz.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [h.bound,R_top.eventually (eventually_ge_atTop 1),
    show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin] with z hc hr hl
  have hp := sub_pos.mpr hl
  have hr' : 0 < R z := by linarith
  have he : (2-z)*R z ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hp]
    exact (log_le_sub_one_of_pos (by positivity : 0 < 1/(2-z))).trans (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos hr',abs_of_pos (sq_pos_of_pos hr')]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    ((show C*(2-z)*R z^2 = (2-z)*R z*(C*R z) by ring).trans_le
      (mul_le_of_le_one_left (by positivity) he))

theorem main_added (K : ℝ) (ha : 1 ≤ A) (hz : Regular) :
    (fun z => 2*P z*extraIntegral A K (2-z) - P2*(4*b*R z^2)) =O[𝓝[<] (2:ℝ)] R := by
  obtain ⟨C,hC,h⟩ := hz.exists_pos
  have hp := euler_two.2
  have hb : ∀ᶠ z in 𝓝[<] (2:ℝ), |P z| ≤ C+P2 := by
    filter_upwards [h.bound,show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin,
      show ∀ᶠ z : ℝ in 𝓝[<] 2, 1 < z from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))]
      with z hc h1 h2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h1)] at hc
    obtain ⟨h₁,h₂⟩ := abs_le.mp hc
    apply abs_le.mpr; constructor <;> nlinarith
  have ht : (fun z => 2*P z*(extraIntegral A K (2-z)-2*b*R z^2)) =O[𝓝[<] (2:ℝ)] R := by
    apply IsBigO.trans _ (damped_estimate K ha)
    apply IsBigO.of_bound (2*(C+P2))
    filter_upwards [hb] with z ht'
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) (norm_nonneg _)
  refine (ht.add ((slow hz).const_mul_left (4*b))).congr' ?_ EventuallyEq.rfl
  filter_upwards with z
  ring

theorem remainders {r K : ℝ} (hr : log r ≤ -1) (hz : Regular) (h : Base r)
    (hg : Added r K) : Remainders r K := by
  have he : (fun z => (2-z)*(finalSeries r K z-baseSeries r z)-P2*(4*b*R z^2))
      =O[𝓝[<] (2:ℝ)] R := by
    simpa only [sub_add_sub_cancel] using hg.add (main_added K (by linarith : 1 ≤ -log r) hz)
  obtain ⟨C,hC,hc⟩ := h.exists_pos
  obtain ⟨D,hD,hd⟩ := he.exists_pos
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc.bound,hd.bound,R_top.eventually (eventually_ge_atTop 1)] with z hc' hd' hr'
  have hp : 0 < R z := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hc' hd'
  exact ⟨hc'.trans (by nlinarith),hd'.trans (by nlinarith)⟩

theorem theorem15 (hu : ∀ α : ℝ, 0 < α → α < 2 → ExitBound α)
    {r K : ℝ} (hr : 0 < r) (hr' : log r ≤ -1) (hk : shift < K)
    (hz : Regular) (h : Base r) (hg : Added r K) : Theorem15 :=
  Laplace.theorem15 hu ⟨r,K,hr,hr',hk,remainders hr' hz h hg⟩
end Farhi.Paper.AtEquality
end

/- EulerDerivative -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.AtEquality
variable {ℓ A x K : ℝ}

def ell (p : OddPrime) (z : ℝ) := z * log (1-1/(p.val:ℝ)) - log (1-z/(p.val:ℝ))
def slopeP (p : OddPrime) (z : ℝ) := log (1-1/(p.val:ℝ)) + 1/((p.val:ℝ)-z)
def J := Icc (1:ℝ) (5/2)

theorem prime_regular (p : OddPrime) {z : ℝ} (hz : z ∈ J) :
    exp (ell p z) = factor z p ∧ HasDerivAt (ell p) (slopeP p z) z ∧
    ‖slopeP p z‖ ≤ 10*extra p := by
  have hp := p3 p
  have hp' : (0:ℝ) < p.val := by linarith
  have h1 : 1 ≤ z := hz.1
  have h2 : z ≤ 5/2 := hz.2
  have h3 : 0 < 1-1/(p.val:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  have h4 : 0 < 1-z/(p.val:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  have h5 : 0 < (p.val:ℝ)-z := by linarith
  have h6 : 0 < (p.val:ℝ)-2 := by linarith
  have h7 : 0 < (p.val:ℝ)-1 := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [ell,exp_sub,exp_log h4,factor,rpow_def_of_pos h3,mul_comm z]
  · have hv := (((hasDerivAt_id' z).div_const (p.val:ℝ)).const_sub 1).log h4.ne'
    unfold ell slopeP
    convert ((hasDerivAt_id' z).mul_const (log (1-1/(p.val:ℝ)))).sub hv using 1
    field_simp
    ring
  · have hl := log_le_sub_one_of_pos h3
    have hu := log_le_sub_one_of_pos (inv_pos.mpr h3)
    rw [log_inv,show (1-1/(p.val:ℝ))⁻¹-1 = 1/((p.val:ℝ)-1) by field_simp; ring] at hu
    have he : 0 ≤ slopeP p z := by
      unfold slopeP
      linarith [one_div_le_one_div_of_le h5 (by linarith : (p.val:ℝ)-z ≤ (p.val:ℝ)-1)]
    rw [Real.norm_of_nonneg he,slopeP,extra]
    calc
      _ ≤ -(1/(p.val:ℝ))+1/((p.val:ℝ)-z) := by linarith
      _ = z/((p.val:ℝ)*((p.val:ℝ)-z)) := by field_simp; ring
      _ ≤ _ := by field_simp; nlinarith

theorem lip (p : OddPrime) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    ‖ell p y - ell p x‖ ≤ 10*extra p * ‖y-x‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Icc _ _) hx hy
  · exact fun z hz => (prime_regular p hz).2.1.differentiableAt
  · intro z hz
    rw [(prime_regular p hz).2.1.deriv]
    exact (prime_regular p hz).2.2

theorem major_sum : Summable (fun p => 10 * extra p) := by
  have hs : Summable extra := (So_summable.mul_left (1/b)).of_nonneg_of_le
    (fun p => (extra_bounds p).1.le) (fun p => (extra_bounds p).2)
  exact hs.mul_left _

theorem log_sum {z : ℝ} (hz : z ∈ J) : Summable (fun p => ell p z) := by
  apply (major_sum.mul_right ‖z-1‖).of_norm_bounded
  intro p
  simpa [ell] using lip p (show 1 ∈ J by norm_num [J]) hz
end Farhi.Paper.AtEquality
end

/- Regular -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.AtEquality
variable {ℓ A x K : ℝ}

def series (z : ℝ) := ∑' p, ell p z

theorem J_nhds : J ∈ 𝓝 (2:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)

theorem series_derivative : HasDerivAt series (∑' p, slopeP p 2) 2 := by
  have h2 : (2:ℝ) ∈ J := mem_of_mem_nhds J_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hb : ∀ᶠ z in 𝓝[≠] (2:ℝ), ∀ p, ‖slope (ell p) 2 z‖ ≤ 10*extra p := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds J_nhds,self_mem_nhdsWithin] with z hz hn p
    have hn' : z ≠ 2 := hn
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn'))]
    exact lip p h2 hz
  have ht := tendsto_tsum_of_dominated_convergence (f := fun z p => slope (ell p) 2 z)
    (g := fun p => slopeP p 2) major_sum
    (fun p => hasDerivAt_iff_tendsto_slope.mp (prime_regular p h2).2.1) hb
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds J_nhds] with z hz
  simp only [slope_def_field,series,tsum_div_const,(log_sum hz).tsum_sub (log_sum h2)]

theorem P_exp {z : ℝ} (hz : z ∈ J) :
    P z = exp (z * (-b) + series z) := by
  have hm : HasProd (factor z) (exp (series z)) := by
    have hs : Tendsto (fun S : Finset OddPrime => ∑ p ∈ S, ell p z) atTop (𝓝 (series z)) :=
      (log_sum hz).hasSum
    have he : Tendsto (fun S : Finset OddPrime => exp (∑ p ∈ S, ell p z)) atTop
        (𝓝 (exp (series z))) := (continuous_exp.tendsto _).comp hs
    change Tendsto (fun S : Finset OddPrime => ∏ p ∈ S, factor z p) atTop _
    refine he.congr' (Eventually.of_forall fun S => ?_)
    rw [exp_sum]
    exact Finset.prod_congr rfl (fun p _ => (prime_regular p hz).1)
  rw [P,hm.tprod_eq,exp_add,rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),one_div,log_inv,
    mul_comm z,b]

theorem P_derivative :
    HasDerivAt P (P2*(-b + ∑' p, slopeP p 2)) 2 := by
  have hh := (((hasDerivAt_id' (2:ℝ)).mul_const (-b)).add series_derivative).exp
  simp only [Pi.add_apply] at hh
  rw [one_mul,← P_exp (mem_of_mem_nhds J_nhds)] at hh
  exact hh.congr_of_eventuallyEq (Eventually.mono J_nhds fun _ hz => P_exp hz)

theorem regular : Regular := by
  have h := P_derivative.isBigO_sub.neg_right.mono (nhdsWithin_le_nhds (s := Iio 2))
  simpa only [neg_sub,P2,Regular] using h

theorem theorem15_reduced (hu : ∀ α : ℝ, 0 < α → α < 2 → Laplace.ExitBound α)
    {r K : ℝ} (hr : 0 < r) (hr' : log r ≤ -1) (hk : shift < K)
    (h : Base r) (hg : Added r K) : Theorem15 :=
  theorem15 hu hr hr' hk regular h hg
end Farhi.Paper.AtEquality
end

/- Reflection -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

def q (x : ℝ) := b*(1-x/2)
def lg (x : ℝ) := log (x/(2*q x))
def betaTerm (x : ℝ) := (x/(2*q x))^x * (π/sin (π*x))

theorem side : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem qlim : Tendsto q (𝓝[>] 0) (𝓝 b) := by
  simpa [q] using ((side.div_const 2).const_sub 1).const_mul b

theorem reflection :
    Tendsto (fun x => π/sin (π*x)-1/x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f := fun x : ℝ => Gamma (x+1) * Gamma (1-x)
  have h1 : HasDerivAt (fun x => Gamma (x+1)) (-eulerMascheroniConstant) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).add_const 1
    simpa using (show HasDerivAt Gamma (-eulerMascheroniConstant) (0+1)
      by simpa using hasDerivAt_Gamma_one).comp 0 h
  have h2 : HasDerivAt (fun x => Gamma (1-x)) eulerMascheroniConstant 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).const_sub 1
    simpa using (show HasDerivAt Gamma (-eulerMascheroniConstant) (1-0)
      by simpa using hasDerivAt_Gamma_one).comp 0 h
  have hf : HasDerivAt f 0 0 := by simpa [f] using h1.mul h2
  refine ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [slope_def_field]
  unfold f
  rw [zero_add,sub_zero,Gamma_one,one_mul,Gamma_add_one hp.ne',mul_assoc,Gamma_mul_Gamma_one_sub,sub_zero]
  field_simp

theorem small_log (m : ℕ) :
    Tendsto (fun x : ℝ => x*(log x)^m) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have h := ht.const_mul ((-1:ℝ)^m)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  simp only [Function.comp_apply,neg_neg,exp_log hp]
  rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,mul_comm]

theorem lg_split : ∀ᶠ x in 𝓝[>] (0:ℝ), lg x = log x - log (2*q x) := by
  filter_upwards [self_mem_nhdsWithin,qlim.eventually (lt_mem_nhds b_pos)] with x hx hq
  have hp : 0 < x := hx
  exact log_div hp.ne' (by positivity)

theorem lsmall : Tendsto (fun x => x*lg x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl := ((qlim.const_mul 2).log (by have := b_pos; positivity))
  have h := (small_log 1).sub (side.mul hl)
  rw [zero_mul,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [lg_split] with x hx
  simp only [hx,pow_one,mul_sub]

theorem lsquare : Tendsto (fun x => x*(lg x)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl := ((qlim.const_mul 2).log (by have := b_pos; positivity))
  have h := ((small_log 2).sub (((small_log 1).mul hl).const_mul 2)).add (side.mul (hl.pow 2))
  simp only [zero_mul,mul_zero,sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [lg_split] with x hx
  rw [hx]; ring
end Farhi.Paper.PoleProof
end

/- Beta -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

theorem exp_rem :
    Tendsto (fun x => (exp (x*lg x) - 1 - x*lg x)/x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ lsquare
  filter_upwards [self_mem_nhdsWithin,lsmall.eventually
    (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with x hx hg
  have hp : 0 < x := hx
  have he := Real.abs_exp_sub_one_sub_id_le (x := x*lg x) (abs_le.mpr ⟨hg.1.le,hg.2.le⟩)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact he.trans_eq (by ring)

theorem beta_expansion :
    Tendsto (fun x => betaTerm x - 1/x - log x) (𝓝[>] (0:ℝ)) (𝓝 (-log (2*b))) := by
  have hb := b_pos
  have hl := (qlim.const_mul 2).log (by positivity)
  have ht := ((((Real.continuous_exp.tendsto 0).comp lsmall).mul reflection).add exp_rem).sub hl
  rw [mul_zero,zero_add,zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,qlim.eventually (lt_mem_nhds hb),lg_split] with x hx hq hg
  have hp : 0 < x := hx
  simp only [Function.comp_apply]
  rw [betaTerm,rpow_def_of_pos (by positivity : 0 < x/(2*q x)),← show lg x = log (x/(2*q x)) from rfl]
  rw [mul_comm (lg x) x]
  field_simp
  rw [hg]
  ring

def secondTerm (β x : ℝ) :=
  2*b/x^2 + (2*b*(γ + log x)+β+Xi2)/x

def retained (β x : ℝ) :=
  -q x/(x/2)^2 * betaTerm x + 1/(x/2)*secondTerm β x

theorem cancellations (β : ℝ) (hx : 0 < x) :
    x^2*retained β x = 2*b + 4*b*γ + 2*β + 2*Xi2 -
      4*q x*(betaTerm x-1/x-log x)+2*b*(x*log x) := by
  unfold retained secondTerm q
  field_simp
  ring

theorem quotient (β : ℝ) :
    Tendsto (fun x => x^2*retained β x) (𝓝[>] (0:ℝ)) (𝓝 (2*(β-betaStar))) := by
  have ht := (((qlim.const_mul 4).mul beta_expansion).const_sub
    (2*b+4*b*γ+2*β+2*Xi2)).add ((small_log 1).const_mul (2*b))
  rw [mul_zero,add_zero,show 2*b+4*b*γ+2*β+2*Xi2-4*b * -log (2*b) = 2*(β-betaStar)
    by rw [← abel_coefficient]; ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [pow_one,cancellations β (show 0 < x from hx)]
end Farhi.Paper.PoleProof
end

/- BetaIntegral -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

def integrand (ℓ t : ℝ) := t^(ℓ-1) * (1-t)^(-ℓ)

theorem beta_integral (hl : 0 < ℓ) (hu : ℓ < 1) :
    (∫ t in Ioo (0:ℝ) 1, integrand ℓ t) = π / sin (π*ℓ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := ℓ) (t := ((1-ℓ:ℝ):ℂ))
    (by simpa) (by simpa using sub_pos.mpr hu)
  rw [Complex.Gamma_ofReal,Complex.Gamma_ofReal,← Complex.ofReal_add,add_sub_cancel,
    Complex.ofReal_one,Complex.Gamma_one,one_mul,Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at h
  rw [← Gamma_mul_Gamma_one_sub]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,h,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h1 : 0 < t := ht.1
  have h2 : t < 1 := ht.2
  simp only [integrand,Complex.ofReal_mul,Complex.ofReal_cpow h1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr h2.le),Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_neg]
  congr 2; ring

def betaMap (a t : ℝ) := t/(a+t)

theorem image_beta {a : ℝ} (ha : 0 < a) : betaMap a '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hp : 0 < x := hx
    exact ⟨div_pos hp (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  · rintro ⟨ht,ht'⟩
    have hp := sub_pos.mpr ht'
    refine ⟨a*t/(1-t),by rw [mem_Ioi]; positivity,?_⟩
    unfold betaMap
    field_simp
    ring

theorem beta_change {a : ℝ} (ha : 0 < a) (hl : 0 < ℓ) (hu : ℓ < 1) :
    (∫ t in Ioi (0:ℝ), t^(ℓ-1)/(1+t/a)) = a^ℓ * (π / sin (π*ℓ)) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (betaMap a) (a/(a+t)^2) (Ioi 0) t := by
    have hp : 0 < t := ht
    have h1 := hasDerivAt_id' t
    convert (h1.div (h1.const_add a) (by positivity)).hasDerivWithinAt (s := Ioi 0) using 1
    ring
  have hm : MonotoneOn (betaMap a) (Ioi 0) := by
    intro x hx y hy hxy
    have h1 : 0 < x := hx
    have h2 : 0 < y := hy
    exact (div_le_div_iff₀ (by positivity : 0 < a+x) (by positivity : 0 < a+y)).mpr
      (by nlinarith)
  rw [← beta_integral hl hu,← image_beta ha,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  have hh : 0 < a+t := by positivity
  dsimp only [smul_eq_mul,integrand,betaMap]
  rw [show 1-t/(a+t) = a/(a+t) by field_simp; ring,div_rpow hp.le hh.le,
    div_rpow ha.le hh.le,rpow_sub_one hh.ne',rpow_neg ha.le,rpow_neg hh.le]
  have ha' : 0 < a^ℓ := by positivity
  have hh' : 0 < (a+t)^ℓ := by positivity
  field_simp
end Farhi.Paper.PoleProof
end

/- Components -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

def linear (β ℓ x : ℝ) :=
  exp (-ℓ*x)*(2*b*(x-log x)+β+Xi2)

theorem log_moment : IntegrableOn (fun u : ℝ => log u * exp (-u)) (Ioi 0) := by
  by_contra hn
  have h : (∫ u : ℝ in Ioi 0, log u * exp (-u)) = 0 := integral_undef hn
  rw [moment_zero,γ] at h
  linarith [one_half_lt_eulerMascheroniConstant]

theorem linear_integral (β : ℝ) (h : 0 < ℓ) :
    (∫ x in Ioi (0:ℝ), linear β ℓ x) = secondTerm β ℓ := by
  let A := 2*b*log ℓ+β+Xi2
  let g := fun u => exp (-u)*u*(2*b/ℓ) - log u*exp (-u)*(2*b) + exp (-u)*A
  have h1 := Laplace.exp_int.mul_const (2*b/ℓ)
  have h2 := log_moment.mul_const (2*b)
  have h3 := (integrableOn_exp_neg_Ioi 0).mul_const A
  have h4 : Integrable (fun u => exp (-u)*u*(2*b/ℓ) - log u*exp (-u)*(2*b))
      (volume.restrict (Ioi (0:ℝ))) := h1.sub h2
  have he : (∫ x in Ioi (0:ℝ), linear β ℓ x) = ∫ x in Ioi (0:ℝ), g (ℓ*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < x := hx
    dsimp only [linear,g,A]
    rw [neg_mul,log_mul h.ne' hp.ne']
    field_simp; ring
  rw [he,integral_comp_mul_left_Ioi g _ h,mul_zero,smul_eq_mul]
  unfold g
  rw [integral_add h4 h3,integral_sub h1 h2,integral_mul_const,integral_mul_const,
    integral_mul_const,Laplace.exp_moment,moment_zero,integral_exp_neg_Ioi,neg_zero,exp_zero]
  unfold secondTerm A
  field_simp
  ring

def extended (β ℓ : ℝ) :=
  -q ℓ/(ℓ/2)^2 * (∫ t in Ioi (0:ℝ), t^(ℓ-1)/(1+q ℓ*t/(ℓ/2))) +
    1/(ℓ/2)*(∫ x in Ioi (0:ℝ), linear β ℓ x)

theorem evaluate (β : ℝ) (hl : 0 < ℓ) (hu : ℓ < 1) : extended β ℓ = retained β ℓ := by
  have hq : 0 < q ℓ := mul_pos b_pos (by linarith)
  have hh (t : ℝ) : q ℓ*t/(ℓ/2) = t/(ℓ/(2*q ℓ)) := by field_simp
  unfold extended retained betaTerm
  simp_rw [hh,linear_integral β hl,beta_change (by positivity : 0 < ℓ/(2*q ℓ)) hl hu]

theorem shift_left : Tendsto (fun z : ℝ => 2-z) (𝓝[<] 2) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((show Tendsto (fun z : ℝ => z) (𝓝[<] 2) (𝓝 2) from
      tendsto_id.mono_right nhdsWithin_le_nhds).const_sub (2:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with z hz using sub_pos.mpr (show z < 2 from hz)

theorem extended_limit (β : ℝ) :
    Tendsto (fun z : ℝ => (2-z)^2 * (P z * extended β (2-z))) (𝓝[<] 2)
      (𝓝 (2*P2*(β-betaStar))) := by
  have hp := AtEquality.P_derivative.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 2))
  have ht := hp.mul ((quotient β).comp shift_left)
  rw [show P 2 * (2*(β-betaStar)) = 2*P2*(β-betaStar) by unfold P2; ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with z hz hz'
  have h : z < 2 := hz
  have h' : 1 < z := hz'
  simp only [Function.comp_apply,evaluate β (sub_pos.mpr h) (by linarith : 2-z < 1)]
  ring
end Farhi.Paper.PoleProof
end

/- Costs -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

variable {r d : ℝ}

def cost1 (ℓ d t : ℝ) := t^ℓ / (d+t)^2
def cost2 (ℓ d t : ℝ) := t^ℓ * (1-log t) / (d+t)

theorem first_cost (hl : 0 < ℓ) (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1) :
    |∫ t in Ioc 0 r, cost1 ℓ d t| ≤ 1/d := by
  let g := fun t => 1/(d+t)^2
  have hg : ContinuousOn g (uIcc 0 r) := by
    rw [uIcc_of_le hr.le]
    intro t ht
    have hp : 0 < d+t := by linarith [ht.1]
    unfold g; apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity)
  have he : (∫ t in Ioc 0 r, g t) = -(d+r)⁻¹ - (-(d+0)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hr.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(d+t)⁻¹) _
      hg.intervalIntegrable
    rw [uIcc_of_le hr.le]
    intro t ht
    have hp : 0 < d+t := by linarith [ht.1]
    convert (((hasDerivAt_id' t).const_add d).inv hp.ne').neg using 1
    unfold g; field_simp
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 r), ‖cost1 ℓ d t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := ht.1
    rw [cost1,Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (rpow_le_one hp.le (ht.2.trans hr') hl.le) (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg.intervalIntegrable.1 hb).trans ?_
  rw [he,one_div,add_zero]
  linarith [show 0 < (d+r)⁻¹ by positivity]

theorem second_low (hl : 0 < ℓ) (hd : 0 < d) (hd' : d ≤ 1) :
    IntegrableOn (cost2 ℓ d) (Ioc 0 d) ∧ |∫ t in Ioc 0 d, cost2 ℓ d t| ≤ 2-log d := by
  have hg : IntervalIntegrable log volume 0 d := by
    by_contra hn
    have hh := intervalIntegral.integral_undef hn
    rw [integral_log_from_zero] at hh
    nlinarith [log_nonpos hd.le hd']
  have h0 : IntervalIntegrable (fun _ => (1:ℝ)) volume (0:ℝ) d := intervalIntegrable_const
  let g := fun t => (1-log t)/d
  have hi : IntegrableOn g (Ioc 0 d) := (h0.sub hg).1.div_const d
  have he : (∫ t in Ioc 0 d, g t) = 2-log d := by
    unfold g
    rw [integral_div,← intervalIntegral.integral_of_le hd.le,intervalIntegral.integral_sub h0 hg,
      intervalIntegral.integral_const,integral_log_from_zero,smul_eq_mul]
    field_simp; ring
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 d), ‖cost2 ℓ d t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := ht.1
    have hq := ht.2.trans hd'
    have hx : 0 ≤ 1-log t := by linarith [log_nonpos hp.le hq]
    rw [cost2,Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hx (rpow_le_one hp.le hq hl.le))
      (by positivity : 0 ≤ d+t)).trans (div_le_div_of_nonneg_left hx hd (by linarith))
  refine ⟨hi.mono' (show Measurable (cost2 ℓ d) by unfold cost2; fun_prop).aestronglyMeasurable hb,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi hb).trans_eq he

theorem second_high (hl : 0 < ℓ) (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1) :
    IntegrableOn (cost2 ℓ d) (Ioc d r) ∧
    |∫ t in Ioc d r, cost2 ℓ d t| ≤ (1-log d)*(-log d) := by
  have hg : ContinuousOn (fun t : ℝ => 1/t) (Icc d r) := by
    intro t ht
    have hp : 0 < t := hd.trans_le ht.1
    apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity)
  have hi := (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hh : 0 ≤ 1-log d := by linarith [log_nonpos hd.le (hr.trans hr')]
  have hb : ∀ᵐ t ∂volume.restrict (Ioc d r), ‖cost2 ℓ d t‖ ≤ (1-log d)*(1/t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := hd.trans ht.1
    have hq := ht.2.trans hr'
    have hx : 0 ≤ 1-log t := by linarith [log_nonpos hp.le hq]
    rw [cost2,Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one]
    refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ d+t)).trans
      (div_le_div_of_nonneg_left hh hp (by linarith))
    exact (mul_le_of_le_one_left hx (rpow_le_one hp.le hq hl.le)).trans
      (by linarith [log_le_log hd ht.1.le])
  refine ⟨(hi.const_mul _).mono' (show Measurable (cost2 ℓ d) by unfold cost2; fun_prop).aestronglyMeasurable hb,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul _) hb).trans ?_
  rw [integral_const_mul,← intervalIntegral.integral_of_le hr,integral_one_div_of_pos hd
    (hd.trans_le hr),log_div (hd.trans_le hr).ne' hd.ne']
  exact mul_le_mul_of_nonneg_left (by linarith [log_nonpos (hd.trans_le hr).le hr']) hh
end Farhi.Paper.PoleProof
end

/- Replacement -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.PoleProof
variable {x ℓ : ℝ}

variable {r d : ℝ}

def bill (r ℓ d : ℝ) := 1/d + |∫ t in Ioc 0 r, cost1 ℓ d t| +
  |∫ t in Ioc 0 r, cost2 ℓ d t| + |∫ t in Ioc 0 r, cost2 ℓ d t| /d

theorem bill_bound (hl : 0 < ℓ) (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1) :
    bill r ℓ d ≤ (2 + 2*(2-2*log d+(log d)^2))/d := by
  have ha := first_cost hl hd (hd.trans_le hr) hr'
  obtain ⟨hi,hi'⟩ := second_low hl hd (hr.trans hr')
  obtain ⟨hj,hj'⟩ := second_high hl hd hr hr'
  have hc : |∫ t in Ioc 0 r, cost2 ℓ d t| ≤ 2-2*log d+(log d)^2 := by
    have he : Disjoint (Ioc 0 d) (Ioc d r) := disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.1
    rw [← Ioc_union_Ioc_eq_Ioc hd.le hr,setIntegral_union he measurableSet_Ioc hi hj]
    exact (abs_add_le _ _).trans ((add_le_add hi' hj').trans_eq (by ring))
  have hv := div_le_div_of_nonneg_right hc hd.le
  have hw := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right
    (abs_nonneg (∫ t in Ioc 0 r, cost2 ℓ d t)) (hr.trans hr'))
  unfold bill
  calc
    _ ≤ 1/d+1/d+(2-2*log d+(log d)^2)/d+(2-2*log d+(log d)^2)/d :=
      add_le_add (add_le_add (add_le_add le_rfl ha) (hw.trans hv)) hv
    _ = _ := by ring

theorem bill_small (hr : 0 < r) (hr' : r ≤ 1) :
    Tendsto (fun x => x^2*bill r x (x/2)) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun x => x/2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using side.div_const 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using half_pos (show 0 < x from hx)
  have h := ((side.const_mul 12).sub (((small_log 1).comp hl).const_mul 16)).add
    (((small_log 2).comp hl).const_mul 8)
  simp only [mul_zero,sub_zero,zero_add,Function.comp_apply,pow_one] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin,side.eventually (gt_mem_nhds (mul_pos
    (by norm_num : (0:ℝ) < 2) hr))] with x hx hx'
  have hp : 0 < x := hx
  have hn : 0 ≤ bill r x (x/2) := by unfold bill; positivity
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x^2 * bill r x (x/2))]
  refine (mul_le_mul_of_nonneg_left (bill_bound hp (half_pos hp) (by linarith : x/2 ≤ r)
    hr') (sq_nonneg x)).trans_eq ?_
  field_simp; ring

def Replacement (β : ℝ) := ∃ (r M : ℝ), 0 < r ∧ log r ≤ -1 ∧ 0 ≤ M ∧
    ∀ᶠ z in 𝓝[<] (2:ℝ),
      |abelSum (sequence (test r β 0 0)) z - P z * extended β (2-z)| ≤ M * bill r (2-z) ((2-z)/2)

theorem pole {β : ℝ} (hr : Replacement β) : Laplace.Pole β := by
  obtain ⟨δ,M,hδ,he,_,hm⟩ := hr
  have hδ' : δ ≤ 1 := ((log_neg_iff hδ).mp (by linarith)).le
  have ht : Tendsto (fun z => (2-z)^2*(abelSum (sequence (test δ β 0 0)) z -
      P z * extended β (2-z))) (𝓝[<] 2) (𝓝 0) := by
    have hl := ((bill_small hδ hδ').comp shift_left).const_mul M
    rw [mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hm] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg (2-z))).trans_eq
      (by simp only [Function.comp_apply]; ring)
  refine ⟨δ,hδ,he,?_⟩
  have hx := ht.add (extended_limit β)
  simp only [zero_add,mul_sub,sub_add_cancel] at hx
  rwa [← mul_sub] at hx

theorem theorem2_reduced (hu : Laplace.ExitBound 0) (hl : ∀ β > betaStar, Replacement β) :
    Theorem2 ∧ WeightedCorollary3 :=
  Laplace.theorem2 hu (fun β hb => pole (hl β hb))
end Farhi.Paper.PoleProof
end

#print axioms Farhi.Paper.AtEquality.exact_cut
#print axioms Farhi.Paper.AtEquality.close_range
#print axioms Farhi.Paper.AtEquality.far_range
#print axioms Farhi.Paper.AtEquality.truncate
#print axioms Farhi.Paper.AtEquality.damped_estimate
#print axioms Farhi.Paper.AtEquality.slow
#print axioms Farhi.Paper.AtEquality.main_added
#print axioms Farhi.Paper.AtEquality.remainders
#print axioms Farhi.Paper.AtEquality.theorem15
#print axioms Farhi.Paper.AtEquality.prime_regular
#print axioms Farhi.Paper.AtEquality.lip
#print axioms Farhi.Paper.AtEquality.major_sum
#print axioms Farhi.Paper.AtEquality.log_sum
#print axioms Farhi.Paper.AtEquality.J_nhds
#print axioms Farhi.Paper.AtEquality.series_derivative
#print axioms Farhi.Paper.AtEquality.P_exp
#print axioms Farhi.Paper.AtEquality.P_derivative
#print axioms Farhi.Paper.AtEquality.regular
#print axioms Farhi.Paper.AtEquality.theorem15_reduced
#print axioms Farhi.Paper.PoleProof.side
#print axioms Farhi.Paper.PoleProof.qlim
#print axioms Farhi.Paper.PoleProof.reflection
#print axioms Farhi.Paper.PoleProof.small_log
#print axioms Farhi.Paper.PoleProof.lg_split
#print axioms Farhi.Paper.PoleProof.lsmall
#print axioms Farhi.Paper.PoleProof.lsquare
#print axioms Farhi.Paper.PoleProof.exp_rem
#print axioms Farhi.Paper.PoleProof.beta_expansion
#print axioms Farhi.Paper.PoleProof.cancellations
#print axioms Farhi.Paper.PoleProof.quotient
#print axioms Farhi.Paper.PoleProof.beta_integral
#print axioms Farhi.Paper.PoleProof.image_beta
#print axioms Farhi.Paper.PoleProof.beta_change
#print axioms Farhi.Paper.PoleProof.log_moment
#print axioms Farhi.Paper.PoleProof.linear_integral
#print axioms Farhi.Paper.PoleProof.evaluate
#print axioms Farhi.Paper.PoleProof.shift_left
#print axioms Farhi.Paper.PoleProof.extended_limit
#print axioms Farhi.Paper.PoleProof.first_cost
#print axioms Farhi.Paper.PoleProof.second_low
#print axioms Farhi.Paper.PoleProof.second_high
#print axioms Farhi.Paper.PoleProof.bill_bound
#print axioms Farhi.Paper.PoleProof.bill_small
#print axioms Farhi.Paper.PoleProof.pole
#print axioms Farhi.Paper.PoleProof.theorem2_reduced
