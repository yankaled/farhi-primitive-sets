import JTerms

/- JScale -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem correction_fine (hz : z ∈ Ico (3/2:ℝ) 2) (hp : |P z| ≤ cap) (hr : 0 < r) (hr' : r ≤ 1) :
    |correction r z| ≤ 2*(cap/r+1)*(1/((2-z)/2)) := by
  have hv := cap_pos
  have h1 := hz.1
  have h2 := hz.2
  have hd : 0 < 1-z/2 := by linarith
  have ht : 1/2 ≤ |1-z| := by linarith [neg_le_abs (1-z)]
  have ha := rpow_le_rpow_of_exponent_ge hr hr' (by linarith : (-1:ℝ) ≤ 1-z)
  rw [rpow_neg_one,← one_div] at ha
  have hb := mul_le_mul hp ha (by positivity) hv.le
  have hc : |P z*r^(1-z)/(1-z/2)-1| ≤ (cap/r+1)*(1/(1-z/2)) := by
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (rpow_pos_of_pos hr _),abs_one]
    apply (add_le_add (div_le_div_of_nonneg_right hb hd.le) le_rfl).trans
    have hm := (one_le_div hd).mpr (by linarith : 1-z/2 ≤ 1)
    linarith only [hm,show cap*(1/r)/(1-z/2) = cap/r*(1/(1-z/2)) by ring]
  rw [correction,abs_div]
  have he := div_le_div₀ ((abs_nonneg _).trans hc) hc (by norm_num : (0:ℝ)<1/2) ht
  apply he.trans
  rw [show 1-z/2 = (2-z)/2 by ring]
  exact le_of_eq (by ring)

def shape (y : ℝ) := -4*b*y^2+4*b*y*log y
def mainC (r : ℝ) := 2*budgetJ betaStar r+βC+2*jC betaStar r

theorem main_scale (hl : 0 < ℓ) (hu : ℓ ≤ 1/2) (hr : ℓ/2 ≤ r) (hr' : log r ≤ -1)
    (hs : RegularEuler.B*r ≤ 1) (hv : ℓ/2*(-log (ℓ/2))^2 ≤ 1)
    (hR : 1 ≤ -log ℓ) (hi : IntegrableOn (main betaStar ℓ) (Ioc 0 r))
    (hb : |ℓ*extended betaStar ℓ + 2*b*(-log ℓ)^2| ≤ βC*(-log ℓ)) :
    |ℓ*(∫ t in Ioc 0 r, main betaStar ℓ t)-shape (-log ℓ)| ≤ mainC r*(-log ℓ) := by
  obtain ⟨hj,hj'⟩ := J_expansion betaStar hl (by linarith) hr hr' hv hR
  have hh : 1 ≤ -log (ℓ/2) := by rw [log_div hl.ne' (by norm_num)]; linarith [log_two_gt_d9]
  have he := rem betaStar hl hu hr hr' hs hv hh hj hi
  have hx := mul_le_mul_of_nonneg_left he hl.le
  rw [← abs_of_pos hl,← abs_mul,abs_of_pos hl,show ℓ*(budgetJ betaStar r * (1/(ℓ/2))) =
    2*budgetJ betaStar r by field_simp, mul_add,← mul_assoc ℓ (1/(ℓ/2)),
    show ℓ*(1/(ℓ/2)) = 2 by field_simp] at hx
  have hh' := hx.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hx) hR)
  unfold lead at hj'
  unfold shape mainC
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hh').1,(abs_le.mp hh').2,(abs_le.mp hj').1,
    (abs_le.mp hj').2,(abs_le.mp hb).1,(abs_le.mp hb).2]
end Farhi.Paper.Finer
end

/- JNear -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem small_square : ∀ᶠ ℓ in 𝓝[>] (0:ℝ), ℓ/2*(-log (ℓ/2))^2 ≤ 1 := by
  have he : Tendsto (fun ℓ : ℝ => ℓ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (side.div_const 2)
    · filter_upwards [self_mem_nhdsWithin] with ℓ hl
      exact div_pos (show 0 < ℓ from hl) (by norm_num)
  filter_upwards [he.eventually ((small_log 2).eventually (gt_mem_nhds zero_lt_one))] with ℓ hl
  rw [neg_sq]
  exact (show ℓ/2*log (ℓ/2)^2 < 1 from hl).le

theorem beta_near : ∀ᶠ ℓ in 𝓝[>] (0:ℝ),
    |ℓ*extended betaStar ℓ+2*b*(-log ℓ)^2| ≤ βC*(-log ℓ) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    fine_eventually,lg_split,(small_log 1).eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0)),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with ℓ hl hu hb he hs hg
  have hh : -1 < ℓ*log ℓ^1 := hs
  rw [pow_one] at hh
  exact beta_scale hl hu (by linarith) (by linarith) he hb

theorem shape_le (hx : 1 ≤ x) : |shape x| ≤ 4*x^2 := by
  have hp : 0 < x := by linarith
  have hq := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (mul_pos b_pos hp).le
  have hb := mul_le_of_le_one_left (sq_nonneg x) Binary.b_one
  unfold shape
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (mul_pos b_pos hp).le (log_nonneg hx),mul_pos b_pos hp]
end Farhi.Paper.Finer
end

/- SeriesFine -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

theorem series_bound {A U y : ℝ} (hz : z ∈ Ico (3/2:ℝ) 2)
    (hp : |P z| ≤ cap) (hr : admissible r) (hy : 1 ≤ y)
    (hh : |(P z-P2)*y^2| ≤ A*y) (he : baseSeries r z = P z*U+correction r z)
    (hm : |(2-z)*U-shape y| ≤ mainC r*y) :
    |(2-z)*baseSeries r z-P2*shape y| ≤ (cap*mainC r+4*(cap/r+1)+4*A)*y := by
  have h0 := hr.1
  have h1 := ((log_neg_iff h0).mp (by linarith [hr.2.1] : log r < 0)).le
  have hl := sub_pos.mpr hz.2
  have hv := cap_pos
  have ha : |P z*((2-z)*U-shape y)| ≤ cap*(mainC r*y) := by
    rw [abs_mul]
    exact mul_le_mul hp hm (abs_nonneg _) hv.le
  have hb : |(2-z)*correction r z| ≤ 4*(cap/r+1)*y := by
    rw [abs_mul,abs_of_pos hl]
    apply (mul_le_mul_of_nonneg_left (correction_fine hz hp h0 h1) hl.le).trans
    rw [show (2-z)*(2*(cap/r+1)*(1/((2-z)/2))) = 4*(cap/r+1) by field_simp; norm_num]
    exact le_mul_of_one_le_right (by positivity) hy
  have hc : |(P z-P2)*shape y| ≤ 4*(A*y) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (shape_le hy) (abs_nonneg _)).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)] at hh
    linarith only [hh]
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2]
end Farhi.Paper.Finer
end

/- AtBoundary -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Finer
open Disk PoleProof Continued
variable {z t r K x ℓ d : ℝ}

/-- The first expansion in §10, for the actual generating series. -/
theorem base (hr : admissible r) (hs : RegularEuler.B*r ≤ 1) : AtEquality.Base r := by
  obtain ⟨A,_,ha⟩ := (AtEquality.slow AtEquality.regular).exists_pos
  apply IsBigO.of_bound (cap*mainC r+4*(cap/r+1)+4*A)
  have h1 := ((log_neg_iff hr.1).mp (by linarith [hr.2.1] : log r < 0)).le
  filter_upwards [formula betaStar hr,cap_near,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (3/2:ℝ) < 2)),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by linarith [hr.1] : 2-2*r < 2)),
    ha.bound,R_top.eventually (eventually_ge_atTop 1),shift_left.eventually small_square,
    shift_left.eventually beta_near] with z hz hp h2 h3 h4 hh hR hv hb
  have hz2 : z < 2 := h2
  have hz1 : 3/2 < z := h3
  have hz0 : 2-2*r < z := h4
  have hl : 0 < 2-z := by linarith
  have hδ : (2-z)/2 ≤ r := by linarith
  obtain ⟨hi,hd⟩ := normalize_integral betaStar ⟨by linarith,hz2.le⟩ h1 hz.1
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by linarith : 0 ≤ R z)] at hh ⊢
  apply series_bound ⟨hz1.le,hz2⟩ hp hr hR hh (hz.2.trans hd)
  rw [R,one_div,log_inv] at hR ⊢
  exact main_scale hl (by linarith) hδ hr.2.1 hs hv hR hi hb

/-- Both directions of Theorem 15, including divergence at D = 4 log 2. -/
theorem theorem15 : Theorem15 := by
  have hb := RegularEuler.B_pos
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), admissible r ∧ RegularEuler.B*r ≤ 1 := by
    filter_upwards [eventually_admissible,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : 0 < 1/RegularEuler.B))] with r hr hh
    exact ⟨hr,by linarith [(le_div_iff₀ hb).mp (show r < 1/RegularEuler.B from hh).le]⟩
  obtain ⟨r,hr,hs⟩ := he.exists
  exact OddProof.theorem15 hr.1 hr.2.1 (show shift < shift+1 by linarith)
    (base hr hs) (added _ hr)
end Farhi.Paper.Finer
end

#print axioms Farhi.Paper.Finer.correction_fine
#print axioms Farhi.Paper.Finer.main_scale
#print axioms Farhi.Paper.Finer.small_square
#print axioms Farhi.Paper.Finer.beta_near
#print axioms Farhi.Paper.Finer.shape_le
#print axioms Farhi.Paper.Finer.series_bound
#print axioms Farhi.Paper.Finer.base
#print axioms Farhi.Paper.Finer.theorem15
