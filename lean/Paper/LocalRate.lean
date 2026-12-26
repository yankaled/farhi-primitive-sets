import Paper.Tails
import Paper.PrimeSum
/-! Exact local identities in §6. Here out at h+1 is the negative
derivative of the next tail outside the exceptional set of Odd.tail_ae. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper.Odd

def αp (p : ℝ) (h : ℕ) (t : ℝ) :=
  (d p h (H t) - r p t * d p (h+1) (H t)) / (1-r p t)
def cp (p : ℝ) (h : ℕ) (t : ℝ) := 1-t*αp p h t
def q (p : ℝ) (h : ℕ) (t : ℝ) := tail p h t - tail p (h+1) t
variable {p t : ℝ}

theorem r_lt (hp : 3 ≤ p) (ht : 0 < t) : r p t < 1/2 := by
  rw [r, ← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1/2), one_div,Real.log_inv]
  nlinarith [Real.log_lt_log (by norm_num : (0:ℝ) < 2) (show 2 < p by linarith),
    Real.log_pos (show 1 < p by linarith)]

theorem cell_factor (hp : 3 ≤ p) (ht : 0 < t) (h : ℕ) :
    q p h t = (1-r p t)*r p t ^ h * cp p h t := by
  have hr : 0 < 1 - r p t := by linarith [r_lt hp ht]
  unfold q tail cp αp
  rw [pow_succ]
  field_simp
  ring

theorem cp_pos (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    0 < cp p h t := by
  have h1 : 0 < q p h t := tail_cell hp ht ht' h
  rw [cell_factor hp ht] at h1
  have h2 : 0 < 1 - r p t := by linarith [r_lt hp ht]
  have h3 : 0 < r p t := exp_pos _
  exact pos_of_mul_pos_right h1 (by positivity)

theorem excess (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    out p (h+1) t / q p h t - r p t * log p / (1-r p t) =
      r p t / ((1-r p t)*cp p h t) *
        (h * log p + d p (h+1) (H t) - dot p (h+1) (H t) -
          t * log p * (((h:ℝ)+1)*d p (h+1) (H t)-αp p h t)) := by
  have hr : 0 < 1-r p t := by linarith [r_lt hp ht]
  have hc := cp_pos hp ht ht' h
  have hp' : 0 < r p t := exp_pos _
  rw [cell_factor hp ht,out,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  unfold cp
  ring

theorem zero_bounds (hp : 3 ≤ p) (ht : 0 < t) (ht' : t ≤ exp (-1000)) :
    ‖q p 0 t - 1‖ ≤ r p t ∧ ‖out p 1 t / q p 0 t‖ ≤ 4 * (r p t * log p) := by
  have hd := d_bound hp ht ht' 1
  have hl := Real.log_pos (show 1 < p by linarith)
  have hpos : 0 < r p t := exp_pos _
  have hr := r_lt hp ht
  have hq : q p 0 t = 1-r p t * (1-t*d p 1 (H t)) := by
    rw [q,tail_zero hp ht ht',tail,pow_one]
  have ht0 := mul_nonneg ht.le hd.1
  have hh : 1/2 < q p 0 t := by rw [hq]; nlinarith
  have hx : d p 1 (H t) ≤ log p := by
    have := apos hp (show 100 ≤ H t by linarith [Hbound ht ht']) 1
    rw [d,max_le_iff,Nat.cast_one,one_mul]
    refine ⟨?_,hl.le⟩
    have hδ : δ p ≤ log p := by rw [δ,div_le_iff₀ (by linarith : 0 < p-2)]; nlinarith
    linarith
  have hdot : 0 ≤ dot p 1 (H t) := by
    have hH := Hbound ht ht'
    have hH' : 0 < H t := by linarith
    have := apos hp (show 100 ≤ H t by linarith) 1
    unfold dot
    split <;> positivity
  have hu : out p 1 t ≤ r p t * (2*log p) := by
    rw [out,pow_one,Nat.cast_one,one_mul]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    nlinarith
  have hq0 : 0 < q p 0 t := by linarith
  constructor
  · rw [Real.norm_eq_abs,hq]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (out_nn hp ht ht' 1) hq0.le),
      div_le_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_left hh.le (show 0 ≤ r p t * log p by positivity)]
end Farhi.Paper.Odd
