import Farhi.CrossRemainder

/-! Integrals of the small prime powers and of the remaining majorant. -/

noncomputable section
open Finset
namespace Farhi.Cross
open Transform

private theorem power_decay (k : ℕ) (a t : ℝ) : decay a t ^ k = decay (k * a) t := by
  unfold decay
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem q_int {p : ℕ} (hp : p.Prime) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Integral (fun t => decay h t * q p t ^ k)
      ((1 / (p : ℝ)) ^ k * (1 / (h + k * Real.log p))) := by
  have hlog := log_pos hp.two_le
  have ha : 0 < h + k * Real.log p := by positivity
  refine ((basic_int ha).scale ((1 / (p : ℝ))^k)).congr (fun t => ?_) rfl
  rw [decay_add, q_eq hp, mul_pow, power_decay]
  ring

def cost (p l : ℝ) :=
  1/2 * ((1/p)^2 * (1 / (0.78 + 2*l))) +
  1/3 * ((1/p)^3 * (1 / (0.78 + 3*l))) +
  (1 / (4 * (1 - 1/p))) * ((1/p)^4 * (1 / (0.78 + 4*l)))

private theorem err_int {p : ℕ} (hp : p.Prime) :
    Integral (fun t => decay 0.78 t * err p t) (cost p (Real.log p)) := by
  have h := q_int hp (by norm_num : (0:ℝ) < 0.78)
  have hi := (((h 2).scale (1/2)).add ((h 3).scale (1/3))).add
    ((h 4).scale (1 / (4 * (1 - 1/(p : ℝ)))))
  refine hi.congr (fun t => ?_) ?_
  · unfold err
    ring
  · unfold cost
    push_cast
    rfl

private theorem err_sum_int (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Integral (fun t => decay 0.78 t * ∑ p ∈ s, err p t)
      (∑ p ∈ s, cost p (Real.log p)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact ⟨by simp [MeasureTheory.IntegrableOn], by simp⟩
  | @insert p s hp ih =>
    have h := (err_int (hs p (mem_insert_self p s))).add
      (ih fun q hq => hs q (mem_insert_of_mem hq))
    simpa only [sum_insert hp, mul_add] using h

def Rvalue := (∑ p ∈ small, cost p (Real.log p)) + 1/60 * (1 / (0.78 + 5.66))

theorem R_int : Integral (fun t => decay 0.78 t * R t) Rvalue := by
  have h := err_sum_int small (fun _ => small_prime)
  refine (h.add ((basic_int (show (0 : ℝ) < 0.78 + 5.66 by norm_num)).scale (1/60))).congr
    (fun t => ?_) rfl
  rw [R, decay_add]
  ring

private theorem cost_le {p l : ℝ} (hp : 1 < p) (hl : 0 ≤ l)
    (h : l ≤ Real.log p) : cost p (Real.log p) ≤ cost p l := by
  have hp' := zero_lt_one.trans hp
  have hpos : 0 < 1 - 1 / p := sub_pos.mpr (by
    simpa using (one_div_lt_one_div_of_lt zero_lt_one hp))
  unfold cost
  gcongr

private theorem log5 : 1.60 ≤ Real.log 5 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 5) 3 7
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log7 : 1.94 ≤ Real.log 7 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 7) 4 11
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log11 : 2.39 ≤ Real.log 11 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 11) 2 7
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log13 : 2.56 ≤ Real.log 13 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 13) 3 11
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem R_upper : Rvalue ≤ 0.03453 := by
  have he : ∀ f : ℕ → ℝ, (∑ p ∈ small, f p) =
      f 3 + (f 5 + (f 7 + (f 11 + f 13))) := by
    intro f
    norm_num [small, sum_insert]
  unfold Rvalue
  rw [he]
  push_cast
  apply le_trans (add_le_add (add_le_add
    (cost_le (by norm_num) (by norm_num) log_three_gt.le) (add_le_add
    (cost_le (by norm_num) (by norm_num) log5) (add_le_add
    (cost_le (by norm_num) (by norm_num) log7) (add_le_add
    (cost_le (by norm_num) (by norm_num) log11)
    (cost_le (by norm_num) (by norm_num) log13))))) le_rfl)
  norm_num [cost]

end Farhi.Cross
