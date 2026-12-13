import Farhi.CrossSeries

/-!
# Rational bounds for the logarithmic series

After the first eight terms, compare the summands with successive
differences of `1 / (2 * (n + c))`, taking a different shift on each side.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross

private def tail (c : ℝ) (n : ℕ) := 1 / (2 * ((n : ℝ)+c))

private theorem tail_lim (c : ℝ) : Tendsto (tail c) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + c)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  unfold tail
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h

private def approx (h c : ℝ) (n : ℕ) := (∑ i ∈ range n, jTerm h i) + tail c n

private theorem approx_lim {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    Tendsto (fun n : ℕ => approx h c (n+8)) atTop (𝓝 (J h)) := by
  have hlim := ((jTerm_sum hh).hasSum.tendsto_sum_nat.add (tail_lim c)).comp
    (tendsto_add_atTop_nat 8)
  simpa only [Function.comp_def, J, approx, add_zero] using hlim

private theorem left_step {n : ℕ} (hn : 8 ≤ n) :
    tail 0.71 n - tail 0.71 (n+1) ≤ jTerm 0.78 n := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tail jTerm
  push_cast
  field_simp
  nlinarith

private theorem right_step {n : ℕ} (hn : 8 ≤ n) :
    jTerm 0.90 n ≤ tail 0 n - tail 0 (n+1) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold tail jTerm
  push_cast
  field_simp
  nlinarith

theorem J_lower : 0.64806 ≤ J 0.78 := by
  suffices h : ∀ n : ℕ, 0.64806 ≤ approx 0.78 0.71 (n+8) from
    ge_of_tendsto (approx_lim (by norm_num : (0 : ℝ) ≤ 0.78) 0.71) (Eventually.of_forall h)
  intro n
  induction n with
  | zero => norm_num [approx, jTerm, tail, sum_range_succ]
  | succ n ih =>
    rw [Nat.succ_add, approx, sum_range_succ]
    unfold approx at ih
    linarith only [ih, left_step (n := n+8) (by omega)]

theorem J_upper : J 0.90 ≤ 0.6341 := by
  suffices h : ∀ n : ℕ, approx 0.90 0 (n+8) ≤ 0.6341 from
    le_of_tendsto (approx_lim (by norm_num : (0 : ℝ) ≤ 0.90) 0) (Eventually.of_forall h)
  intro n
  induction n with
  | zero => norm_num [approx, jTerm, tail, sum_range_succ]
  | succ n ih =>
    rw [Nat.succ_add, approx, sum_range_succ]
    unfold approx at ih
    linarith only [ih, right_step (n := n+8) (by omega)]

end Farhi.Cross
