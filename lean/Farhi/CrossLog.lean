import Farhi.CrossSeries
import Farhi.OddEuler
import Farhi.LogBounds

/-!
# Prime powers in the logarithm of the odd Euler product

We bound the logarithmic remainder one prime at a time. At the small
primes we keep the second and third powers explicitly. For the rest
the second power and a geometric denominator suffice.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

def loss (u : ℝ) := -Real.log (1-u) - u

theorem loss_lower {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : u^2 / 2 ≤ loss u := by
  have hs := log_sum hu hu'
  have h := hs.summable.sum_le_tsum (range 2) (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [sum_range_succ] at h
  unfold loss
  linarith

theorem loss_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : 0 ≤ loss u :=
  (show 0 ≤ u^2 / 2 by positivity).trans (loss_lower hu hu')

private theorem log_tail {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (m : ℕ) :
    -Real.log (1-u) ≤ (∑ i ∈ range m, u^(i+1) / ((i : ℝ)+1)) +
      u^(m+1) / (((m : ℝ)+1) * (1-u)) := by
  have hs := (hasSum_nat_add_iff' m).mpr (log_sum hu hu')
  have hg := (hasSum_geometric_of_lt_one hu hu').mul_left
    (u^(m+1) / ((m : ℝ)+1))
  have hle := hasSum_le (f := fun i : ℕ => u^(i+m+1) / (((i+m : ℕ) : ℝ)+1))
    (fun i => show _ ≤ u^(m+1) / ((m : ℝ)+1) * u^i by
      dsimp only
      rw [div_mul_eq_mul_div, ← pow_add, show m+1+i = i+m+1 by omega, Nat.cast_add]
      gcongr
      linarith [show 0 ≤ (i : ℝ) by positivity]) hs hg
  rw [← div_eq_mul_inv, div_div] at hle
  linarith

theorem loss_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    loss u ≤ u^2 / (2*(1-u)) := by
  have h := log_tail hu hu' 1
  norm_num [sum_range_succ] at h
  unfold loss
  linarith

theorem q_pos {p : ℕ} (hp : p.Prime) (t : ℝ) : 0 < q p t := by
  have h := hp.pos
  unfold q
  positivity

theorem q_le {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    q p t ≤ 1 / (p : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

private theorem one_div_lt_one {x : ℝ} (hx : 1 < x) : 1 / x < 1 := by
  simpa using one_div_lt_one_div_of_lt zero_lt_one hx

theorem q_lt {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) : q p t < 1 :=
  (q_le hp ht).trans_lt (one_div_lt_one (by exact_mod_cast hp.one_lt))

def err (p : ℕ) (t : ℝ) :=
  q p t ^ 2 / 2 + q p t ^ 3 / 3 + q p t ^ 4 / (4 * (1 - 1 / (p : ℝ)))

theorem loss_small {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    loss (q p t) ≤ err p t := by
  have h := log_tail (q_pos hp t).le (q_lt hp ht) 3
  norm_num [sum_range_succ] at h
  unfold loss err
  refine le_trans (b := q p t ^ 2 / 2 + q p t ^ 3 / 3 + q p t ^ 4 / (4 * (1 - q p t))) ?_ ?_
  · linarith
  have hden : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr (one_div_lt_one (by exact_mod_cast hp.one_lt))
  gcongr
  exact q_le hp ht

theorem loss_large {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t)
    (hl : 2.83 ≤ Real.log p) :
    loss (q p t) ≤ decay 5.66 t / (2 * (p : ℝ) * (p-1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  have hden := sub_pos.mpr (one_div_lt_one hp')
  calc
    _ ≤ q p t ^ 2 / (2*(1 - 1 / (p : ℝ))) := by
      refine le_trans (loss_upper (q_pos hp t).le (q_lt hp ht)) ?_
      gcongr
      exact q_le hp ht
    _ = decay (Real.log p + Real.log p) t / (2 * (p : ℝ) * (p-1)) := by
      rw [q_eq hp, decay_add]
      have hp1 := sub_pos.mpr hp'
      field_simp
    _ ≤ _ := by
      have hp1 := sub_pos.mpr hp'
      unfold decay
      gcongr
      linarith

end Farhi.Cross
