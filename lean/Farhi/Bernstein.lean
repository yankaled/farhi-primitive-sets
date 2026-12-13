import Farhi.BernsteinSigns
import Farhi.BernsteinCalculus

/-! The finite certificate gives an admissible family of exponent tails. -/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cutoff
open Transform

private theorem decay_power (j : ℕ) (t : ℝ) :
    decay (6*(j : ℝ)) t = (Real.exp (-6*t))^j := by
  unfold decay
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem sign_at {a : ℕ → ℤ} {t : ℝ} (ht : 0 ≤ t)
    (ha : Basis.positive a = true) :
    0 ≤ ∑ j ∈ range 36, (a j : ℝ) * decay (6*(j : ℝ)) t := by
  have h : Real.exp (-6*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  simp_rw [decay_power]
  exact Basis.positive_sound (Real.exp_pos _).le h ha

theorem D_nonneg (e : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D e t := by
  rw [D_eq]
  refine div_nonneg ?_ (by norm_num)
  have h := sign_at ht (Bool.and_eq_true_iff.mp (signs_ok e)).1
  simpa only [derivativeRow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h

theorem B_step (e : ℕ) (t : ℝ) (ht : 0 ≤ t) : B (e+1) t ≤ 2 * B e t := by
  have h := sign_at ht (Bool.and_eq_true_iff.mp (signs_ok e)).2
  simp only [stepRow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum] at h
  rw [B_eq, B_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (by norm_num)

theorem B_anti (e : ℕ) : AntitoneOn (B e) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (B_cont e)
  · exact fun t _ => (B_deriv e t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(B_deriv e t).deriv]
    exact neg_nonpos.mpr (D_nonneg e (interior_subset ht))

theorem B_nonneg (e : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B e t := by
  rcases e.eq_zero_or_pos with rfl | he
  · exact (B_zero t).symm ▸ zero_le_one
  refine le_of_tendsto (B_limit e he) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact B_anti e ht (ht.trans hu) hu

theorem B_le_one (e : ℕ) (t : ℝ) (ht : 0 ≤ t) : B e t ≤ 1 :=
  (B_anti e (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) ht ht).trans_eq (B_start e)

theorem valid : Tails B D where
  zero := B_zero
  dzero := D_zero
  at_zero := B_start
  nonneg := B_nonneg
  le_one := B_le_one
  step := B_step
  dnonneg e _ h := D_nonneg e h.le
  cont := B_cont
  deriv e t _ := B_deriv e t
  dintegrable := D_integrable
  limit := B_limit

end Farhi.Cutoff
