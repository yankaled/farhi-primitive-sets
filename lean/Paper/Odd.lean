import Farhi.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-! §6, local recurrence. All bounds explicit for H ≥ 100. We write p as a
real variable; primality is immaterial except for the gap from 3 to 5. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper.Odd
def δ (p : ℝ) := log p / (p - 2)
def a (p : ℝ) (h : ℕ) (H : ℝ) := log p / p^2 * (p/2)^h / (H+1+h)^3
def d (p : ℝ) (h : ℕ) (H : ℝ) := max (h * δ p - a p h H) 0
def dot (p : ℝ) (h : ℕ) (H : ℝ) :=
  if a p h H < h * δ p then 3 * a p h H / (H+1+h) else 0
def M (H : ℝ) := ⌈100 * log H⌉₊

variable {H p : ℝ} {h : ℕ}

theorem δpos (hp : 3 ≤ p) : 0 < δ p :=
  div_pos (Real.log_pos (by linarith)) (by linarith)
theorem apos (hp : 3 ≤ p) (hH : 100 ≤ H) (k : ℕ) : 0 < a p k H := by
  have hp' : 0 < p := by linarith
  have hH' : 0 < H := by linarith
  have hl := Real.log_pos (show 1 < p by linarith)
  unfold a
  positivity

theorem cap_min (hH : 100 ≤ H) : 3 ≤ M H := by
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 / H by exact one_div_pos.mpr (by linarith))
  rw [one_div, Real.log_inv] at hu
  have hm : 100 * log H ≤ (M H : ℝ) := Nat.le_ceil _
  have hinv : H⁻¹ ≤ (1:ℝ)/100 := by rw [← one_div]; gcongr
  have : (3 : ℝ) ≤ M H := by linarith
  exact_mod_cast this

private theorem growth (hH : 100 ≤ H) (hh : M H ≤ h) :
    9 * (h:ℝ) * (H+1+h)^3 ≤ (3/2:ℝ)^h := by
  have hb : 100 * log H ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast hh)
  have h3 : (3:ℝ) ≤ h := by exact_mod_cast (cap_min hH).trans hh
  have hpos : 0 < H := by linarith
  have hlow := Real.log_le_sub_one_of_pos (show 0 < (3/2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlow
  have hlog : 1 / 3 ≤ log (3/2) := by linarith
  have hx : 0 < H + 1 + h := by positivity
  have hupper := Real.log_le_sub_one_of_pos (div_pos hx hpos)
  rw [Real.log_div hx.ne' hpos.ne'] at hupper
  have hdiv : (H + 1 + h)/H ≤ 1 + (1+(h:ℝ))/100 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  calc
    _ ≤ (H+1+h)^5 := by
      rw [show (5:ℕ) = 2+3 by rfl, pow_add]
      gcongr
      nlinarith
    _ ≤ (3/2:ℝ)^h := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      push_cast
      nlinarith

theorem vanishes (hp : 3 ≤ p) (hH : 100 ≤ H) (hh : M H ≤ h) : d p h H = 0 := by
  have hl := Real.log_pos (show 1 < p by linarith)
  have h2 : 0 < p - 2 := by linarith
  have hpos : 0 < p := by linarith
  have hpos' : 0 < H := by linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h from by have := cap_min hH; omega)
  have hratio : (3/2:ℝ)^h * p^2 ≤ 9 * (p/2)^h * (p-2) := by
    rw [hk,pow_add,pow_add]
    have hg : (3/2:ℝ)^k ≤ (p/2)^k := by gcongr
    calc
      _ ≤ ((3/2:ℝ)^2 * (p/2)^k) * p^2 := by gcongr
      _ = 9 * ((p/2)^2 * (p/2)^k) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hh' := (mul_le_mul_of_nonneg_right (growth hH hh) (sq_nonneg p)).trans hratio
  unfold d
  refine max_eq_right (sub_nonpos.mpr ?_)
  unfold δ a
  field_simp
  linarith

theorem step (hp : 3 ≤ p) (hH : 100 ≤ H) (h : ℕ) :
    2 * a p (h+1) H * (1 + 1/(H+1+h))^3 = p * a p h H := by
  have hp' : 0 < p := by linarith
  have hH' : 0 < H := by linarith
  unfold a
  push_cast
  rw [pow_succ (p/2)]
  field_simp
  ring

theorem step_loss (hp : 3 ≤ p) (hH : 100 ≤ H) (h : ℕ) :
    2 * a p (h+1) H + dot p (h+1) H ≤ p * a p h H := by
  let x := H+1+(h:ℝ)
  have hx : 0 < x := by unfold x; linarith
  have ha := apos hp hH (h+1)
  have hu : dot p (h+1) H ≤ 3 * a p (h+1) H / x := by
    unfold dot
    split
    · gcongr
      unfold x
      push_cast
      linarith
    · positivity
  rw [← step hp hH]
  change _ ≤ 2 * a p (h+1) H * (1+1/x)^3
  apply le_trans (add_le_add_right hu _)
  field_simp
  nlinarith [sq_nonneg x]
end Farhi.Paper.Odd
