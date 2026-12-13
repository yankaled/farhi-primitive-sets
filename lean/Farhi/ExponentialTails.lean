import Farhi.GeneralFlow

/-!
# Exponential distributions with a capped exponent

The survival function at exponent `e` decays at speed
`c * min e k`. The cap makes the upper estimates uniform in the exponent
when the odd part stays small. Each integral reduces to a difference
of two evaluations of the same rational function.
-/

noncomputable section
open Filter Topology MeasureTheory
namespace Farhi.FixedShift
open Transform

variable {c : ℝ} {k : ℕ}

def speed (c : ℝ) (k e : ℕ) : ℝ := c * (min e k : ℕ)

def survival (c : ℝ) (k e : ℕ) (t : ℝ) : ℝ := decay (speed c k e) t

def rateDensity (c : ℝ) (k e : ℕ) (t : ℝ) : ℝ :=
  speed c k e * survival c k e t

theorem speed_nonneg (hc : 0 < c) (k e : ℕ) : 0 ≤ speed c k e := by
  unfold speed
  positivity

theorem speed_pos (hc : 0 < c) (hk : 0 < k) {e : ℕ} (he : 0 < e) : 0 < speed c k e := by
  have hmin : 0 < min e k := by omega
  unfold speed
  positivity

theorem tails (hc : 0 < c) (hk : 0 < k) : Tails (survival c k) (rateDensity c k) where
  zero t := by simp [survival, speed, decay]
  dzero t := by simp [rateDensity, speed]
  at_zero e := by simp [survival, decay]
  nonneg e t _ := (Real.exp_pos _).le
  le_one e t ht :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (speed_nonneg hc _ _)) ht)
  step e t ht := by
    have hle : speed c k e ≤ speed c k (e+1) := by
      unfold speed
      gcongr
      omega
    have h : survival c k (e+1) t ≤ survival c k e t :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) ht)
    exact h.trans (by linarith [show 0 < survival c k e t from Real.exp_pos _])
  dnonneg e t _ := mul_nonneg (speed_nonneg hc _ _) (Real.exp_pos _).le
  cont e := by unfold survival decay; fun_prop
  deriv e t _ := by
    convert ((hasDerivAt_id' t).const_mul (-speed c k e)).exp using 1
    unfold rateDensity survival decay
    ring
  dintegrable e := by
    by_cases he : e = 0
    · subst e
      rw [show rateDensity c k 0 = fun _ => 0 by funext t; simp [rateDensity, speed]]
      exact integrable_zero _ _ _
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr
      (speed_pos hc hk (by omega : 0 < e))) 0).const_mul _
  limit e he := Kernel.tends_zero (speed_pos hc hk he)

theorem decay_add (l a t : ℝ) : decay (l+a) t = decay l t * decay a t := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

def value (c : ℝ) (k e : ℕ) (l : ℝ) :=
  (l + speed c k e) * B (l + speed c k e) - l / 2 * B (l + speed c k (e+1))

theorem value_integral (c : ℝ) (k e : ℕ) (l : ℝ) (h₁ : 0 < l + speed c k e)
    (h₂ : 0 < l + speed c k (e+1)) :
    Integral (fun t => decay l t * V (x t) *
      (rateDensity c k e t + l * (survival c k e t - survival c k (e+1) t / 2)))
      (value c k e l) := by
  refine (((V_integral h₁).scale (l + speed c k e)).sub ((V_integral h₂).scale (l / 2))).congr
    (fun t => ?_) rfl
  unfold rateDensity survival
  rw [decay_add, decay_add]
  ring

end Farhi.FixedShift
