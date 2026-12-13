import Farhi.Laplace

/-!
# Rational estimates for arbitrary fixed shifts

The first two inequalities enclose the transform of `V`.
The other two estimates correspond to the exponential tail before
and after the exponent cutoff.
-/

noncomputable section
namespace Farhi.FixedShift
open Transform
variable {s a c l C L : ℝ}

set_option maxHeartbeats 600000 in
theorem B_lower (hs : 0 < s) : 2 / (s * (s + 5)) ≤ B s := by
  let d : ℝ := 10 * s * (s+1) * (s+2) * (s+3) * (s+4) * (s+5)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (B s - 2 / (s * (s+5))) =
      720 + 990 * s + 390 * s^2 + 48 * s^3 := by
    unfold d B
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (show 0 ≤ d * (B s - 2 / (s * (s+5))) by rw [he]; positivity) hd)

set_option maxHeartbeats 600000 in
theorem B_upper (hs : 0 < s) : B s ≤ 2 / s^2 := by
  let d : ℝ := 10 * s^2 * (s+1) * (s+2) * (s+3) * (s+4)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (2 / s^2 - B s) =
      480 + 760 * s + 350 * s^2 + 52 * s^3 := by
    unfold d B
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (show 0 ≤ d * (2 / s^2 - B s) by rw [he]; positivity) hd)

private theorem lower_component (hs : 0 < s) : 2 / s - 10 / s^2 ≤ s * B s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (B_lower hs) hs.le)
  field_simp
  linarith

private theorem upper_component (ha : 0 ≤ a) (hc : 0 < c) (hs : 4 * (a+c) ≤ s) :
    (s-a) / 2 * B (s+c) ≤ 1/s - (a+c)/s^2 := by
  have hs' : 0 < s := by linarith
  have hsc : 0 < s+c := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (B_upper hsc) (by linarith : 0 ≤ (s-a)/2))
  have hpoly : 0 ≤ s^2 - (2*a+c)*s - c*(a+c) := by
    nlinarith [mul_nonneg (show 0 ≤ s - 4*(a+c) by linarith) hs'.le,
      mul_nonneg ha hc.le, mul_nonneg hc.le (show 0 ≤ s - (a+c) by linarith)]
  field_simp
  linarith only [mul_nonneg hc.le hpoly]

theorem early_bound (hC : 0 ≤ C) (hc : c = 2 * (C + 20)) (ha : 0 ≤ a)
    (hs : s = l + a) (hL : l ≤ L) (hbig : (a + c)^2 < (C + 20) * L)
    (hlarge : 4 * (a + c) ≤ L) (hsL : L ≤ s) :
    1 / (L-C) < s * B s - l / 2 * B (s+c) := by
  have hc' : 0 < c := by linarith
  have hs' : 0 < s := by linarith
  have hsc : 4 * (a+c) ≤ s := hlarge.trans hsL
  have hpos : 0 < s - a - C := by linarith
  have h1 := lower_component hs'
  have h2 := upper_component ha hc' hsc
  have hstrict : 1 / (s-a-C) < 1 / s + (a+c-10)/s^2 := by
    have hmul := mul_le_mul_of_nonneg_left hsL (by linarith : 0 ≤ C+20)
    have hmul' := mul_le_mul_of_nonneg_right (show C+20 ≤ c-C-10 by linarith) hs'.le
    have haux := mul_nonneg (show 0 ≤ c-C by linarith) (show 0 ≤ a+c by linarith)
    field_simp
    linarith only [hbig, hmul, hmul', haux, ha, hC]
  apply lt_of_le_of_lt (one_div_le_one_div_of_le hpos (show s-a-C ≤ L-C by linarith))
  rw [show l = s-a by linarith]
  simp only [div_eq_mul_inv] at hstrict h1 h2 ⊢
  linarith only [hstrict, h1, h2]

theorem late_bound (hC : 0 ≤ C) (ha : C+20 ≤ a) (hl : 0 ≤ l) (hs : s = l + a)
    (hL : l + C + (C+20) + 5 ≤ L) (hbig : a^2 < (C+20) * (L-C)) :
    1 / (L-C) < s * B s - l / 2 * B s := by
  have hs' : 0 < s := by linarith
  have hpos : 0 < L - C := by linarith
  rw [show s * B s - l / 2 * B s = (s+a)/2 * B s by rw [hs]; ring]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (B_lower hs')
    (by linarith : 0 ≤ (s+a)/2))
  have he : 0 ≤ (s + a - (C+20)) * ((L - C) - (s - a) - (C+20) - 5) :=
    mul_nonneg (by linarith) (by linarith)
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ C + 20 + 5 by linarith)
  have h2 : 0 ≤ (C+20) * a := mul_nonneg (by linarith) (by linarith)
  field_simp
  linarith only [he, h1, h2, hbig]

end Farhi.FixedShift
