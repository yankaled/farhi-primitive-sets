import Paper.Compare
/-! §10. Truncation and order for all exponents. -/
noncomputable section
open Real Filter Topology Set
namespace Farhi.Paper.Binary

def margin (α e H : ℝ) := 2*H-α*(log (H+e/2)+log H)

theorem adjusted_id {α e H : ℝ} (he : 0 < e) (hH : 0 < H) :
    adjusted α e H = e*log (1+2*H/e) + (log (H+e/2)-log H) * margin α e H := by
  rw [adjusted,G_id he hH,
    show 1+e/(2*H)=(H+e/2)/H by field_simp,log_div (by positivity) hH.ne']
  unfold g margin
  ring

theorem decreasing_margin {α H : ℝ} (ha : 0 ≤ α) (hH : 0 < H) :
    AntitoneOn (fun e => margin α e H) (Ioi 0) := by
  intro e he f _ hef
  have he' : 0 < e := he
  unfold margin
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left
    (Real.log_le_log (by positivity) (by linarith)) _) ha) _

theorem derivative_e {α e H : ℝ} (he : 0 < e) (hH : 0 < H) :
    HasDerivAt (fun y => adjusted α y H)
      (log (1+2*H/e) - α*log (H+e/2)/(H+e/2)) e := by
  have h := (hasDerivAt_id' e).add_const (2*H)
  have h1 := h.mul (h.log (by positivity : e+2*H ≠ 0))
  have h2 := (hasDerivAt_id' e).mul (Real.hasDerivAt_log he.ne')
  have h3 := (gderiv (by positivity : 0 < H+e/2)).comp e (((hasDerivAt_id' e).div_const 2).const_add H)
  convert (((h1.sub h2).sub_const (2*H*log (2*H))).sub ((h3.sub_const (g H)).const_mul α)) using 1
  rw [show 1+2*H/e=(e+2*H)/e by field_simp,log_div (by positivity) he.ne']
  field_simp
  ring

theorem bad_derivative {α e H : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (he : 0 < e)
    (hh : 10000 ≤ H) (hm : margin α e H < 0) :
    deriv (fun y => adjusted α y H) e ≤ 0 := by
  have hH : 0 < H := by linarith
  have hU : 0 < H+e/2 := by positivity
  have hl : 0 ≤ log H := log_nonneg (by linarith)
  have hU' := Real.log_le_log hH (show H ≤ H+e/2 by linarith)
  have hL : α * log H ≤ H/2 := by nlinarith [log_line hH]
  unfold margin at hm
  have hlarge : 4*H ≤ e := by
    by_contra! h
    nlinarith [log_line hU]
  rw [(derivative_e he hH).deriv,sub_nonpos]
  have hline := log_le_sub_one_of_pos (by positivity : 0 < 1+2*H/e)
  apply (show log (1+2*H/e) ≤ 2*H/e by linarith).trans
  rw [div_le_div_iff₀ he hU]
  nlinarith [mul_le_mul_of_nonneg_right
    (show 3*H/2 ≤ α*log (H+e/2) by linarith) he.le]

theorem correction_step {α e H : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (he : 1 ≤ e)
    (hh : 10000 ≤ H) :
    max (adjusted α (e+1) H) 0 ≤ 2 * max (adjusted α e H) 0 := by
  have hH : 0 < H := by linarith
  have he' : 0 < e := by linarith
  have he1 : 0 < e+1 := by positivity
  have hpos : 0 ≤ max (adjusted α e H) 0 := le_max_right _ _
  refine max_le ?_ (by positivity)
  rcases le_or_gt 0 (margin α e H) with hm|hm
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 2))
    rw [adjusted_id he1 hH,adjusted_id he' hH,mul_add]
    apply add_le_add
    · rw [← mul_assoc]
      apply mul_le_mul (by linarith) _ (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
      apply Real.log_le_log (by positivity)
      gcongr
      linarith
    · rw [← mul_assoc]
      have h0 := Real.log_le_log hH (show H ≤ H+(e+1)/2 by linarith)
      have h1 : log (H+(e+1)/2)-log H ≤ 2*(log (H+e/2)-log H) := by
        have h2 := Real.log_le_log (show 0 < (H+(e+1)/2)*H by positivity)
          (show (H+(e+1)/2)*H ≤ (H+e/2)^2 by nlinarith)
        rw [log_mul (by positivity) hH.ne', log_pow] at h2
        norm_num only [Nat.cast_ofNat] at h2
        linarith
      apply le_trans (mul_le_mul_of_nonneg_left (decreasing_margin ha hH he' he1
        (by linarith)) (sub_nonneg.mpr h0))
      exact mul_le_mul_of_nonneg_right h1 hm
  · have hf : DifferentiableOn ℝ (fun y => adjusted α y H) (Icc e (e+1)) :=
      fun y hy => (derivative_e (he'.trans_le hy.1) hH).differentiableAt.differentiableWithinAt
    have hx : AntitoneOn (fun y => adjusted α y H) (Icc e (e+1)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn (hf.mono interior_subset)
      intro y hy
      have h := (interior_subset hy).1
      have hy' := he'.trans_le h
      exact bad_derivative ha ha' hy' hh ((decreasing_margin ha hH he' hy' h).trans_lt hm)
    have hle : e ≤ e+1 := by linarith
    have hc := hx (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    linarith [le_max_left (adjusted α e H) (0:ℝ)]
end Farhi.Paper.Binary
