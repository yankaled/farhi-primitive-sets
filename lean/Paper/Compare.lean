import Paper.ExponentialBound

/-! Uniform comparison for the monotonicity test of Lemma 5. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper.Binary

theorem E_min {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 1/20 ≤ exp x * E x := by
  have hi := e_integrable hx
  have hs : Ioc (1:ℝ) 2 ⊆ Ioi x := fun u hu => hx'.trans_lt hu.1
  have he : 1/10 ≤ exp (-2) := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have he' : 1/20 ≤ E x := by
    have hl : (∫ _ : ℝ in Ioc 1 2, (1:ℝ)/20) = 1/20 := by
      rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [← hl]
    apply le_trans _ (setIntegral_mono_set hi ?_ (Eventually.of_forall hs))
    · refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hs) measurableSet_Ioc ?_
      intro u hu
      have hpos : 0 < u := hx.trans (hs hu)
      have hu' : u ≤ 2 := hu.2
      have hh := he.trans (exp_le_exp.mpr (neg_le_neg hu'))
      rw [le_div_iff₀ hpos]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have := hx.trans hu
      exact div_nonneg (exp_pos _).le this.le
  exact he'.trans (le_mul_of_one_le_left (E_bounds hx).1 (one_le_exp_iff.mpr hx.le))

theorem G_id {e H : ℝ} (he : 0 < e) (hH : 0 < H) :
    G e H = e*log (1+2*H/e)+2*H*log (1+e/(2*H)) := by
  rw [show 1+2*H/e=(e+2*H)/e by field_simp,
    show 1+e/(2*H)=(e+2*H)/(2*H) by field_simp; ring,
    log_div (by positivity) he.ne',log_div (by positivity) (by positivity)]
  unfold G
  ring

theorem log_line {z : ℝ} (hz : 0 < z) : log z ≤ z/100 + 100 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < z/100)
  rw [log_div hz.ne' (by norm_num)] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

theorem G_small {e H : ℝ} (he : 1 ≤ e) (hH : 10000 ≤ H) :
    G e H ≤ e * (H - 2*log H - 1) := by
  have he' : 0 < e := by linarith
  have hH' : 0 < H := by linarith
  rw [G_id he' hH']
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1+e/(2*H))
  have h2 : 2*H*log (1+e/(2*H)) ≤ e := by
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 2*H)]
    linarith
  have h3 : 2*H/e ≤ 2*H := div_le_self (by positivity) he
  have h4 : log (1+2*H/e) ≤ H - 2*log H - 2 := by
    linarith [log_line (by positivity : 0 < 1+2*H/e),log_line hH']
  linarith [mul_le_mul_of_nonneg_left h4 he'.le]

theorem G_large {e H : ℝ} (he : H^2 ≤ e) (hH : 10000 ≤ H) : G e H ≤ e * (1/20) := by
  have hH' : 0 < H := by linarith
  have he' : 0 < e := lt_of_lt_of_le (by positivity) he
  rw [G_id he' hH']
  have h1 : e*log (1+2*H/e) ≤ 2*H := by
    rw [mul_comm,← le_div_iff₀ he']
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+2*H/e)]
  have h2 := mul_le_mul_of_nonneg_left (log_line (by positivity : 0 < 1+e/(2*H))) (by positivity : 0 ≤ 2*H)
  rw [show 2*H*((1+e/(2*H))/100+100) = 2*H*(100+1/100)+e/100 by field_simp; ring] at h2
  nlinarith

theorem compare {e t : ℝ} (he : 1 ≤ e) (ht : 0 < t) (hH : 10000 ≤ Odd.H t)
    (hx : b*e*t ≤ 1) : G e (Odd.H t) ≤ e * (exp (b*e*t) * E (b*e*t)) := by
  have hH' : 0 < Odd.H t := by linarith
  have he' : 0 < e := by linarith
  have hb := b_pos
  have hx' : 0 < b*e*t := by positivity
  rcases le_total e (Odd.H t ^ 2) with h|h
  · apply (G_small he hH).trans
    apply mul_le_mul_of_nonneg_left _ he'.le
    apply le_trans _ (E_lower hx')
    have h1 := Real.log_le_log he' h
    rw [log_pow] at h1
    have h2 : log b ≤ 0 := log_nonpos hb.le (by
      unfold b
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    rw [log_mul (by positivity) ht.ne',log_mul hb.ne' he'.ne']
    unfold Odd.H γ at *
    norm_num only [Nat.cast_ofNat] at h1
    linarith [eulerMascheroniConstant_lt_two_thirds]
  · exact (G_large h hH).trans (mul_le_mul_of_nonneg_left (E_min hx' hx) he'.le)

end Farhi.Paper.Binary
