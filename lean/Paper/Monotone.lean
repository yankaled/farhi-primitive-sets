import Paper.Compare

/-! Monotonicity for the literal truncated B in §§5,10. Keep the
correction at the right endpoint fixed, to avoid differentiating at a kink. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Farhi.Paper.Binary

theorem B_zero (α t : ℝ) : B α 0 t = 1 := by simp [B,adjusted,G,F_zero]

theorem G_nonneg {e H : ℝ} (he : 0 < e) (hH : 0 < H) : 0 ≤ G e H := by
  rw [G_id he hH]
  have h1 := log_nonneg (show 1 ≤ 1+2*H/e by bound)
  have h2 := log_nonneg (show 1 ≤ 1+e/(2*H) by bound)
  positivity

theorem correction_le {α e H : ℝ} (ha : 0 ≤ α) (he : 0 < e) (hH : 3 ≤ H) :
    max (adjusted α e H) 0 ≤ G e H := by
  have hh : 1 ≤ H := by linarith
  have h0 := zero_lt_one.trans_le hh
  refine max_le (sub_le_self _ (mul_nonneg ha (sub_nonneg.mpr ?_))) (G_nonneg he h0)
  unfold g
  gcongr
  · exact log_nonneg hh
  · linarith

theorem correction_mono {α e : ℝ} (ha : 0 ≤ α) (he : 0 ≤ e) :
    MonotoneOn (adjusted α e) (Ici 3) := by
  have hf : DifferentiableOn ℝ (adjusted α e) (Ici 3) := by
    intro H hH
    exact (adjusted_deriv he (by linarith [show 3 ≤ H from hH])).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuousOn (hf.mono interior_subset)
  intro H hH
  have h3 : 3 ≤ H := interior_subset hH
  have hh : 0 < H := by linarith
  have h1 : 1 ≤ log H := (le_log_iff_exp_le hh).mpr (by linarith [exp_one_lt_d9])
  have hu : 0 < H+e/2 := by positivity
  have hl := log_le_sub_one_of_pos (div_pos hu hh)
  rw [log_div hu.ne' hh.ne',le_sub_iff_add_le,le_div_iff₀ hh] at hl
  have hd : 2*log (H+e/2)/(H+e/2) ≤ 2*log H/H := by
    rw [div_le_div_iff₀ hu hh]
    nlinarith
  rw [(adjusted_deriv he hh).deriv,(GH he hh).deriv]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hd)).trans
    (mul_nonneg (by norm_num) (log_nonneg (by bound))))

def fixed (e K t : ℝ) := F (b*e*t) + b*t*exp (-(b*e*t)) * K

theorem fixed_deriv {e t : ℝ} (he : 0 < e) (ht : 0 < t) (K : ℝ) :
    HasDerivAt (fixed e K) (b*(-e*E (b*e*t) + exp (-(b*e*t))*(1-b*e*t)*K)) t := by
  have hb := b_pos
  have hd := (hasDerivAt_id' t).const_mul (b*e)
  have hf := (F_deriv (by positivity : 0 < b*e*t)).comp t hd
  convert hf.add ((((hasDerivAt_id' t).const_mul b).mul (hd.neg.exp)).mul_const K) using 1
  simp only [Pi.neg_apply]
  ring

theorem fixed_sign {e t K : ℝ} (he : 1 ≤ e) (ht : 0 < t) (hH : 10000 ≤ Odd.H t)
    (hK : 0 ≤ K) (hg : K ≤ G e (Odd.H t)) : deriv (fixed e K) t ≤ 0 := by
  have hb := b_pos
  have he' : 0 < e := by linarith
  have hx : 0 < b*e*t := by positivity
  rw [(fixed_deriv he' ht K).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos hb.le
  rw [neg_mul,neg_add_eq_sub,sub_nonpos]
  by_cases hs : b*e*t ≤ 1
  · have hd := mul_le_mul_of_nonneg_left (hg.trans (compare he ht hH hs)) (exp_pos (-(b*e*t))).le
    have h1 : exp (-(b*e*t)) * (e * (exp (b*e*t) * E (b*e*t))) = e*E (b*e*t) := by
      rw [exp_neg]
      field_simp
    rw [h1] at hd
    exact le_trans (by nlinarith [mul_nonneg (show 0 ≤ exp (-(b*e*t))*(b*e*t) by positivity) hK]) hd
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)) hK).trans
      (mul_nonneg he'.le (E_bounds hx).1)

theorem largeH {t : ℝ} (ht : 0 < t) (hu : t ≤ exp (-10000)) : 10000 ≤ Odd.H t := by
  unfold Odd.H
  linarith [(log_le_iff_le_exp ht).mpr hu]

theorem B_anti {α : ℝ} (ha : 0 ≤ α) (j : ℕ) :
    AntitoneOn (B α j) (Ioc 0 (exp (-10000))) := by
  intro u hu v hv huv
  by_cases hz : j = 0
  · simp [hz,B_zero]
  have he : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have he' : (0:ℝ) < j := by linarith
  let K := max (adjusted α j (Odd.H v)) 0
  have hu' := hu.1
  have hh (t : ℝ) (h : t ∈ Icc u v) : 10000 ≤ Odd.H t :=
    largeH (hu'.trans_le h.1) (h.2.trans hv.2)
  have hK (t : ℝ) (h : t ∈ Icc u v) : K ≤ max (adjusted α j (Odd.H t)) 0 := by
    have hh' : 3 ≤ Odd.H v := by linarith [largeH hv.1 hv.2]
    have hle : Odd.H v ≤ Odd.H t := neg_le_neg (Real.log_le_log (hu'.trans_le h.1) h.2)
    exact max_le_max (correction_mono ha he'.le hh' (hh'.trans hle) hle) le_rfl
  have hf : DifferentiableOn ℝ (fixed j K) (Icc u v) := fun t ht =>
    (fixed_deriv he' (hu'.trans_le ht.1) K).differentiableAt.differentiableWithinAt
  have hm : AntitoneOn (fixed j K) (Icc u v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn (hf.mono interior_subset)
    intro t ht
    have hs := interior_subset ht
    exact fixed_sign he (hu'.trans_le hs.1) (hh t hs) (le_max_right _ _)
      ((hK t hs).trans (correction_le ha he' (by linarith [hh t hs])))
  have hb := b_pos
  refine (hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hK u (left_mem_Icc.mpr huv)) (by positivity))
end Farhi.Paper.Binary
