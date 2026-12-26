import Paper.OddLaw
noncomputable section
open Real Filter Topology MeasureTheory
namespace Farhi.Paper.Odd
variable {p u v : ℝ}

theorem tail_ac (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ exp (-1000)) (p : ℝ) (h : ℕ) :
    AbsolutelyContinuousOnInterval (tail p h) u v := by
  have hc : ContDiffOn ℝ 1 H (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    exact (contDiffOn_id.log (fun _ hx => (hu.trans_le hx.1).ne')).neg
  have hr : ContDiffOn ℝ 1 (fun t => r p t ^ h) (Set.uIcc u v) := by
    unfold r
    fun_prop
  have ha : ContDiffOn ℝ 1 (fun t => h * δ p - a p h (H t)) (Set.uIcc u v) := by
    refine contDiffOn_const.sub (contDiffOn_const.div
      (((hc.add contDiffOn_const).add contDiffOn_const).pow 3) ?_)
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have hb := Hbound (hu.trans_le ht.1) (ht.2.trans hv)
    exact pow_ne_zero _ (by change H t+1+(h:ℝ) ≠ 0; linarith)
  obtain ⟨K,hK⟩ := ha.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  obtain ⟨L,hL⟩ := hr.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  have hd : AbsolutelyContinuousOnInterval (fun t => d p h (H t)) u v :=
    (((LipschitzWith.id (α := ℝ)).max_const 0).comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have hi : AbsolutelyContinuousOnInterval (fun t => t) u v :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  exact hL.absolutelyContinuousOnInterval.fun_mul
    (((LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).sub (hi.mul hd))

theorem tail_ae (hp : 3 ≤ p) (h : ℕ) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 (exp (-1000)) →
      HasDerivAt (tail p h) (-out p h t) t := by
  let bad := {t | t ∈ Set.Ioc 0 (exp (-1000)) ∧ a p h (H t) = h * δ p}
  have hlt (x y : ℝ) (hx : x ∈ bad) (hy : y ∈ bad) (he : x < y) : False := by
    have hcmp : H y < H x := neg_lt_neg (Real.log_lt_log hx.1.1 he)
    have hb := Hbound hy.1.1 hy.1.2
    have hnum : 0 < log p / p ^ 2 * (p/2)^h := by
      have hpos : 0 < p := by linarith
      have hlog := Real.log_pos (show 1 < p by linarith)
      positivity
    have hstrict : a p h (H x) < a p h (H y) := by
      apply div_lt_div_of_pos_left hnum (pow_pos (by linarith) _)
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    exact hstrict.ne (hx.2.trans hy.2.symm)
  have hs : bad.Subsingleton := by
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (hlt y x hy hx)) (le_of_not_gt (hlt x y hx hy))
  filter_upwards [hs.countable.ae_notMem volume] with t ht hm
  exact tail_deriv hm.1 hm.2 (fun he => ht ⟨hm,he⟩)

theorem tail_anti (hp : 3 ≤ p) (h : ℕ) :
    AntitoneOn (tail p h) (Set.Ioc 0 (exp (-1000))) := by
  intro x hx y hy hxy
  have he := (tail_ac hx.1 hxy hy.2 p h).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hxy] at he
  apply sub_nonpos.mp
  rw [← he]
  apply integral_nonpos_of_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [tail_ae hp h] with t ht hm
  have hm' : t ∈ Set.Ioc 0 (exp (-1000)) := ⟨hx.1.trans hm.1,hm.2.trans hy.2⟩
  rw [(ht hm').deriv]
  exact neg_nonpos.mpr (out_nn hp hm'.1 hm'.2 h)

theorem tail_zero (hp : 3 ≤ p) {t : ℝ} (ht : 0 < t) (ht' : t ≤ exp (-1000)) :
    tail p 0 t = 1 := by
  have ha := apos hp (show 100 ≤ H t by linarith [Hbound ht ht']) 0
  simp [tail,d,ha.le]

theorem tail_nn (hp : 3 ≤ p) {t : ℝ} (ht : 0 < t) (ht' : t ≤ exp (-1000)) (h : ℕ) :
    0 ≤ tail p h t :=
  mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (by linarith [(d_bound hp ht ht' h).2])

theorem tail_limit (hp : 3 ≤ p) {t : ℝ} (ht : 0 < t) (ht' : t ≤ exp (-1000)) :
    Tendsto (fun h => tail p h t) atTop (𝓝 0) := by
  have hr : r p t < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by linarith)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hr) (tail_nn hp ht ht')
  exact fun h => mul_le_of_le_one_right (pow_nonneg (exp_pos _).le _)
    (sub_le_self _ (mul_nonneg ht.le (d_bound hp ht ht' h).1))
end Farhi.Paper.Odd
