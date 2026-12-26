import Farhi.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! §§8 and 10. The argument from a one-sided Abel limit to infinitely
many violations, including the polynomial upper bound on the entire tail. -/
noncomputable section
open Real Filter Topology Finset
namespace Farhi.Paper

def abelSum (s : ℕ → ℝ) (z : ℝ) := ∑' k, (s k-1) * z^k

theorem abel_obstruction {s : ℕ → ℝ} (hu : Tendsto (abelSum s) (𝓝[<] 2) atTop) :
    ∀ K : ℕ, ∃ k ≥ K, 1 < s k := by
  intro K
  by_contra! h
  let R := ∑ k ∈ range K, |s k-1| * (2:ℝ)^k
  have hr : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  obtain ⟨z,⟨hz,hz'⟩,hlarge⟩ := (((show ∀ᶠ z : ℝ in 𝓝[<] 2, 0 < z from
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))).and
    (show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin)).and
    (hu.eventually (eventually_gt_atTop R))).exists
  change R < ∑' k, (s k-1) * z^k at hlarge
  by_cases hs : Summable (fun k => (s k-1) * z^k)
  · apply hlarge.not_ge
    apply le_of_tendsto hs.hasSum
    filter_upwards [eventually_ge_atTop (range K)] with S hS
    rw [← sum_sdiff hS]
    have hneg : ∑ i ∈ S \ range K, (s i-1)*z^i ≤ 0 := by
      apply sum_nonpos
      intro i hi
      have hi' := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i hi')) (pow_nonneg hz.le _)
    apply le_trans (add_le_of_nonpos_left hneg)
    exact sum_le_sum fun k _ => mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hz.le hz'.le k)
      (pow_nonneg hz.le _) (abs_nonneg _)
  · rw [tsum_eq_zero_of_not_summable hs] at hlarge
    exact hlarge.not_ge hr

theorem pole_diverges {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun z : ℝ => (2-z)^2*f z) (𝓝[<] 2) (𝓝 c)) :
    Tendsto f (𝓝[<] 2) atTop := by
  apply tendsto_atTop.2
  intro m
  have h0 : Tendsto (fun z : ℝ => (2-z)^2*m) (𝓝[<] 2) (𝓝 0) := by
    simpa using ((((show Tendsto (fun x : ℝ => x) (𝓝[<] 2) (𝓝[<] 2) from tendsto_id).mono_right
      nhdsWithin_le_nhds).const_sub (2:ℝ)).pow 2).mul_const m
  filter_upwards [h0.eventually (gt_mem_nhds (half_pos hc)),
    h.eventually (lt_mem_nhds (half_lt_self hc))] with z hu hv
  exact le_of_mul_le_mul_left (hu.le.trans hv.le)
    (lt_of_le_of_ne (sq_nonneg _) (fun he => by
      change c/2 < (2-z)^2*f z at hv
      rw [← he,zero_mul] at hv
      linarith))
end Farhi.Paper
