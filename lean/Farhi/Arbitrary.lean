import Farhi.Cubic

/-! Turn the explicit cubic certificate into a cutoff on the integers. -/

noncomputable section
namespace Farhi

theorem cubic_exceeds (C : ℝ) (hC : 0 ≤ C) : C < 49*(C+20)^3 := by
  have h : 0 ≤ C^2 * C := by positivity
  linarith only [h, sq_nonneg C, hC]

/-- For any fixed shift `-C`, a single weight strictly dominates all
sufficiently large summands and has mass at most one on every finite
primitive set. -/
theorem arbitrary_certificate (C : ℝ) (hC : 0 ≤ C) :
    ∃ X : ℕ, (∀ n : ℕ, X ≤ n → C < Real.log n) ∧
    ∃ v : ℕ → ℝ, (∀ S : Finset ℕ, Primitive ↑S → ∑ n ∈ S, v n ≤ 1) ∧
      ∀ n : ℕ, X ≤ n → w (-C) n < v n := by
  obtain ⟨v,hv,hw⟩ := cubic_certificate C hC
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (49*(C+20)^3))
  have hlarge (n : ℕ) (hn : N ≤ n) : 49*(C+20)^3 < Real.log n := by
    have he := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).mpr he
  exact ⟨N, fun n hn => (cubic_exceeds C hC).trans (hlarge n hn), v, hv,
    fun n hn => hw n (hlarge n hn).le⟩

end Farhi
