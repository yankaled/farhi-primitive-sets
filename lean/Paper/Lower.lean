import Paper.Weights
import Paper.Abel
import Paper.OddLaw

/-! §§8,10. A common Laplace test separates the constant and next-term
obstructions. Its summed asymptotics remain separate hypotheses. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Farhi.Paper

/-- U_beta/n for d=K=0 and the modified U/n for beta=betaStar,d=4b. -/
def test (r β d K : ℝ) (n : ℕ) : ℝ :=
  (∫ t in Set.Ioo 0 r, exp (-L n*t) *
    (1 + t*(2*b*(Odd.H t - log (Odd.H t)) + β + (d*log (Odd.H t)-K)/Odd.H t))) / n

def sequence (u : ℕ → ℝ) (k : ℕ) := value u (layer k)
def Violations (f : ℕ → ℝ) := ∀ N : ℕ, ∃ k ≥ N, 1 < value f (layer k)
def normalized (u : ℕ → ℝ) (n : ℕ) := (u n - 1/(n * L n)) * (n * L n ^ 2)

theorem norm_W (C D : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    normalized (W C D) n = coeff C D n := by
  have h : 0 < n := by omega
  have hl : 0 < L n := Farhi.log_pos hn
  unfold normalized W
  rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]

theorem norm_lt {u v : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (h : normalized u n < normalized v n) :
    u n < v n := by
  have hn' : 0 < n := by omega
  unfold normalized at h
  exact (sub_lt_sub_iff_right _).mp (lt_of_mul_lt_mul_right h (by positivity))

theorem transfer_violations {C D : ℝ} {u : ℕ → ℝ}
    (le : ∀ᶠ n in atTop, u n ≤ W C D n)
    (hu : Tendsto (abelSum (sequence u)) (𝓝[<] 2) atTop) : Violations (W C D) := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 le
  obtain ⟨K,hK⟩ := eventually_atTop.1 (layers_above X)
  intro N
  obtain ⟨k,hk,hval⟩ := abel_obstruction hu (max (max K N) 1)
  have ha := layer_primitive (show 0 < k by omega)
  have hs : converges u (layer k) := by
    by_contra ht
    change 1 < ∑' n : layer k, u n.val at hval
    rw [tsum_eq_zero_of_not_summable ht] at hval
    norm_num at hval
  refine ⟨k,by omega,hval.trans_le ?_⟩
  exact Summable.tsum_le_tsum (fun n => hX n (hK k (by omega) n n.property))
    hs (W_summable C D ha)

/-- The main Laplace expansion is needed only up to o(1) in the bracket
for the obstruction at C>C*. -/
theorem supercritical {C β r P : ℝ} (hP : 0 < P) (hb : betaStar < β) (hc : β < C + shift)
    (lap : Tendsto (fun n => normalized (test r β 0 0) n -
      2*b*(Y n-log (Y n))) atTop (𝓝 (β-shift)))
    (pole : Tendsto (fun z : ℝ => (2-z)^2 * abelSum (sequence (test r β 0 0)) z)
      (𝓝[<] 2) (𝓝 (2*P*(β-betaStar)))) : Violations (W C 0) := by
  refine transfer_violations ?_ (pole_diverges (by have := sub_pos.mpr hb; positivity) pole)
  filter_upwards [lap.eventually (gt_mem_nhds (by linarith : β-shift < C)),eventually_ge_atTop 2]
    with n hn h2
  apply le_of_lt
  apply norm_lt h2
  rw [norm_W _ _ _ h2]
  simp only [coeff,zero_mul,add_zero]
  exact (sub_lt_iff_lt_add'.mp hn)

/-- In §10 the leading terms cancel at equality. The sign after multiplying
by Y is fixed by K > 2b(1-γ). Larger D follow by eventual monotonicity. -/
theorem boundary_failure {D K r : ℝ} (hD : 4*b ≤ D) (hK : shift < K)
    (lap : Tendsto (fun n => Y n * (normalized (test r betaStar (4*b) K) n -
       coeff Cstar (4*b) n)) atTop (𝓝 (shift-K)))
    (pole : Tendsto (abelSum (sequence (test r betaStar (4*b) K))) (𝓝[<] 2) atTop) :
    Violations (W Cstar D) := by
  refine transfer_violations ?_ pole
  filter_upwards [lap.eventually (gt_mem_nhds (sub_neg.mpr hK)),eventually_ge_atTop 2,
    Y_top.eventually (eventually_ge_atTop 1)] with n hn h2 hy
  apply le_of_lt
  apply norm_lt h2
  rw [norm_W _ _ _ h2]
  have hneg : normalized (test r betaStar (4*b) K) n - coeff Cstar (4*b) n < 0 :=
    neg_of_mul_neg_right hn (by linarith : 0 ≤ Y n)
  apply (sub_neg.mp hneg).trans_le
  unfold coeff
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hD
    (div_nonneg (Real.log_nonneg hy) (by linarith)))

theorem rules_out (f : ℕ → ℝ) (h : Violations f) : ¬∃ X, strictTail f X := by
  rintro ⟨X,hX⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (layers_above X)
  obtain ⟨k,hk,he⟩ := h (K+1)
  exact he.not_ge (hX _ (layer_primitive (by omega)) (hK k (by omega))).2.le
end Farhi.Paper
