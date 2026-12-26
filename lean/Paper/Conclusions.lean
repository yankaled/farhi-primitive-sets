import Paper.Endpoint
import Paper.Boundary

/-! Conditional reductions for the sharp thresholds. Each unresolved analytic
input is a proposition, never an axiom or an admitted proof. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper

/-- §§7–8. The real-axis part of Lemma (abel) and the necessary Laplace
asymptotic. No complex continuation assumed in the deduction. -/
def AbelInput (β : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    Tendsto (fun n => normalized (test r β 0 0) n -
      2*b*(Y n-log (Y n))) atTop (𝓝 (β-shift)) ∧
    Tendsto (fun z : ℝ => (2-z)^2 * abelSum (sequence (test r β 0 0)) z)
      (𝓝[<] 2) (𝓝 (2*P2*(β-betaStar)))

/-- §10. The modified test has a finer comparison at the excluded endpoint. -/
def BoundaryInput : Prop :=
  ∃ r K : ℝ, 0 < r ∧ r < 1 ∧ shift < K ∧
    Tendsto (fun n => Y n * (normalized (test r betaStar (4*b) K) n -
       coeff Cstar (4*b) n)) atTop (𝓝 (shift-K)) ∧
    Remainders r K

/-- Theorem (thm:main) and its full weighted supremum corollary. -/
theorem main_of_inputs (hu : UpperInput 0) (hl : ∀ β > betaStar, AbelInput β) :
    (∀ C ≤ Cstar, ∀ᶠ X in atTop, sharpTail (W C 0) X) ∧
    (∀ C > Cstar, ∀ K : ℕ, ∃ k ≥ K, 1 < value (W C 0) (layer k)) := by
  constructor
  · exact fun _ hc => upper_reduction le_rfl (by norm_num) hu hc (by simp)
  · intro C hc
    obtain ⟨β,hb,ht⟩ := exists_between (show betaStar < C + shift by rw [constants] at hc; linarith)
    obtain ⟨r,_,_,lap,pole⟩ := hl β hb
    exact supercritical euler_two.2 hb ht lap pole

/-- The strict inequality, including exclusion at equality D=4 log 2. -/
theorem next_of_inputs (hu : ∀ α : ℝ, 0 < α → α < 2 → UpperInput α) (hl : BoundaryInput)
    (D : ℝ) : (∃ X : ℕ, strictTail (W Cstar D) X) ↔ D < 4*b := by
  have hb := b_pos
  constructor
  · intro ha
    by_contra! hd
    obtain ⟨r,K,_,_,hk,lap,pole⟩ := hl
    exact rules_out _ (boundary_failure hd hk lap (last_cancellation pole)) ha
  · intro hd
    have hx : max 0 (D/(2*b)) < 2 := max_lt (by norm_num)
      ((div_lt_iff₀ (by positivity : 0 < 2*b)).mpr (by linarith))
    obtain ⟨α,ha,ha'⟩ := exists_between hx
    obtain ⟨h0,h1⟩ := max_lt_iff.mp ha
    have he : D ≤ 2*b*α := by linarith [(div_lt_iff₀ (by positivity : 0 < 2*b)).mp h1]
    obtain ⟨X,hX⟩ := (upper_reduction h0.le ha'.le (hu α h0 ha') le_rfl he).exists
    exact ⟨X,hX.1⟩
end Farhi.Paper
