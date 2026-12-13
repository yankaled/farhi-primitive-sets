import Farhi.Main
import Farhi.Consequences

/-!
# A statement with no project-specific predicates

The notation below expands the prime series, divisibility condition and
translated sum in the theorem itself. The proof is by definitional equality
with the public results in Main.lean.
-/

namespace Farhi

theorem translated_erdos :
    let P : Set ℕ := {p | Nat.Prime p}
    let good : Set ℕ → Prop := fun A =>
      (∀ n ∈ A, 2 ≤ n) ∧ (∀ m ∈ A, ∀ n ∈ A, m ∣ n → m = n)
    let S : ℝ → Set ℕ → ℝ := fun h A =>
      ∑' n : A, 1 / ((n.val : ℝ) * (Real.log n.val + h))
    ∃ t : ℝ, 0.78 < t ∧ t < 0.90 ∧ S t P = 1 ∧
      (∀ u : ℝ, 0 ≤ u → (S u P = 1 ↔ u = t)) ∧
      ∀ h : ℝ, 0 ≤ h →
        (∀ A : Set ℕ, good A →
          Summable (fun n : A => 1 / ((n.val : ℝ) * (Real.log n.val + h)))) ∧
        IsLUB {y : ℝ | ∃ A : Set ℕ, good A ∧ S h A = y} (max (S h P) 1) ∧
        (∀ A : Set ℕ, good A → (S h A = max (S h P) 1 ↔ h ≤ t ∧ A = P)) ∧
        ((∃ A : Set ℕ, good A ∧ S h P < S h A) ↔ t < h) := by
  exact ⟨threshold,threshold_spec.low,threshold_spec.high,threshold_spec.eq,
    fun _ hu => threshold_unique hu, fun _ hh => sharp_erdos_sums hh⟩

end Farhi
