import Farhi.Basic
noncomputable section
open Finset
namespace Farhi

def incoming (e : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, e m n

structure Flow (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) : Prop where
  nonneg : ∀ m n, 0 ≤ e m n
  support : ∀ m n, e m n ≠ 0 → 2 ≤ m ∧ m ∣ n ∧ m < n
  prime : ∀ p : ℕ, p.Prime → ∀ S : Finset ℕ, ∑ n ∈ S, e p n ≤ r p
  comp : ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → ∀ S : Finset ℕ, ∑ n ∈ S, e m n ≤ incoming e m

end Farhi
