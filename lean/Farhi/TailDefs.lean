import Farhi.Laplace

/-! Assumptions on the tails at the prime two. -/

noncomputable section
open Filter Topology MeasureTheory
namespace Farhi

/-- `2⁻ᵉ B e t` is the prescribed tail at exponent `e`.
The function `D e` is the negative derivative of `B e`. -/
structure Tails (B D : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t : ℝ, B 0 t = 1
  dzero : ∀ t : ℝ, D 0 t = 0
  at_zero : ∀ e : ℕ, B e 0 = 1
  nonneg : ∀ e : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ B e t
  le_one : ∀ e : ℕ, ∀ t : ℝ, 0 ≤ t → B e t ≤ 1
  step : ∀ e : ℕ, ∀ t : ℝ, 0 ≤ t → B (e+1) t ≤ 2 * B e t
  dnonneg : ∀ e : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ D e t
  cont : ∀ e : ℕ, ContinuousOn (B e) (Set.Ici 0)
  deriv : ∀ e : ℕ, ∀ t : ℝ, 0 < t → HasDerivAt (B e) (-D e t) t
  dintegrable : ∀ e : ℕ, IntegrableOn (D e) (Set.Ioi 0)
  limit : ∀ e : ℕ, 0 < e → Tendsto (B e) atTop (𝓝 0)

end Farhi
