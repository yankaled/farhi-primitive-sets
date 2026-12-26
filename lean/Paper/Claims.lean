import Paper.Conclusions
import Paper.Expansion
/-! Check the quantifiers and constants in the remaining manuscript claims.
These propositions have conditional proofs below, with explicit inputs.
No input is assumed globally. -/
noncomputable section
open Real Filter Topology Asymptotics
namespace Farhi.Paper

def Theorem2 : Prop :=
  (∀ᶠ X in atTop, strictTail (W Cstar 0) X) ∧
  (∀ C > Cstar, ∀ N : ℕ, ∃ k ≥ N, 1 < value (W C 0) (layer k))

def WeightedCorollary3 : Prop :=
  ∀ C ≤ Cstar, ∀ᶠ X in atTop, sharpTail (W C 0) X

def Theorem15 : Prop :=
  ∀ D : ℝ, (∃ X : ℕ, strictTail (W Cstar D) X) ↔ D < 4*b

open Layers in
def Theorem14 : Prop :=
  (∀ C : ℝ, (fun k : ℕ => 2^k / P2 * (value (W C 0) (layer k) - 1) -
    ((C-Cstar)/2 * k - 2*b*(log k)^2)) =O[atTop] (fun k : ℕ => log k * log (log k))) ∧
  (fun k : ℕ => 2^k / P2 * (F 0 (layer k)-1) -
    (-b/4*k^2 + b*k*log k +
      (b*(log b+γ-5/4+deriv P 2 / P2)+Xi2/2)*k - b*(log k)^2)) =O[atTop] (fun k : ℕ => log k)

open Layers in
def TransferInput : Prop :=
  ((fun k => normalPlain P2 k - jetPlain (deriv P 2 / P2) k) =O[atTop] logk) ∧
  ∀ C : ℝ, (fun k => normalWeight P2 C k - jetWeight C k) =O[atTop] loglogScale

theorem claim2 (hu : UpperInput 0) (hl : ∀ β > betaStar, AbelInput β) :
    Theorem2 ∧ WeightedCorollary3 := by
  obtain ⟨upper,lower⟩ := main_of_inputs hu hl
  exact ⟨⟨(upper Cstar le_rfl).mono fun _ h => h.1,lower⟩,upper⟩

theorem claim14 (ht : TransferInput) : Theorem14 := by
  obtain ⟨h₀,h₁⟩ := Layers.layers_of_transfer ht.1 ht.2
  exact ⟨h₁,h₀⟩

theorem claim15 (hu : ∀ α : ℝ, 0 < α → α < 2 → UpperInput α)
    (hl : BoundaryInput) : Theorem15 := next_of_inputs hu hl

/-- A violating layer always furnishes a finite witness, even arbitrarily far
out in a tail. This deduction also applies to the boundary obstruction. -/
theorem finite_witness {C D : ℝ} (h : Violations (W C D)) (X : ℕ) :
    ∃ k : ℕ, ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ layer k ∧ Primitive (↑S : Set ℕ) ∧
      Above X (↑S : Set ℕ) ∧ 1 < ∑ n ∈ S, W C D n := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (layers_above X)
  obtain ⟨k,hk,hs⟩ := h (K+1)
  have hp := layer_primitive (show 1 ≤ k by omega)
  have hi : Summable (fun n : layer k => W C D n.val) := W_summable C D hp
  obtain ⟨s,hs'⟩ := (hi.hasSum.eventually (lt_mem_nhds hs)).exists
  let S := s.image (fun n : layer k => n.val)
  have hsub : (↑S : Set ℕ) ⊆ layer k := by
    intro n hn
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hn
    exact m.property
  refine ⟨k,S,hsub,primitive_subset hp hsub,fun n hn => hK k (by omega) n (hsub hn),?_⟩
  unfold S
  rw [Finset.sum_image Subtype.val_injective.injOn]
  exact hs'
end Farhi.Paper
