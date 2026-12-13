import Farhi.Main
import Farhi.Distance
import Farhi.Rough

/-! Consequences stated with the quantifiers on the homogeneous layers. -/
noncomputable section
open scoped ArithmeticFunction.Omega
namespace Farhi

/-- Farhi's proposed homogeneous maximizers all fail above the crossing.
Indeed, one can improve on any primitive set in this regime. -/
theorem farhi_conjecture_fails {h : ℝ} (hh : threshold < h) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Set ℕ, Primitive A ∧ F h (layer k) < F h A :=
  no_maximizer hh (layer_primitive hk)

/-- Above the crossing we may beat the primes with arbitrarily high layers. -/
theorem layers_beat_primes {h : ℝ} (hh : threshold < h) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ piSum h < F h (layer k) :=
  high_layer_beats threshold_spec hh K

/-- For sets consisting only of composites the upper bound 1 already holds
strictly starting at 0.78. -/
theorem composite_bound {h : ℝ} (hh : 0.78 ≤ h) {A : Set ℕ}
    (ha : Primitive A) (hc : ∀ n ∈ A, ¬Nat.Prime n) : F h A < 1 := by
  let f := Root.routed threshold
  let W := fun n : ℕ => capacity f (w threshold) n
  have hm := threshold_spec
  have hu := threshold_spec.routed_flow
  have hw (n : ℕ) (hn : n ∈ A) : w h n < W n := by
    have hnc := hc n hn
    have he : W n = incoming Kernel.E n := by
      simp only [W,capacity,if_neg hnc,f,Root.routed_incoming]
    rw [he]
    exact (w_anti (by norm_num) hh (ha.1 n hn)).trans_lt (Kernel.composite n (ha.1 n hn) hnc)
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, W n ≤ 1 := by
    intro S hS
    have hc' := hu.cut (primitive_subset ha hS) (R := fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
    simp only [one_mul] at hc'
    exact hc'.trans ((prime_finite_le hm.nonneg (fun _ hp => (Finset.mem_filter.mp hp).2)).trans_eq hm.eq)
  obtain ⟨hs,he⟩ := finite_to_infinite ha (fun n _ => Loss.cap_nonneg hu n) hb
  rcases A.eq_empty_or_nonempty with rfl|⟨n,hn⟩
  · simp [F]
  have hh' : 0 ≤ h := by linarith
  exact (((hm.sharp hh').1 A ha).tsum_lt_tsum (g := fun m : A => W m.val) (i := (⟨n,hn⟩ : A))
    (fun m : A => (hw m m.property).le) (hw n hn) hs).trans_le he

/-- Exact supremum, with nonattainment, after deleting any positive number
of starting layers. -/
theorem above_layers {h : ℝ} (hh : 0.78 ≤ h) (j : ℕ) (hj : 2 ≤ j) :
    (∀ A : Set ℕ, Primitive A → (∀ n ∈ A, j ≤ Ω n) → F h A < 1) ∧
      IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ (∀ n ∈ A, j ≤ Ω n) ∧ F h A = y} 1 := by
  have hu (A : Set ℕ) (ha : Primitive A) (hc : ∀ n ∈ A, j ≤ Ω n) : F h A < 1 := by
    refine composite_bound hh ha (fun n hn hp => ?_)
    have h := hc n hn
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at h
    omega
  refine ⟨hu, ⟨?_,?_⟩⟩
  · rintro _ ⟨A,ha,hc,rfl⟩
    exact (hu A ha hc).le
  intro c hc
  by_contra! he
  obtain ⟨k,hk,hgt⟩ := high_layer threshold_spec (by linarith : 0 ≤ h) he j
  exact hgt.not_ge (hc ⟨layer k,layer_primitive (by omega),fun _ hn => hk.le.trans_eq
    (show Ω _ = k from hn).symm,rfl⟩)

end Farhi
