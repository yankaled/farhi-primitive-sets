import Farhi.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Abel sums of the layers

Grouping an arbitrary finite sample by total prime factor count bounds
its translated generating sum by a geometric series. The same estimate
proves convergence of the generating sum.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Farhi

/-- Every positive level of the total prime factor count is primitive. -/
theorem primitive_layer {A : Set ℕ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ n ∈ A, Ω n = k) : Primitive A := by
  have h₂ (n : ℕ) (hn : n ∈ A) : 2 ≤ n :=
    cardFactors_pos_iff_one_lt.mp ((ha n hn).symm ▸ hk)
  refine ⟨h₂, ?_⟩
  intro m hm n hn hd
  have hm₂ := h₂ m hm
  have hn₂ := h₂ n hn
  obtain ⟨d, rfl⟩ := hd
  have hd₀ : d ≠ 0 := by intro h; rw [h, mul_zero] at hn₂; omega
  have he := ha (m * d) hn
  rw [cardFactors_mul (by omega) hd₀, ha m hm] at he
  have hd₁ := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega : Ω d = 0)).resolve_left hd₀
  rw [hd₁, mul_one]

/-- A bound only on finite samples of a single positive layer. -/
def LayerCeiling (h M : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ S : Finset ℕ, (∀ n ∈ S, Ω n = k) → ∑ n ∈ S, w h n ≤ M

theorem layer_ceiling_of_primitive {h M : ℝ}
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    LayerCeiling h M := by
  intro k hk S hs
  have h := (hM ↑S (primitive_layer hk hs)).2
  unfold F at h
  rwa [Finset.tsum_subtype'] at h

theorem layer_bound_of_ceiling {h M z : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) :
    Summable (fun n : ℕ => if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ∧
    (∑' n : ℕ, if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ≤ M * z / (1 - z) := by
  let g (n : ℕ) := if n = 1 then (0 : ℝ) else z ^ Ω n * w h n
  have hg : 0 ≤ g := by
    intro n
    change 0 ≤ g n
    by_cases hn : 2 ≤ n
    · unfold g
      rw [if_neg (show n ≠ 1 by omega)]
      exact mul_nonneg (pow_nonneg hz.le _) (w_pos hh hn).le
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [g, w]
  have hsum (T : Finset ℕ) :
      (∑ n ∈ T, g n) ≤ M * z / (1 - z) := by
    let S := T.filter fun n => 2 ≤ n
    have hS : (∑ n ∈ S, g n) = ∑ n ∈ T, g n := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' => ?_
      have hn₂ : ¬ 2 ≤ n := fun hn₂ => hn' (Finset.mem_filter.mpr ⟨hn, hn₂⟩)
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [g, w]
    let K (n : ℕ) := Ω n - 1
    have hmap : ∀ n ∈ S, K n ∈ S.image K := fun _ => Finset.mem_image_of_mem K
    rw [← hS, ← Finset.sum_fiberwise_of_maps_to hmap g]
    calc
      _ ≤ ∑ k ∈ S.image K, M * z * z ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        let L := S.filter fun n => K n = k
        have he (n : ℕ) (hn : n ∈ L) : Ω n = k + 1 := by
          obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
          have hn' : 2 ≤ n := (Finset.mem_filter.mp hn).2
          have hpos := cardFactors_pos_iff_one_lt.mpr hn'
          unfold K at he
          omega
        have hp : Primitive ↑L := primitive_layer (Nat.zero_lt_succ k) he
        have hb : (∑ n ∈ L, w h n) ≤ M := hM _ (Nat.zero_lt_succ k) L he
        calc
          _ = z ^ (k + 1) * ∑ n ∈ L, w h n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn2 := hp.1 n hn
            unfold g
            rw [if_neg (show n ≠ 1 by omega), he n hn]
          _ ≤ z ^ (k + 1) * M := mul_le_mul_of_nonneg_left hb (pow_nonneg hz.le _)
          _ = _ := by rw [pow_succ]; ring
      _ = M * z * ∑ k ∈ S.image K, z ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ M * z * ∑' k : ℕ, z ^ k := by
        have hm : 0 ≤ M := by
          simpa using hM 1 Nat.one_pos ∅ (by simp)
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hz.le hz').sum_le_tsum _ fun _ _ => pow_nonneg hz.le _)
          (mul_nonneg hm hz.le)
      _ = _ := by rw [tsum_geometric_of_lt_one hz.le hz', div_eq_mul_inv]
  exact ⟨summable_of_sum_le hg hsum, Real.tsum_le_of_sum_le hg hsum⟩

theorem layer_bound {h M z : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (hz' : z < 1)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Summable (fun n : ℕ => if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ∧
    (∑' n : ℕ, if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ≤ M * z / (1 - z) :=
  layer_bound_of_ceiling hh hz hz' (layer_ceiling_of_primitive hM)

end Farhi
