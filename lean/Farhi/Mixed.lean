import Farhi.RootFlow
import Farhi.Loss

/-!
# Loss for a set mixing primes and composites

Charge the composites at shift 0.78 and the primes at the crossing.
Every edge from an omitted prime to its product with a present prime
makes an additional contribution to the deficit. If the set omits two,
these edges have a uniform lower bound at all present primes.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi

private theorem mixed_sum {t : ℝ} (ht : Root t) {A : Set ℕ} (ha : Primitive A)
    {C : ℕ → ℝ} (hs : Summable (fun n : A => C n.val))
    (hpr : ∀ n : ℕ, n.Prime → C n = w t n)
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬n.Prime → w 0.78 n ≤ C n) :
    F 0.78 (A \ primes) + F t (primes ∩ A) ≤ ∑' n : A, C n.val := by
  let B := A \ primes
  let T := primes ∩ A
  have hba : B ⊆ A := fun _ h => h.1
  have hta : T ⊆ A := fun _ h => h.2
  have hbs : Summable (fun n : B => C n.val) :=
    hs.comp_injective (Set.inclusion_injective hba)
  have hts : Summable (fun n : T => C n.val) :=
    hs.comp_injective (Set.inclusion_injective hta)
  have hd : Disjoint B T :=
    Set.disjoint_left.mpr fun _ h h' => h.2 h'.1
  have hu : B ∪ T = A := by
    ext n
    simp only [B, T, Set.mem_union, Set.mem_diff, Set.mem_inter_iff]
    constructor
    · rintro (h|h)
      · exact h.1
      exact h.2
    intro h
    by_cases hpr : n ∈ primes
    · exact Or.inr ⟨hpr,h⟩
    exact Or.inl ⟨h,hpr⟩
  have he : (∑' n : A, C n.val) = (∑' n : B, C n.val) + ∑' n : T, C n.val := by
    rw [← hu]
    exact Summable.tsum_union_disjoint (f := C) hd hbs hts
  have hc : F 0.78 B ≤ ∑' n : B, C n.val := by
    refine ((ht.sharp (by norm_num : (0:ℝ) ≤ 0.78)).1 B (primitive_subset ha hba)).tsum_le_tsum
      ?_ hbs
    intro n
    have hnp : ¬ n.val.Prime := n.property.2
    exact hcomp n.val (ha.1 _ n.property.1) hnp
  have hprime : F t T = ∑' n : T, C n.val := by
    apply tsum_congr
    intro n
    exact (hpr n.val n.property.1).symm
  rw [he, hprime]
  exact add_le_add_left hc _

theorem mixed_bound {t : ℝ} (ht : Root t) {A : Set ℕ} (ha : Primitive A)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ A) :
    F 0.78 (A \ primes) + F t (primes ∩ A) +
      (∑ q ∈ Q, ∑ p ∈ P, Root.routed t q (q*p)) ≤ 1 := by
  obtain ⟨hs, hb⟩ := loss_cut ht.routed_flow ht.nonneg ha hp hq
  rw [ht.eq] at hb
  have hpr : ∀ n : ℕ, n.Prime → capacity (Root.routed t) (w t) n = w t n :=
    fun n h => if_pos h
  have hcomp : ∀ n : ℕ, 2 ≤ n → ¬n.Prime → w 0.78 n ≤ capacity (Root.routed t) (w t) n := by
    intro n hn hnp
    rw [capacity, if_neg hnp, Root.routed_incoming]
    exact (Kernel.composite n hn hnp).le
  have hs' := mixed_sum ht ha (C := capacity (Root.routed t) (w t)) hs hpr hcomp
  exact (add_le_add_left hs' _).trans hb

theorem mixed_two_out {t : ℝ} (ht : Root t) {A : Set ℕ} (ha : Primitive A)
    (h2 : 2 ∉ A) : F 0.78 (A \ primes) + 1.01 * F t (primes ∩ A) ≤ 1 := by
  let T := primes ∩ A
  have hT : Primitive T := primitive_subset ha (fun _ h => h.2)
  have hs : Tendsto (fun S : Finset T => ∑ p ∈ S, w t p.val) atTop (𝓝 (F t T)) :=
    ((ht.sharp ht.nonneg).1 T hT).hasSum
  have hb : F 0.78 (A \ primes) + F t T + 0.01 * F t T ≤ 1 := by
    apply le_of_tendsto ((hs.const_mul 0.01).const_add _)
    refine Eventually.of_forall fun S => ?_
    let P := S.image (fun p => p.val)
    have hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A := by
      intro p h
      obtain ⟨q, _, rfl⟩ := mem_image.mp h
      exact q.property
    have hq : ∀ q ∈ ({2} : Finset ℕ), Nat.Prime q ∧ q ∉ A := by
      intro q h
      rw [mem_singleton.mp h]
      exact ⟨Nat.prime_two, h2⟩
    have h := mixed_bound ht ha hp hq
    rw [sum_singleton] at h
    apply le_trans _ h
    refine add_le_add_right ?_ _
    rw [← sum_image (f := w t) (g := fun p : T => p.val) Subtype.val_injective.injOn,
      Finset.mul_sum]
    refine sum_le_sum fun p hp' => ?_
    obtain ⟨hprime, hpa⟩ := hp p hp'
    have hne : p ≠ 2 := fun he => h2 (he ▸ hpa)
    have := hprime.two_le
    exact ht.routed_from_two hprime (by omega)
  change F 0.78 (A \ primes) + 1.01 * F t T ≤ 1
  linarith only [hb]

end Farhi
