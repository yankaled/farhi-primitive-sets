import Farhi.TailIntegral
import Farhi.Cancellation

/-!
# The finite cut with the root included

Include the root and the divisors of all members of the antichain.
For each prime, division maps incoming edges injectively into outgoing
edges from the nonterminal vertices. The internal arrivals cancel.
-/

noncomputable section
open Finset
namespace Farhi.Tails

variable {B D : ℕ → ℝ → ℝ} {Q S : Finset ℕ} {m n p : ℕ}

def closure (S : Finset ℕ) := insert 1 (down S)

theorem closure_pos (hn : n ∈ closure S) : 0 < n := by
  rcases mem_insert.mp hn with rfl | h
  · decide
  have := (mem_down.mp h).1
  omega

theorem subset_closure (ha : Primitive (S : Set ℕ)) : S ⊆ closure S :=
  fun n hn => mem_insert_of_mem (mem_down.mpr ⟨ha.1 n hn, n, hn, le_rfl, dvd_rfl⟩)

theorem parent_mem (ha : Primitive (S : Set ℕ)) (hn : n ∈ closure S)
    (hp : p ∈ n.primeFactors) : n / p ∈ closure S \ S := by
  obtain ⟨hpr, hd, hn'⟩ := Nat.mem_primeFactors.mp hp
  rcases mem_insert.mp hn with rfl | h
  · exact (hpr.not_dvd_one hd).elim
  obtain ⟨hn2, a, ha', hle, hna⟩ := mem_down.mp h
  have hpos : 0 < n := by omega
  obtain ⟨hm, hmn, _⟩ := Kernel.cofactor hpos hd
  have hma := hmn.trans hna
  have hlt := (Nat.div_lt_self hpos hpr.one_lt).trans_le hle
  refine mem_sdiff.mpr ⟨?_, fun hmem => hlt.ne (ha.2 _ hmem a ha' hma)⟩
  by_cases h1 : n / p = 1
  · exact mem_insert.mpr (.inl h1)
  exact mem_insert_of_mem (mem_down.mpr ⟨by omega, a, ha', hlt.le, hma⟩)

theorem incoming_by_direction (h : Tails B D) (hQ : valid Q) (ha : Primitive (S : Set ℕ))
    (hp : p.Prime) :
    (∑ n ∈ closure S with p ∈ n.primeFactors, cost B D Q (n / p) p) ≤
      ∑ m ∈ closure S \ S, cost B D Q m p := by
  let T := (closure S).filter (fun n => p ∈ n.primeFactors)
  let P := T.image (fun n => n / p)
  have hsub : P ⊆ closure S \ S := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact parent_mem ha (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have he : (∑ m ∈ P, cost B D Q m p) = ∑ n ∈ T, cost B D Q (n / p) p := by
    apply sum_image
    intro a ha b hb hab
    have hda := (Nat.mem_primeFactors.mp (mem_filter.mp ha).2).2.1
    have hdb := (Nat.mem_primeFactors.mp (mem_filter.mp hb).2).2.1
    have h' := congrArg (fun z => z * p) hab
    simpa only [Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] using h'
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cost_nonneg h hQ _ hp)

theorem arrival_cut (h : Tails B D) (hQ : valid Q) (ha : Primitive (S : Set ℕ))
    (hfull : ∀ n ∈ closure S, n.primeFactors ⊆ insert 2 Q) :
    ∑ n ∈ S, arrival B D Q n ≤ 1 := by
  have hcol : (∑ n ∈ closure S, arrival B D Q n) ≤
      ∑ m ∈ closure S \ S, ∑ p ∈ insert 2 Q, cost B D Q m p := by
    rw [sum_comm (s := closure S \ S)]
    apply le_trans _ (sum_le_sum (fun p hp => incoming_by_direction h hQ ha (hQ.all_primes p hp)))
    simp_rw [sum_filter]
    rw [sum_comm (s := insert 2 Q)]
    apply le_of_eq
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_filter, filter_primes (hfull n hn)]
    rfl
  have hrow : (∑ m ∈ closure S \ S, ∑ p ∈ insert 2 Q, cost B D Q m p) ≤
      ∑ m ∈ closure S \ S, (arrival B D Q m + (if m = 1 then 1 else 0)) :=
    sum_le_sum fun m hm => outgoing h hQ (closure_pos (mem_sdiff.mp hm).1)
      (hfull _ (mem_sdiff.mp hm).1)
  have hr : 1 ∈ closure S \ S := by
    refine mem_sdiff.mpr ⟨mem_insert_self _ _, fun he => ?_⟩
    exact (by decide : ¬2 ≤ 1) (ha.1 1 he)
  rw [sum_add_distrib, sum_ite_eq', if_pos hr] at hrow
  rw [← sum_sdiff (subset_closure ha)] at hcol
  exact le_of_add_le_add_left (hcol.trans hrow)

end Farhi.Tails
