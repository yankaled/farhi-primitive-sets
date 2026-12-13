import Farhi.Edge

/-! A weighted cut inequality. Only finitely many vertices and edges are used.
There is no probability space or assumption of summability of the edge array. -/
noncomputable section
open Finset
namespace Farhi

/-- All divisors ≥ 2 of a finite set. -/
def down (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => (Icc 2 a).filter fun d => d ∣ a

theorem mem_down {A : Finset ℕ} {n : ℕ} : n ∈ down A ↔
    2 ≤ n ∧ ∃ a ∈ A, n ≤ a ∧ n ∣ a := by
  simp only [down, mem_biUnion, mem_filter, mem_Icc]
  constructor
  · rintro ⟨a, ha, ⟨hn, hna⟩, hd⟩
    exact ⟨hn, a, ha, hna, hd⟩
  · rintro ⟨hn, a, ha, hna, hd⟩
    exact ⟨a, ha, ⟨hn, hna⟩, hd⟩

def capacity (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n.Prime then r n else incoming e n

namespace Flow
variable {e : ℕ → ℕ → ℝ} {r : ℕ → ℝ}

theorem out_le (hf : Flow e r) {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) :
    ∑ n ∈ S, e m n ≤ capacity e r m := by
  unfold capacity
  split
  · exact hf.prime m ‹_› S
  · exact hf.comp m hm ‹_› S

/-- Every predecessor of a divisor belongs to the same finite closure
and cannot belong to the primitive set. -/
theorem predecessor (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {m n : ℕ} (hn : n ∈ down A) (he : e m n ≠ 0) : m ∈ down A \ A := by
  obtain ⟨hm, hd, hmn⟩ := hf.support m n he
  obtain ⟨_, a, ha', hna, hd'⟩ := mem_down.mp hn
  have hma := hd.trans hd'
  exact mem_sdiff.mpr ⟨mem_down.mpr ⟨hm, a, ha', hmn.le.trans hna, hma⟩,
    fun h => (hmn.trans_le hna).ne (ha.2 m h a ha' hma)⟩

theorem incoming_le (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {n : ℕ} (hn : n ∈ down A) :
    incoming e n ≤ ∑ m ∈ down A \ A, e m n := by
  let S := (Icc 2 n).filter fun m => e m n ≠ 0
  have hs : S ⊆ down A \ A := fun _ hm => hf.predecessor ha hn (mem_filter.mp hm).2
  have heq : ∑ m ∈ S, e m n = incoming e n := by
    apply sum_subset (filter_subset _ _)
    exact fun m hm h => by_contra fun hne => h (mem_filter.mpr ⟨hm, hne⟩)
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hf.nonneg m n)

/-- The weighted mass of an antichain is at most the cost of its prime divisors. -/
theorem edge_cut (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {R : ℕ → ℝ} (hR : ∀ n, 2 ≤ n → 0 ≤ R n)
    (hanti : ∀ m n, e m n ≠ 0 → R n ≤ R m) :
    ∑ n ∈ A, R n * capacity e r n ≤
      ∑ p ∈ (down A).filter Nat.Prime, R p * r p := by
  let D := down A
  have hsub : A ⊆ D := fun n hn => mem_down.mpr ⟨ha.1 n hn, n, hn, le_rfl, dvd_rfl⟩
  have hcol : ∀ n ∈ D, R n * capacity e r n ≤
      (if n.Prime then R n * r n else 0) + ∑ m ∈ D \ A, R m * e m n := by
    intro n hn
    by_cases hp : n.Prime
    · simp only [capacity, if_pos hp, le_add_iff_nonneg_right]
      exact sum_nonneg fun m hm => mul_nonneg
        (hR _ (mem_down.mp (mem_sdiff.mp hm).1).1) (hf.nonneg m n)
    · simp only [capacity, if_neg hp, zero_add]
      refine (mul_le_mul_of_nonneg_left (hf.incoming_le ha hn)
        (hR n (mem_down.mp hn).1)).trans ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun m _ => ?_
      by_cases he : e m n = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (hanti m n he) (hf.nonneg m n)
  have hrow : ∑ m ∈ D \ A, ∑ n ∈ D, R m * e m n ≤
      ∑ m ∈ D \ A, R m * capacity e r m := by
    refine sum_le_sum fun m hm => ?_
    have hm2 := (mem_down.mp (mem_sdiff.mp hm).1).1
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.out_le hm2 D) (hR m hm2)
  have h := sum_le_sum hcol
  rw [sum_add_distrib, ← sum_filter, sum_comm (s := D) (t := D \ A),
    ← sum_sdiff hsub] at h
  exact le_of_add_le_add_left (h.trans ((add_le_add_right hrow _).trans_eq (add_comm _ _)))

theorem cut (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {R : ℕ → ℝ} (hR : ∀ n, 2 ≤ n → 0 ≤ R n)
    (hanti : ∀ m n, 2 ≤ m → m ≤ n → R n ≤ R m) :
    ∑ n ∈ A, R n * capacity e r n ≤
      ∑ p ∈ (down A).filter Nat.Prime, R p * r p := by
  exact hf.edge_cut ha hR (fun m n he =>
    hanti m n (hf.support m n he).1 (hf.support m n he).2.2.le)

end Flow
end Farhi
