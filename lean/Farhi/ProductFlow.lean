import Farhi.FlowCalculus

/-!
# The product flow on the divisibility order

Take the cutoff to infinity for a fixed finite set of outgoing
directions. The resulting inequality at the root supplies total
budget at most one. At non-root vertices, express the same inequality
in terms of destinations instead of prime multipliers.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Kernel

variable {m n p : ℕ}

theorem eventually_dirs {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ᶠ N in atTop, S ⊆ dirs N := by
  filter_upwards [eventually_ge_atTop (S.sup id)] with N hN
  intro p hp
  exact mem_dirs.mpr ⟨hS p hp, (Finset.le_sup (f := id) hp).trans hN⟩

theorem outgoing_bound (hn : 0 < n) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, cost Z n p ≤
      (if n = 1 then 1 else 0) + ∑ p ∈ n.primeFactors, cost Z (n / p) p := by
  have ho := tendsto_finset_sum
    (f := fun p N => cost (normFactor (dirs N)) n p) (a := fun p => cost Z n p)
    S (fun p hp => cost_limit hn (hS p hp))
  have hi := tendsto_finset_sum
    (f := fun p N => cost (normFactor (dirs N)) (n / p) p)
    (a := fun p => cost Z (n / p) p) n.primeFactors
    (fun p hp => cost_limit (cofactor hn (Nat.mem_primeFactors.mp hp).2.1).1
      (Nat.mem_primeFactors.mp hp).1)
  apply le_of_tendsto_of_tendsto ho (hi.const_add _)
  have hfac : ∀ p ∈ n.primeFactors, Nat.Prime p :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  filter_upwards [eventually_dirs hfac, eventually_dirs hS] with N h1 h2
  exact finite_bound (dirs_prime N) hn h1 h2

/-- The finite prime budgets have total mass at most one. -/
theorem root (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) : ∑ p ∈ Q, r p ≤ 1 := by
  simpa [r] using outgoing_bound (n := 1) (by decide) hQ

theorem E_nonneg (m n : ℕ) : 0 ≤ E m n := by
  unfold E
  split
  · next h => exact cost_nonneg (by omega) h.2.2
  exact le_rfl

theorem E_support (m n : ℕ) (h : E m n ≠ 0) : 2 ≤ m ∧ m ∣ n ∧ m < n := by
  unfold E at h
  split at h
  · next hn =>
    have h2 := hn.2.2.two_le
    have he := Nat.div_mul_cancel hn.2.1
    have hle := Nat.mul_le_mul_right m h2
    omega
  exact (h rfl).elim

/-- Reindex a finite row by the prime multipliers that occur. -/
theorem destinations_bound (hm : 2 ≤ m) (S : Finset ℕ) :
    ∑ n ∈ S, E m n ≤ ∑ p ∈ m.primeFactors, cost Z (m / p) p := by
  let T := S.filter (fun n => 2 ≤ m ∧ m ∣ n ∧ (n / m).Prime)
  let Q := T.image (fun n => n / m)
  have hQ : ∀ p ∈ Q, Nat.Prime p := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hn).2.2.2
  have he : (∑ n ∈ S, E m n) = ∑ p ∈ Q, cost Z m p := by
    unfold E Q
    rw [← sum_filter, sum_image]
    intro a ha b hb h
    change a / m = b / m at h
    have he := congrArg (fun x => x * m) h
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2.2.1,
      Nat.div_mul_cancel (mem_filter.mp hb).2.2.1] using he
  rw [he]
  simpa [show m ≠ 1 by omega] using outgoing_bound (n := m) (by omega) hQ

/-- The integral kernel defines a nonnegative, conservative flow. -/
theorem flow : Flow E r := by
  refine ⟨E_nonneg, E_support, ?_, ?_⟩
  · intro p hp S
    simpa [hp.primeFactors, Nat.div_self hp.pos, r] using destinations_bound hp.two_le S
  · intro n hn hc S
    rw [incoming_eq hn hc]
    exact destinations_bound hn S

end Farhi.Kernel
