import Farhi.Upper

/-! Assemble the equality and nonattainment assertions of Theorem 1. -/
noncomputable section
open Finset
namespace Farhi

/-- A set of actual values, so that `IsLUB` encodes both inequalities for the supremum. -/
def values (h : ℝ) : Set ℝ := {y | ∃ A : Set ℕ, Primitive A ∧ F h A = y}

/-- The three local comparisons for a flow before redistribution.
The first two bound the proposed change on each pair (2,p), (p,2).
The third pays for each composite with strictly positive slack. -/
structure Estimates (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (t : ℝ) : Prop where
  lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2*p) ≤ w t p - r p
  hi : ∀ p : ℕ, p.Prime → 2 < p → w t p - r p ≤ e 2 (2*p)
  comp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n

/-- Statement at a single shift. Convergence is part of the assertion. -/
def Sharp (t h : ℝ) : Prop :=
  (∀ A : Set ℕ, Primitive A → Summable (fun n : A => w h n.val)) ∧
  IsLUB (values h) (max (piSum h) 1) ∧
  (∀ A : Set ℕ, Primitive A → (F h A = max (piSum h) 1 ↔ h ≤ t ∧ A = primes)) ∧
  (BeatsPrimes h ↔ t < h)

/-- Upper bounds, equality cases and the lower bound together. -/
theorem sharp_of_flow {e : ℕ → ℕ → ℝ} {r : ℕ → ℝ}
    {t h : ℝ} (ht : 0 ≤ t) (hc : piSum t = 1)
    (flow : Flow e r) (hr : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, r p ≤ 1)
    (est : Estimates e r t) (hh : 0 ≤ h)
    (lower : ∀ M : ℝ, (∀ A : Set ℕ, Primitive A →
      Summable (fun n : A => w h n.val) ∧ F h A ≤ M) → 1 ≤ M) :
    Sharp t h := by
  have hs := (prime_summable ht).hasSum
  change HasSum _ (piSum t) at hs
  rw [hc] at hs
  obtain ⟨f, hf, he⟩ := transfer flow hr hs est.lo est.hi
  have hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming f n := by
    intro n hn hp
    rw [he]
    exact est.comp n hn hp
  unfold Sharp
  rcases le_or_gt h t with hle | hgt
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_at_or_below hf hcomp hh hle ha
    have hp := prime_strict.antitoneOn hh ht hle
    rw [hc] at hp
    rw [max_eq_left hp]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.1
    · exact fun _ hub => hub (show piSum h ∈ values h from ⟨primes, primes_primitive, rfl⟩)
    · intro A ha
      simp only [hle, true_and, (hu A ha).2.2]
    · constructor
      · rintro ⟨A, ha, hlt⟩
        exact False.elim ((hu A ha).2.1.not_gt hlt)
      · exact fun hlt => False.elim (hle.not_gt hlt)
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_above hf hcomp ht hc hgt ha
    have hp := prime_strict ht hh hgt
    rw [hc] at hp
    rw [max_eq_right hp.le]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.le
    · intro M hub
      exact lower M (fun A ha => ⟨(hu A ha).1, hub ⟨A, ha, rfl⟩⟩)
    · intro A ha
      simp only [(hu A ha).2.ne, not_le.mpr hgt, false_and]
    · refine ⟨fun _ => hgt, fun _ => ?_⟩
      by_contra hn
      exact hp.not_ge (lower (piSum h) (fun A ha =>
        ⟨(hu A ha).1, le_of_not_gt fun hlt => hn ⟨A, ha, hlt⟩⟩))

end Farhi
