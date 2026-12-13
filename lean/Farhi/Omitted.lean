import Farhi.Loss

/-!
# A quantitative gap for any collection of omitted primes

If a prime `p` is missing, the first possible hit along a path from `p`
occurs at a number at least `2 * p`. Lower the scaling factor at `p`
accordingly. The adjusted factor still decreases along every edge.
-/

noncomputable section
open Finset
namespace Farhi
open Interval

def omission (t h : ℝ) (p : ℕ) : ℝ :=
  (ratio t h p - ratio t h (2*p)) * w t p

theorem omission_pos {h t : ℝ} (hh : 0 ≤ h) (ht : h < t) {p : ℕ} (hp : 2 ≤ p) :
    0 < omission t h p := by
  have hp' := log_pos hp
  have hp₂ := log_pos (show 2 ≤ 2*p by omega)
  have hlog : Real.log p < Real.log (↑(2*p : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < p by omega))
      (by exact_mod_cast (show p < 2*p by omega))
  refine mul_pos (sub_pos.mpr ?_) (w_pos (hh.trans ht.le) hp)
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hlog)]

/-- The losses add over an arbitrary finite subcollection of absent primes. -/
theorem omitted_loss {h t : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n)
    (hh : 0 ≤ h) (ht : h ≤ t)
    {A : Set ℕ} (ha : Primitive A) {Q : Finset ℕ}
    (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ∉ A) :
    F h A + (∑ p ∈ Q, omission t h p) ≤ piSum h := by
  have ht₀ := hh.trans ht
  let R (n : ℕ) := if n ∈ Q then ratio t h (2*n) else ratio t h n
  have hr (n : ℕ) (hn : 2 ≤ n) : 0 < R n := by
    unfold R
    split <;> exact ratio_positive hh ht₀ (by omega)
  have hanti (m n : ℕ) (he : e m n ≠ 0) : R n ≤ R m := by
    obtain ⟨hm, hd, hlt⟩ := flow.support m n he
    have hn : 2 ≤ n := by omega
    have hle : R n ≤ ratio t h n := by
      unfold R
      split
      · exact ratio_decreases hh ht _ _ hn (by omega)
      · exact le_rfl
    refine hle.trans ?_
    unfold R
    split
    · refine ratio_decreases hh ht _ _ (by omega) ?_
      obtain ⟨k,rfl⟩ := hd
      have hk : 2 ≤ k := by
        by_contra! h
        rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> simp [h] at hlt
      rw [Nat.mul_comm 2 m]
      exact Nat.mul_le_mul_left _ hk
    · exact ratio_decreases hh ht _ _ hm hlt.le
  have hcap (n : ℕ) (hn : n ∈ A) : w h n ≤ R n * capacity e (w t) n := by
    have hn₂ := ha.1 n hn
    have hne : n ∉ Q := fun h => (hq n h).2 hn
    rw [show R n = ratio t h n from if_neg hne, ← rescale hh ht₀ hn₂]
    refine mul_le_mul_of_nonneg_left ?_ (ratio_positive hh ht₀ hn₂).le
    unfold capacity
    split
    · exact le_rfl
    · exact (hcomp _ hn₂ (by assumption)).le
  have hprime (p : ℕ) (hp : Nat.Prime p) :
      R p * w t p = w h p - (if p ∈ Q then omission t h p else 0) := by
    unfold R omission
    rw [← rescale hh ht₀ hp.two_le]
    split <;> ring
  have hb (S : Finset ℕ) (hs : (S : Set ℕ) ⊆ A) :
      (∑ n ∈ S, w h n) ≤ piSum h - ∑ p ∈ Q, omission t h p := by
    let D := (down S).filter Nat.Prime
    have hD : ∀ p ∈ D ∪ Q, Nat.Prime p := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).2
      · exact (hq p hp).1
    have hf : (D ∪ Q).filter (fun p => p ∈ Q) = Q := by ext; simp; exact Or.inr
    calc
      _ ≤ ∑ n ∈ S, R n * capacity e (w t) n := Finset.sum_le_sum fun n hn => hcap n (hs hn)
      _ ≤ ∑ p ∈ D, R p * w t p :=
        flow.edge_cut (primitive_subset ha hs) (fun n hn => (hr n hn).le) hanti
      _ ≤ ∑ p ∈ D ∪ Q, R p * w t p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        intro p hp _
        have h₂ := (hD p hp).two_le
        exact mul_nonneg (hr p h₂).le (w_pos ht₀ h₂).le
      _ = ∑ p ∈ D ∪ Q, (w h p - if p ∈ Q then omission t h p else 0) :=
        Finset.sum_congr rfl fun p hp => hprime p (hD p hp)
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf]
        exact sub_le_sub (prime_finite_le hh hD) le_rfl
  exact le_sub_iff_add_le.mp (finite_to_infinite ha (fun _ hn => (w_pos hh hn).le) hb).2

end Farhi
