import Farhi.Distance
import Farhi.Rough
import Farhi.Omitted

/-! A positive stability constant strictly below the prime crossing. -/
noncomputable section
namespace Farhi
open Finset

/-- Number of the form K(h) in the manuscript. -/
def stability (h : ℝ) := sInf (stabilityValues h)

theorem positive_on_initial {f : ℕ → ℝ} {P : ℕ → Prop}
    (hf : ∀ n, P n → 0 < f n) (Y : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n < Y, P n → δ ≤ f n := by
  induction Y with
  | zero => exact ⟨1, one_pos, fun n hn => by omega⟩
  | succ Y ih =>
    obtain ⟨δ,hδ,hb⟩ := ih
    by_cases hy : P Y
    · refine ⟨min δ (f Y), lt_min hδ (hf Y hy), ?_⟩
      intro n hn hpn
      rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with he|hlt
      · rw [he]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb n hlt hpn)
    refine ⟨δ,hδ,fun n hn hp => hb n ?_ hp⟩
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hn) (fun he => hy (he ▸ hp))

section
variable {t h u : ℝ} {A : Set ℕ}

theorem prime_positive (ht : Root t) (hh : 0 ≤ h) : 0 < piSum h :=
  weight_pos ht hh primes_primitive ⟨2, Nat.prime_two⟩

theorem weights_decrease (ht : Root t) (hh : 0 ≤ h) (hu : h ≤ u) (ha : Primitive A) :
    F u A ≤ F h A :=
  ((ht.sharp (hh.trans hu)).1 A ha).tsum_le_tsum
    (fun n => w_anti hh hu (ha.1 n n.property)) ((ht.sharp hh).1 A ha)

theorem weights_decrease_strict (ht : Root t) (hh : 0 ≤ h) (hu : h < u)
    (ha : Primitive A) (hne : A.Nonempty) : F u A < F h A := by
  obtain ⟨a, ha'⟩ := hne
  exact ((ht.sharp (hh.trans hu.le)).1 A ha).tsum_lt_tsum (i := ⟨a,ha'⟩)
    (fun n => w_anti hh hu.le (ha.1 n n.property))
    (w_strictAnti hh hu (ha.1 a ha')) ((ht.sharp hh).1 A ha)

theorem pi_ge_one (ht : Root t) (hh : 0 ≤ h) (hle : h ≤ t) : 1 ≤ piSum h :=
  ht.eq.symm.le.trans (prime_strict.antitoneOn hh ht.nonneg hle)

theorem weight_le_pi (ht : Root t) (hh : 0 ≤ h) (hle : h ≤ t) (ha : Primitive A) :
    F h A ≤ piSum h := by
  have hub := (ht.sharp hh).2.1.1 (show F h A ∈ values h from ⟨A,ha,rfl⟩)
  rwa [max_eq_left (pi_ge_one ht hh hle)] at hub

theorem stability_nonempty (h : ℝ) : (stabilityValues h).Nonempty := by
  have he : Primitive ∅ := by simp [Primitive]
  have hn : (∅ : Set ℕ) ≠ primes := by
    intro heq
    have h2 : 2 ∈ primes := Nat.prime_two
    rw [← heq] at h2
    contradiction
  exact ⟨_, ∅, he, hn, rfl⟩

/-- A missing small prime gives a fixed additive loss. If all missing primes
are large, the two-step bound gives a fixed relative loss. -/
theorem positive_stability (ht : Root t) (hh : 0 ≤ h) (hlt : h < t) :
    0 < stability h := by
  obtain ⟨Y, hY⟩ := large_missing ht
  obtain ⟨δ, hδ, hb⟩ := positive_on_initial (f := omission t h) (P := fun p => 2 ≤ p)
    (fun _ hp => omission_pos hh hlt hp) Y
  have hp := prime_positive ht hh
  refine lt_of_lt_of_le (show 0 < min (δ / (2*piSum h)) 0.002 by positivity)
    (le_csInf (stability_nonempty h) ?_)
  rintro _ ⟨A,ha,hne,rfl⟩
  have hd := dist_pos ht hh ha hne
  by_cases hbig : ∀ p ∈ primes \ A, Y ≤ p
  · apply le_trans (min_le_right _ _)
    rw [le_div_iff₀ hd, dist_split ht hh ha, gap_split ht hh ha]
    have hu := (hY A ha hbig h hh).trans (mul_le_mul_of_nonneg_left
      (weights_decrease ht hh hlt.le (below_primes A)) (by norm_num))
    linarith only [hu, weight_nonneg hh (below_primes A)]
  · push Not at hbig
    obtain ⟨p,hpm,hpY⟩ := hbig
    have hq : ∀ q ∈ ({p} : Finset ℕ), Nat.Prime q ∧ q ∉ A := by
      intro q hq
      rw [mem_singleton.mp hq]
      exact hpm
    have he := omitted_loss ht.routed_flow ht.routed_composite hh hlt.le ha hq
    rw [sum_singleton] at he
    have hδ' := hb p hpY (primes_primitive.1 _ hpm.1)
    have hd' : distanceSum h A ≤ 2*piSum h := by
      rw [dist_split ht hh ha]
      linarith only [weight_le_pi ht hh hlt.le (below_primes A),
        weight_le_pi ht hh hlt.le (comps_prim ha)]
    refine le_trans (min_le_left _ _) (le_trans (b := δ / distanceSum h A) ?_ ?_)
    · exact div_le_div_of_nonneg_left hδ.le hd hd'
    · exact div_le_div_of_nonneg_right (by linarith only [he,hδ']) hd.le

end
end Farhi
