import Farhi.Main
import Farhi.Omitted
import Farhi.Tail

/-!
# Pointwise limits of extremizing sequences

Below the crossing a missing prime costs a fixed positive amount.
Above the crossing any fixed member costs a fixed positive amount.
At the crossing all composites eventually disappear, and the
membership of every odd prime eventually agrees with that of two.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi

/-- For each fixed integer, membership is eventually constant with the given value. -/
def Pointwise (A : ℕ → Set ℕ) (B : Set ℕ) : Prop :=
  ∀ n : ℕ, ∀ᶠ j in atTop, n ∈ A j ↔ n ∈ B

namespace Root

variable {h t : ℝ} {A : ℕ → Set ℕ}

/-- At a lower shift every fixed prime must eventually be present. -/
theorem prime_eventually (ht : Root t) (hh : 0 ≤ h) (hlt : h < t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 (piSum h)))
    {p : ℕ} (hp : p.Prime) : ∀ᶠ j in atTop, p ∈ A j := by
  have hg := omission_pos hh hlt hp.two_le
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
  by_contra hn
  have hq : ∀ q ∈ ({p} : Finset ℕ), Nat.Prime q ∧ q ∉ A j := by simpa using And.intro hp hn
  have hb := omitted_loss ht.routed_flow ht.routed_composite hh hlt.le (ha j) hq
  rw [Finset.sum_singleton] at hb
  exact hj.not_ge (le_sub_iff_add_le.mpr hb)

theorem pointwise_below (ht : Root t) (hh : 0 ≤ h) (hlt : h < t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 (piSum h))) :
    Pointwise A primes := by
  intro n
  by_cases hp : n.Prime
  · filter_upwards [ht.prime_eventually hh hlt ha hlim hp] with j hj
    exact iff_of_true hj hp
  by_cases hn : n = 1
  · refine Eventually.of_forall fun j => iff_of_false (fun h => ?_) hp
    have := (ha j).1 n h
    omega
  obtain ⟨p, hp', hd⟩ := Nat.exists_prime_and_dvd hn
  filter_upwards [ht.prime_eventually hh hlt ha hlim hp'] with j hj
  refine iff_of_false (fun h => ?_) hp
  exact hp ((ha j).2 p hj n h hd ▸ hp')

private theorem loss_at_member {f g : ℕ → ℝ} {B : Set ℕ}
    (hf : Summable (fun n : B => f n.val)) (hg : Summable (fun n : B => g n.val))
    (hle : ∀ n ∈ B, f n ≤ g n) {n : ℕ} (hn : n ∈ B) :
    g n - f n ≤ (∑' m : B, g m.val) - ∑' m : B, f m.val := by
  rw [← hg.tsum_sub hf]
  exact (hg.sub hf).le_tsum (⟨n, hn⟩ : B) (fun m _ => sub_nonneg.mpr (hle m m.property))

theorem pointwise_above (ht : Root t) (hlt : t < h)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 1)) :
    Pointwise A ∅ := by
  intro n
  by_cases hn : 2 ≤ n
  · have hg := sub_pos.mpr (w_strictAnti ht.nonneg hlt hn)
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
    refine iff_of_false (fun hmem => ?_) (Set.notMem_empty n)
    obtain ⟨hs, hu, _⟩ :=
      upper_at_or_below ht.routed_flow ht.routed_composite ht.nonneg le_rfl (ha j)
    have hs' := (ht.sharp (ht.nonneg.trans hlt.le)).1 (A j) (ha j)
    have hcost := loss_at_member (f := w h) (g := w t) hs' hs
      (fun m hm => w_anti ht.nonneg hlt.le ((ha j).1 m hm)) hmem
    change w t n - w h n ≤ F t (A j) - F h (A j) at hcost
    rw [ht.eq] at hu
    change 1 - (w t n - w h n) < F h (A j) at hj
    linarith only [hcost, hu, hj]
  exact Eventually.of_forall fun j =>
    iff_of_false (fun h => hn ((ha j).1 n h)) (Set.notMem_empty n)

private theorem capacity_le (ht : Root t) {B : Set ℕ} (hb : Primitive B)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ B)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ B) :
    F t B + (∑ q ∈ Q, ∑ p ∈ P, routed t q (q*p)) ≤ 1 := by
  obtain ⟨hs, hsum⟩ := loss_cut ht.routed_flow ht.nonneg hb hp hq
  rw [ht.eq] at hsum
  refine le_trans (add_le_add_left (((ht.sharp ht.nonneg).1 B hb).tsum_le_tsum ?_ hs) _) hsum
  intro n
  change w t n.val ≤ capacity (routed t) (w t) n.val
  unfold capacity
  split
  · exact le_rfl
  · exact (ht.routed_composite _ (hb.1 _ n.property) (by assumption)).le

theorem composite_eventually_absent (ht : Root t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F t (A j)) atTop (𝓝 1))
    {n : ℕ} (hc : ¬ n.Prime) : ∀ᶠ j in atTop, n ∉ A j := by
  by_cases hn : 2 ≤ n
  · have hg := sub_pos.mpr (ht.routed_composite n hn hc)
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
    intro hmem
    obtain ⟨hs, hu⟩ := loss_cut ht.routed_flow ht.nonneg (ha j) (P := ∅) (Q := ∅)
      (by simp) (by simp)
    rw [Finset.sum_empty, add_zero, ht.eq] at hu
    have hcost := loss_at_member (f := w t) (g := capacity (routed t) (w t))
      ((ht.sharp ht.nonneg).1 _ (ha j)) hs (fun m hm => ?_) hmem
    · rw [show capacity (routed t) (w t) n = incoming (routed t) n from if_neg hc] at hcost
      change incoming (routed t) n - w t n ≤
        (∑' m : A j, capacity (routed t) (w t) m.val) - F t (A j) at hcost
      change 1 - (incoming (routed t) n - w t n) < F t (A j) at hj
      linarith only [hcost, hu, hj]
    · unfold capacity
      split
      · exact le_rfl
      · exact (ht.routed_composite _ ((ha j).1 m hm) (by assumption)).le
  exact Eventually.of_forall fun j h => hn ((ha j).1 n h)

private theorem eventual_imp (ht : Root t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F t (A j)) atTop (𝓝 1))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hedge : 0 < routed t q (q*p)) :
    ∀ᶠ j in atTop, p ∈ A j → q ∈ A j := by
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hedge))] with j hj
  intro hp'
  by_contra hq'
  have hb := ht.capacity_le (ha j) (P := {p}) (Q := {q})
    (by simpa using And.intro hp hp') (by simpa using And.intro hq hq')
  rw [Finset.sum_singleton, Finset.sum_singleton] at hb
  exact hj.not_ge (le_sub_iff_add_le.mpr hb)

/-- At the crossing, every prime eventually agrees with two. -/
theorem prime_agreement (ht : Root t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F t (A j)) atTop (𝓝 1))
    {p : ℕ} (hp : p.Prime) : ∀ᶠ j in atTop, p ∈ A j ↔ 2 ∈ A j := by
  rcases hp.two_le.eq_or_lt with he | hg
  · rw [← he]
    simp
  have hf : 0 < routed t 2 (2*p) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (w_pos ht.nonneg hp.two_le)) (ht.routed_from_two hp hg)
  filter_upwards [ht.eventual_imp ha hlim hp Nat.prime_two hf,
    ht.eventual_imp ha hlim Nat.prime_two hp (ht.routed_into_two hp hg)] with j h₁ h₂
  exact ⟨h₁, h₂⟩

theorem pointwise_at (ht : Root t)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F t (A j)) atTop (𝓝 1))
    {B : Set ℕ} (hb : Pointwise A B) : B = primes ∨ B = ∅ := by
  have char (n : ℕ) : n ∈ B ↔ n.Prime ∧ 2 ∈ B := by
    by_cases hp : n.Prime
    · obtain ⟨j, hn, h₂, he⟩ :=
        ((hb n).and ((hb 2).and (ht.prime_agreement ha hlim hp))).exists
      exact hn.symm.trans (he.trans (h₂.trans (and_iff_right hp).symm))
    obtain ⟨j, hn, he⟩ := ((hb n).and (ht.composite_eventually_absent ha hlim hp)).exists
    exact iff_of_false (fun h => he (hn.mpr h)) (fun h => hp h.1)
  by_cases h₂ : 2 ∈ B
  · exact Or.inl (Set.ext fun n => (char n).trans (and_iff_left h₂))
  · exact Or.inr (Set.ext fun n => by simp [char n, h₂])

end Root

/-- At every nonnegative shift, a sequence of finite primitive sets escapes
to infinity while its sums approach one from below. -/
theorem escape_sequence {h : ℝ} (hh : 0 ≤ h) :
    ∃ A : ℕ → Set ℕ, (∀ j, Primitive (A j) ∧ (A j).Finite ∧ F h (A j) < 1) ∧
      Pointwise A ∅ ∧ Tendsto (fun j => F h (A j)) atTop (𝓝 1) := by
  have hsmall (j : ℕ) : 1 - 1 / ((j:ℝ)+1) < 1 := sub_lt_self _ (by positivity)
  choose S hp hgt hbounds using fun j => high_challenger_below hh (hsmall j) j
  have he (j : ℕ) : F h (↑(S j) : Set ℕ) = ∑ n ∈ S j, w h n :=
    Finset.tsum_subtype' _ _
  refine ⟨fun j => ↑(S j), fun j => ⟨hp j, (S j).finite_toSet, ?_⟩, ?_, ?_⟩
  · exact (he j).trans_lt (hbounds j).2
  · intro n
    filter_upwards [eventually_gt_atTop n] with j hj
    exact iff_of_false (fun h => hj.not_ge (hgt j n h)) (Set.notMem_empty n)
  · have hz : Tendsto (fun j : ℕ => 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim := hz.const_sub 1
    rw [sub_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun j => (hbounds j).1.le.trans (he j).ge)
      (fun j => (he j).le.trans (hbounds j).2.le)

theorem Pointwise.unique {A : ℕ → Set ℕ} {B C : Set ℕ}
    (hb : Pointwise A B) (hc : Pointwise A C) : B = C := by
  refine Set.ext fun n => ?_
  obtain ⟨j, h₁, h₂⟩ := ((hb n).and (hc n)).exists
  exact h₁.symm.trans h₂

/-- All pointwise limits are realized. At the crossing they are exactly the
primes and the empty set. Away from the crossing the limit is unique. -/
theorem pointwise_classification {h : ℝ} (hh : 0 ≤ h) (B : Set ℕ) :
    (∃ A : ℕ → Set ℕ, (∀ j, Primitive (A j)) ∧
      Tendsto (fun j => F h (A j)) atTop (𝓝 (max (piSum h) 1)) ∧ Pointwise A B) ↔
      (h ≤ threshold ∧ B = primes) ∨ (threshold ≤ h ∧ B = ∅) := by
  have hlo (hle : h ≤ threshold) : 1 ≤ piSum h := by
    rw [← threshold_spec.eq]
    exact prime_strict.antitoneOn hh threshold_spec.nonneg hle
  have hhi (hle : threshold ≤ h) : piSum h ≤ 1 := by
    rw [← threshold_spec.eq]
    exact prime_strict.antitoneOn threshold_spec.nonneg hh hle
  constructor
  · rintro ⟨A, ha, hlim, hp⟩
    rcases lt_trichotomy h threshold with hlt | heq | hgt
    · rw [max_eq_left (hlo hlt.le)] at hlim
      exact Or.inl ⟨hlt.le, hp.unique (threshold_spec.pointwise_below hh hlt ha hlim)⟩
    · subst h
      rw [threshold_spec.eq, max_self] at hlim
      simpa only [le_refl, true_and] using threshold_spec.pointwise_at ha hlim hp
    · rw [max_eq_right (hhi hgt.le)] at hlim
      exact Or.inr ⟨hgt.le, hp.unique (threshold_spec.pointwise_above hgt ha hlim)⟩
  · rintro (⟨hle, rfl⟩ | ⟨hle, rfl⟩)
    · rw [max_eq_left (hlo hle)]
      exact ⟨fun _ => primes, fun _ => primes_primitive, tendsto_const_nhds,
        fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
    · rw [max_eq_right (hhi hle)]
      obtain ⟨A, ha, hp, hlim⟩ := escape_sequence hh
      exact ⟨A, fun j => (ha j).1, hlim, hp⟩

/-- Any pointwise convergent subsequence obeys the same restriction. -/
theorem extremizing_subsequence {h : ℝ} (hh : 0 ≤ h) {A : ℕ → Set ℕ}
    (ha : ∀ j, Primitive (A j))
    (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 (max (piSum h) 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {B : Set ℕ} (hb : Pointwise (A ∘ φ) B) :
    (h ≤ threshold ∧ B = primes) ∨ (threshold ≤ h ∧ B = ∅) :=
  (pointwise_classification hh B).mp
    ⟨A ∘ φ, fun j => ha (φ j), hlim.comp hφ.tendsto_atTop, hb⟩

end Farhi
