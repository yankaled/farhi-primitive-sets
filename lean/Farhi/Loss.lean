import Farhi.Upper

/-!
# Losses on the first two edges

Restrict the flow to a set of vertices closed under taking divisors.
This retains all incoming edges there. It counts the lost edges at the
primes exactly, and also bounds a composite antichain by the total mass
on its possible prime pairs.
-/

noncomputable section
open Finset
namespace Farhi
namespace Loss

def restrict (e : ℕ → ℕ → ℝ) (U : ℕ → Prop) [DecidablePred U] (m n : ℕ) :=
  if U n then e m n else 0

variable {e : ℕ → ℕ → ℝ} {r r' : ℕ → ℝ} {U : ℕ → Prop} [DecidablePred U]

theorem restricted_incoming {n : ℕ} (hn : U n) :
    incoming (restrict e U) n = incoming e n := by simp [restrict, incoming, hn]

theorem restricted_flow (flow : Flow e r)
    (hu : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → U n → U m)
    (hb : ∀ p : ℕ, p.Prime → ∀ S : Finset ℕ, (∀ n ∈ S, U n) → ∑ n ∈ S, e p n ≤ r' p) :
    Flow (restrict e U) r' := by
  constructor
  · intro m n
    unfold restrict
    split
    · exact flow.nonneg _ _
    · exact le_rfl
  · intro m n h
    exact flow.support _ _ (fun he => h (by simp [restrict, he]))
  · intro p hp S
    simp only [restrict, ← Finset.sum_filter]
    exact hb p hp _ fun _ hn => (Finset.mem_filter.mp hn).2
  · intro m hm hp S
    by_cases h : U m
    · rw [restricted_incoming h]
      simp only [restrict, ← Finset.sum_filter]
      exact flow.comp _ hm hp _
    have he : ∀ n, restrict e U m n = 0 := by
      intro n
      unfold restrict
      split
      · rename_i hn
        by_contra hne
        obtain ⟨_, hd, hlt⟩ := flow.support m n hne
        exact h (hu m n hm hd hlt.le hn)
      · rfl
    rw [Finset.sum_eq_zero (fun n _ => he n)]
    simp [incoming, restrict, h]

theorem source_nonneg (flow : Flow e r) {p : ℕ} (hp : p.Prime) : 0 ≤ r p := by
  simpa using flow.prime p hp ∅

theorem cap_nonneg (flow : Flow e r) (n : ℕ) : 0 ≤ capacity e r n := by
  unfold capacity
  split
  · exact source_nonneg flow (by assumption)
  · exact Finset.sum_nonneg fun m _ => flow.nonneg m n

def blocked (e : ℕ → ℕ → ℝ) (P : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ p ∈ P, e q (q*p)

private theorem image_sum {p : ℕ} (hp : p.Prime) (Q : Finset ℕ) :
    (∑ n ∈ Q.image (fun q => p*q), e p n) = blocked e Q p := by
  apply Finset.sum_image
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

theorem reduced_source (flow : Flow e r) (P Q : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (hs : ∀ n ∈ S, ∀ q ∈ P, ¬ q ∣ n) :
    ∑ n ∈ S, e p n ≤ r p - (if p ∈ Q then blocked e P p else 0) := by
  by_cases h : p ∈ Q
  · rw [if_pos h, le_sub_iff_add_le, ← image_sum hp]
    have hd : Disjoint S (P.image fun q => p*q) := by
      refine Finset.disjoint_left.mpr fun n hn hn' => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn'
      exact hs _ hn _ hq (dvd_mul_left _ _)
    rw [← Finset.sum_union hd]
    exact flow.prime p hp _
  rw [if_neg h, sub_zero]
  exact flow.prime p hp _

private theorem reduced_sum (flow : Flow e r) (P Q : Finset ℕ)
    {D : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    (∑ p ∈ D, (r p - (if p ∈ Q then blocked e P p else 0))) + (∑ q ∈ Q, blocked e P q)
      ≤ ∑ p ∈ D ∪ Q, r p := by
  let f (p : ℕ) := r p - (if p ∈ Q then blocked e P p else 0)
  have hsub : (∑ p ∈ D, f p) ≤ ∑ p ∈ D ∪ Q, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p hp hn => ?_
    have hp' := hq p ((Finset.mem_union.mp hp).resolve_left hn)
    simpa only [Finset.sum_empty] using reduced_source flow P Q hp' ∅ (by simp)
  have hf : (D ∪ Q).filter (fun p => p ∈ Q) = Q := by ext; simp; exact Or.inr
  apply le_trans (add_le_add_left hsub _)
  unfold f
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf, sub_add_cancel]

theorem finite_loss (flow : Flow e r) {A : Set ℕ} (ha : Primitive A)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ A)
    {S : Finset ℕ} (hs : (↑S : Set ℕ) ⊆ A) :
    (∑ n ∈ S, capacity e r n) + (∑ q ∈ Q, blocked e P q) ≤
      ∑ p ∈ (down S).filter Nat.Prime ∪ Q, r p := by
  let allowed (n : ℕ) := ∀ p ∈ P, ¬ p ∣ n
  let r₀ (p : ℕ) := r p - (if p ∈ Q then blocked e P p else 0)
  have hdown : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → allowed n → allowed m :=
    fun _ _ _ hd _ hn p h hp' => hn p h (hp'.trans hd)
  have hf : Flow (restrict e allowed) r₀ :=
    restricted_flow flow hdown fun _ hp' => reduced_source flow P Q hp'
  have he (n : ℕ) (hn : n ∈ S) : capacity e r n = capacity (restrict e allowed) r₀ n := by
    by_cases hpr : Nat.Prime n
    · have hne : n ∉ Q := fun h => (hq n h).2 (hs hn)
      simp [capacity, hpr, r₀, hne]
    have ha' : allowed n := by
      intro p hp' hd
      have heq := ha.2 p (hp p hp').2 n (hs hn) hd
      exact hpr (heq ▸ (hp p hp').1)
    simp only [capacity, if_neg hpr, restricted_incoming ha']
  have hcut := hf.cut (primitive_subset ha hs) (R := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [one_mul] at hcut
  rw [Finset.sum_congr (s₂ := S) rfl he]
  exact le_trans (add_le_add_left hcut _)
    (reduced_sum flow P Q (fun q h => (hq q h).1))

end Loss

/-- Every edge from an omitted prime to its product with a present prime
is unavailable. The indicated deficit holds simultaneously for all pairs. -/
theorem loss_cut {t : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t)) (ht : 0 ≤ t)
    {A : Set ℕ} (ha : Primitive A) {P Q : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A) (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ A) :
    Summable (fun n : A => capacity e (w t) n.val) ∧
    (∑' n : A, capacity e (w t) n.val) + (∑ q ∈ Q, ∑ p ∈ P, e q (q*p)) ≤ piSum t := by
  have hb (S : Finset ℕ) (hs : (S : Set ℕ) ⊆ A) :
      ∑ n ∈ S, capacity e (w t) n ≤ piSum t - ∑ q ∈ Q, Loss.blocked e P q := by
    rw [le_sub_iff_add_le]
    refine (Loss.finite_loss flow ha hp hq hs).trans (prime_finite_le ht ?_)
    intro p h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (hq _ h).1
  obtain ⟨hs, h⟩ := finite_to_infinite ha (fun n _ => Loss.cap_nonneg flow n) hb
  exact ⟨hs, le_sub_iff_add_le.mp h⟩

/-- With prime-step edges, all the weight of a primitive composite set
passes through products of two primes drawn from its prime divisors. -/
theorem pair_cut {r : ℕ → ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e r)
    (hstep : ∀ m n, e m n ≠ 0 → ∃ p : ℕ, p.Prime ∧ n = m*p)
    {S Q : Finset ℕ} (ha : Primitive ↑S) (hc : ∀ n ∈ S, ¬ Nat.Prime n)
    (hQ : ∀ p ∈ (down S).filter Nat.Prime, p ∈ Q) :
    (∑ n ∈ S, incoming e n) ≤ ∑ p ∈ Q, ∑ q ∈ Q, e p (p*q) := by
  have hdown : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → n ∈ down S → m ∈ down S := by
    intro m n hm hd hmn hn
    obtain ⟨_, a, ha', hna, hna'⟩ := mem_down.mp hn
    exact mem_down.mpr ⟨hm, a, ha', hmn.trans hna, hd.trans hna'⟩
  let r' (p : ℕ) := Loss.blocked e Q p
  have hf : Flow (Loss.restrict e (fun n => n ∈ down S)) r' := by
    refine Loss.restricted_flow flow hdown fun p hp T hT => ?_
    change _ ≤ Loss.blocked e Q p
    rw [← Loss.image_sum hp]
    let B := T.filter fun n => e p n ≠ 0
    have he : (∑ n ∈ B, e p n) = ∑ n ∈ T, e p n := by
      exact Finset.sum_subset (Finset.filter_subset _ _)
        fun n hn hn' => by_contra fun h => hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hsub : B ⊆ Q.image (fun q => p*q) := by
      intro n hn
      obtain ⟨hnT, he⟩ := Finset.mem_filter.mp hn
      obtain ⟨q, hq, rfl⟩ := hstep p n he
      have hd := hdown _ _ hq.two_le (dvd_mul_left q p)
        (Nat.le_mul_of_pos_left q hp.pos) (hT _ hnT)
      exact Finset.mem_image.mpr ⟨q, hQ q (Finset.mem_filter.mpr ⟨hd, hq⟩), rfl⟩
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => flow.nonneg _ _)
  have hcut := hf.cut ha (R := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [one_mul] at hcut
  apply le_trans _ (le_trans hcut
    (Finset.sum_le_sum_of_subset_of_nonneg (show (down S).filter Nat.Prime ⊆ Q from fun {_} => hQ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => flow.nonneg _ _)))
  refine Finset.sum_le_sum fun n hn => ?_
  have hd : n ∈ down S := mem_down.mpr ⟨ha.1 _ hn, n, hn, le_rfl, dvd_rfl⟩
  rw [capacity, if_neg (hc _ hn), Loss.restricted_incoming (U := fun n => n ∈ down S) hd]

end Farhi
