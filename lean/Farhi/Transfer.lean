import Farhi.Edge

/-!
# Redistribution between the edges ending at twice an odd prime

At each vertex `2 * p`, move a signed amount from the edge out of `2` to
the edge out of `p`. The incoming sum stays fixed. For the outgoing sum at
`2`, exhaust the prime set by finite sets containing the prime halves of
the destinations under consideration. This avoids summing a signed series.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi
namespace Transfer

variable {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ}

/-- The signed transfer at vertex `n`. -/
def delta (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 2 * (n / 2) ∧ (n / 2).Prime ∧ 2 < n / 2 then d (n / 2) else 0

/-- At `2 * p`, debit source `2` and credit source `p`. -/
def move (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (m n : ℕ) : ℝ :=
  e m n + ((if m = n / 2 then delta d n else 0) - (if m = 2 then delta d n else 0))

theorem delta_eq (d : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    delta d (2 * p) = d p := by
  have h : 2 * p / 2 = p := by omega
  simp [delta, h, hp, hp2]

theorem delta_ne {d : ℕ → ℝ} {n : ℕ} (h : delta d n ≠ 0) :
    n = 2 * (n / 2) ∧ (n / 2).Prime ∧ 2 < n / 2 := by
  by_contra hn
  exact h (if_neg hn)

theorem move_incoming (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n : ℕ) :
    incoming (move e d) n = incoming e n := by
  by_cases h : delta d n = 0
  · simp [incoming, move, h]
  obtain ⟨_, _, hp2⟩ := delta_ne h
  have h1 : n / 2 ∈ Icc 2 n := mem_Icc.mpr (by omega)
  have h2 : 2 ∈ Icc 2 n := mem_Icc.mpr (by omega)
  unfold incoming move
  rw [sum_add_distrib, sum_sub_distrib]
  simp [h1, h2]

theorem move_two (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n : ℕ) :
    move e d 2 n = e 2 n - delta d n := by
  by_cases hn : 2 = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      have := (delta_ne h').2.2
      omega
    simp [move, h]
  simp [move, hn, sub_eq_add_neg]

theorem move_odd (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (n : ℕ) :
    move e d p n = e p n + (if n = 2 * p then d p else 0) := by
  have hpne : p ≠ 2 := by omega
  by_cases hn : n = 2 * p
  · subst n
    have h : 2 * p / 2 = p := by omega
    simp [move, delta_eq d hp hp2, h, hpne]
  by_cases he : p = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      exact hn (by rw [he]; exact (delta_ne h').1)
    simp [move, hn, h]
  simp [move, he, hn, hpne]

theorem move_comp (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) {m : ℕ} (hm : ¬m.Prime)
    (n : ℕ) : move e d m n = e m n := by
  have hmne : m ≠ 2 := by
    rintro rfl
    exact hm Nat.prime_two
  by_cases he : m = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      exact hm (he.symm ▸ (delta_ne h').2.1)
    simp [move, h]
  simp [move, he, hmne]

theorem move_support (flow : Flow e r) (d : ℕ → ℝ) (m n : ℕ)
    (h : move e d m n ≠ 0) : 2 ≤ m ∧ m ∣ n ∧ m < n := by
  by_cases he : e m n = 0
  · by_cases hd : delta d n = 0
    · exact (h (by simp [move, he, hd])).elim
    obtain ⟨hn, _, hp⟩ := delta_ne hd
    by_cases hm : m = n / 2
    · exact ⟨by omega, ⟨2, by rw [hm, mul_comm]; exact hn⟩, by omega⟩
    by_cases h2 : m = 2
    · exact ⟨by omega, ⟨n / 2, by rw [h2]; exact hn⟩, by omega⟩
    exact (h (by simp [move, he, hm, h2])).elim
  exact flow.support m n he

theorem move_nonneg (flow : Flow e r) {d : ℕ → ℝ}
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ d p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → d p ≤ e 2 (2 * p))
    (m n : ℕ) : 0 ≤ move e d m n := by
  by_cases hd : delta d n = 0
  · simpa [move, hd] using flow.nonneg m n
  obtain ⟨hn, hp, hp2⟩ := delta_ne hd
  by_cases hm : m = n / 2
  · have hm' : m.Prime := hm.symm ▸ hp
    have hm2 : 2 < m := by omega
    have he : n = 2 * m := by omega
    rw [he, move_odd e d hm' hm2, if_pos rfl]
    linarith [lo m hm' hm2]
  by_cases h2 : m = 2
  · rw [h2, move_two, hn, delta_eq d hp hp2]
    exact sub_nonneg.mpr (hi _ hp hp2)
  simpa [move, hm, h2] using flow.nonneg m n

theorem move_odd_bound (flow : Flow e r) {d : ℕ → ℝ}
    (hn : ∀ m n, 0 ≤ move e d m n) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (S : Finset ℕ) :
    ∑ n ∈ S, move e d p n ≤ r p + d p := by
  calc
    _ ≤ ∑ n ∈ insert (2 * p) S, move e d p n :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun n _ _ => hn _ n)
    _ = (∑ n ∈ insert (2 * p) S, e p n) + d p := by
      simp_rw [move_odd e d hp hp2]
      rw [sum_add_distrib]
      simp
    _ ≤ _ := add_le_add_left (flow.prime p hp _) _

/-- The primes that must be included when estimating the row from `2`. -/
def needed (S : Finset ℕ) : Finset ℕ :=
  insert 2 ((S.image (fun n => n / 2)).filter Nat.Prime)

theorem needed_prime (S : Finset ℕ) : ∀ p ∈ needed S, Nat.Prime p := by
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  exact (mem_filter.mp h).2

theorem sum_delta (d : ℕ → ℝ) {S Q : Finset ℕ}
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs : needed S ⊆ Q) :
    ∑ n ∈ S ∪ (Q.erase 2).image (fun p => 2 * p), delta d n =
      ∑ p ∈ Q.erase 2, d p := by
  calc
    _ = ∑ n ∈ (Q.erase 2).image (fun p => 2 * p), delta d n := by
      symm
      apply sum_subset subset_union_right
      intro n hn hno
      have hns := (mem_union.mp hn).resolve_right hno
      by_contra h
      obtain ⟨he, hp, h2⟩ := delta_ne h
      have hq' : n / 2 ∈ Q :=
        hs (mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨n, hns, rfl⟩, hp⟩))
      exact hno (mem_image.mpr ⟨n / 2, mem_erase.mpr ⟨by omega, hq'⟩, he.symm⟩)
    _ = _ := by
      rw [sum_image (by intro a _ b _ h; change 2 * a = 2 * b at h; omega)]
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨hpne, hpq⟩ := mem_erase.mp hp
      have hp' := hq p hpq
      have := hp'.two_le
      exact delta_eq d hp' (by omega)

/-- Finite estimate with the mass at all other primes in `Q` charged first. -/
theorem move_two_finite (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hn : ∀ m n, 0 ≤ move e (fun p => W p - r p) m n) {S Q : Finset ℕ}
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs : needed S ⊆ Q) :
    ∑ n ∈ S, move e (fun p => W p - r p) 2 n ≤ 1 - ∑ p ∈ Q.erase 2, W p := by
  let T := S ∪ (Q.erase 2).image (fun p => 2 * p)
  have htwo : 2 ∈ Q := hs (mem_insert_self _ _)
  have hs' : S ⊆ T := subset_union_left
  calc
    _ ≤ ∑ n ∈ T, move e (fun p => W p - r p) 2 n :=
      sum_le_sum_of_subset_of_nonneg hs' (fun n _ _ => hn _ n)
    _ = (∑ n ∈ T, e 2 n) - ∑ p ∈ Q.erase 2, (W p - r p) := by
      simp_rw [move_two]
      rw [sum_sub_distrib, sum_delta _ hq hs]
    _ ≤ _ := by
      rw [sum_sub_distrib]
      have htotal := hr Q hq
      rw [← sum_erase_add _ _ htwo] at htotal
      linarith [flow.prime 2 Nat.prime_two T]

theorem move_two_bound (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (hn : ∀ m n, 0 ≤ move e (fun p => W p - r p) m n) (S : Finset ℕ) :
    ∑ n ∈ S, move e (fun p => W p - r p) 2 n ≤ W 2 := by
  let U : Finset primes := (needed S).attach.image
    (fun p => ⟨p.val, needed_prime S p.val p.property⟩)
  have hb : 1 ≤ 1 + W 2 - ∑ n ∈ S, move e (fun p => W p - r p) 2 n := by
    have hlim : Tendsto (fun P : Finset primes => ∑ p ∈ P, W p.val) atTop (𝓝 1) := hw
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop U] with P hP
    let Q := P.image (fun p => p.val)
    have hq : ∀ p ∈ Q, Nat.Prime p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property
    have hs : needed S ⊆ Q := by
      intro p hp
      refine mem_image.mpr ⟨⟨p, needed_prime S p hp⟩, hP ?_, rfl⟩
      exact mem_image.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩
    have heq : (∑ p ∈ P, W p.val) = ∑ p ∈ Q, W p := by
      unfold Q
      rw [sum_image (by intro a _ b _ h; exact Subtype.ext h)]
    have htwo : 2 ∈ Q := hs (mem_insert_self _ _)
    rw [heq, ← sum_erase_add _ _ htwo]
    linarith [move_two_finite flow hr hn hq hs]
  linarith

end Transfer

/-- Redistribute at twice each odd prime. The row bounds at primes now use
`W`. Every incoming weight at a composite is preserved exactly. -/
theorem flow_move {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ} (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ W p - r p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → W p - r p ≤ e 2 (2 * p)) :
    Flow (Transfer.move e (fun p => W p - r p)) W := by
  let d := fun p => W p - r p
  change Flow (Transfer.move e d) W
  have hn : ∀ m n, 0 ≤ Transfer.move e d m n := Transfer.move_nonneg flow lo hi
  refine ⟨hn, Transfer.move_support flow d, ?_, ?_⟩
  · intro p hp S
    by_cases hp2 : p = 2
    · subst p
      exact Transfer.move_two_bound flow hr hw hn S
    have := hp.two_le
    have hb := Transfer.move_odd_bound flow hn hp (by omega) S
    unfold d at hb ⊢
    linarith
  · intro m _ hm S
    rw [Transfer.move_incoming]
    simp_rw [Transfer.move_comp e d hm]
    exact flow.comp m (by assumption) hm S

theorem transfer {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ} (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ W p - r p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → W p - r p ≤ e 2 (2 * p)) :
    ∃ f, Flow f W ∧ ∀ n, incoming f n = incoming e n := by
  exact ⟨_, flow_move flow hr hw lo hi, Transfer.move_incoming _ _⟩

end Farhi
