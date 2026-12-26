import Paper.Visits

/-! The weighted visit argument from Proposition (chain) to Theorem 1.
Only a finite set of possible first primes is needed for each finite cut.
The last summation and least upper bound steps adapt Farhi.Upper and
Farhi.Extremal, using visit probabilities instead of edge capacities. -/
noncomputable section
open MeasureTheory Finset
namespace Farhi.Paper.Chain
open Farhi.Interval

def hits (C : ℕ → ℝ → ℕ) (n : ℕ) := {x | ∃ k, C k x = n}
structure Model (C : ℕ → ℝ → ℕ) (t : ℝ) : Prop where
  meas : ∀ k, Measurable (C k)
  sat : ∀ x, C 0 x = 1 ∧ ∀ k, legal (C k x) (C (k+1) x)
  prime : ∀ p : ℕ, p.Prime → μ.real (C 1 ⁻¹' {p}) = w t p
  comp : ∀ n, 2 ≤ n → ¬Nat.Prime n → w t n < μ.real (hits C n)

variable {C : ℕ → ℝ → ℕ} {t h : ℝ}
theorem divisibility (m : Model C t) (x : ℝ) (i j : ℕ) (hij : i ≤ j) : C i x ∣ C j x := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    obtain ⟨p,_,he⟩ := (m.sat x).2 j
    exact ih.trans ⟨p,he⟩

theorem root_prime (m : Model C t) (x : ℝ) : Nat.Prime (C 1 x) := by
  obtain ⟨p,hp,he⟩ := (m.sat x).2 0
  change Nat.Prime (C (0+1) x)
  rw [he,(m.sat x).1,one_mul]
  exact hp

theorem root_divides (m : Model C t) (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : x ∈ hits C n) :
    C 1 x ∣ n := by
  obtain ⟨k,rfl⟩ := hx
  refine divisibility m x 1 k ?_
  by_contra! hlt
  rw [show k = 0 by omega,(m.sat x).1] at hn
  omega

theorem cut (m : Model C t) (hh : 0 ≤ h) (ht : h ≤ t)
    (S : Finset ℕ) (ha : Primitive ↑S) :
    ∑ n ∈ S, ratio t h n * μ.real (hits C n) ≤ piSum h := by
  let Q := (down S).filter Nat.Prime
  have hq : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  let E := fun n p => hits C n ∩ (C 1 ⁻¹' {p})
  have hme (n p : ℕ) : MeasurableSet (E n p) := by
    have he : hits C n = ⋃ k, C k ⁻¹' {n} := by ext; simp [hits]
    unfold E
    rw [he]
    exact (MeasurableSet.iUnion fun k => m.meas k (measurableSet_singleton _)).inter
      (m.meas 1 (measurableSet_singleton _))
  have hpart (n : ℕ) (hn : n ∈ S) :
      μ.real (hits C n) = ∑ p ∈ Q, μ.real (E n p) := by
    have hd : (Q : Set ℕ).PairwiseDisjoint (E n) := by
      intro p _ q _ hne
      exact Set.disjoint_left.mpr fun x hx hy => hne ((show C 1 x = p from hx.2).symm.trans hy.2)
    have hu : hits C n = ⋃ p ∈ Q, E n p := by
      refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
      intro x hx
      have hp := root_prime m x
      have hv := root_divides m n (ha.1 n hn) x hx
      have hle := Nat.le_of_dvd (by have := ha.1 n hn; omega : 0 < n) hv
      have hmem : C 1 x ∈ Q := mem_filter.mpr
        ⟨mem_down.mpr ⟨hp.two_le,n,hn,hle,hv⟩,hp⟩
      exact Set.mem_iUnion₂.mpr ⟨_,hmem,hx,rfl⟩
    rw [hu]
    exact measureReal_biUnion_finset hd (fun p _ => hme n p)
  have hcol (p : ℕ) (hp : p ∈ Q) : ∑ n ∈ S, μ.real (E n p) ≤ w t p := by
    have hd : (S : Set ℕ).PairwiseDisjoint (fun n => E n p) := by
      intro i hi j hj hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨k,hk⟩ := hx.1
      obtain ⟨l,hl⟩ := hy.1
      rcases le_total k l with hkl|hlk
      · exact hne (ha.2 i hi j hj (by rw [← hk,← hl]; exact divisibility m x k l hkl))
      · exact hne (ha.2 j hj i hi (by rw [← hl,← hk]; exact divisibility m x l k hlk)).symm
    rw [← m.prime p (hq p hp), ← measureReal_biUnion_finset hd (fun n _ => hme n p)]
    exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ Q, ratio t h p * μ.real (E n p) := by
      refine sum_le_sum fun n hn => ?_
      rw [hpart n hn,mul_sum]
      refine sum_le_sum fun p hp => ?_
      rcases (E n p).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have hd := root_divides m n (ha.1 n hn) x hx.1
      rw [show C 1 x = p from hx.2] at hd
      have hpos := ha.1 n hn
      exact mul_le_mul_of_nonneg_right (ratio_decreases hh ht p n (hq p hp).two_le
        (Nat.le_of_dvd (by omega : 0 < n) hd)) measureReal_nonneg
    _ ≤ ∑ p ∈ Q, w h p := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum, ← rescale hh (hh.trans ht) (hq p hp).two_le]
      exact mul_le_mul_of_nonneg_left (hcol p hp) (ratio_positive hh (hh.trans ht) (hq p hp).two_le).le
    _ ≤ _ := prime_finite_le hh hq

theorem upper_at_or_below (m : Model C t)
    (hh : 0 ≤ h) (ht : h ≤ t) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A ≤ piSum h ∧
    (F h A = piSum h ↔ A = primes) := by
  have ht0 := hh.trans ht
  let V := fun n => ratio t h n * μ.real (hits C n)
  have hvlt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w h n < V n := by
    intro n hn hp
    rw [← rescale hh ht0 hn]
    exact mul_lt_mul_of_pos_left (m.comp n hn hp) (ratio_positive hh ht0 hn)
  have hv : ∀ n, 2 ≤ n → w h n ≤ V n := by
    intro n hn
    by_cases hp : n.Prime
    · have hx : C 1 ⁻¹' {n} ⊆ hits C n := fun x hx => ⟨1,hx⟩
      have hy := (m.prime n hp).symm.trans_le (measureReal_mono hx)
      rw [← rescale hh ht0 hn]
      exact mul_le_mul_of_nonneg_left hy (ratio_positive hh ht0 hn).le
    exact (hvlt n hn hp).le
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ piSum h :=
    fun S hS => cut m hh ht S (primitive_subset ha hS)
  obtain ⟨hs, hm⟩ := finite_to_infinite ha
    (fun n hn => (w_pos hh hn).le.trans (hv n hn)) hb
  have hle : (fun n : A => w h n.val) ≤ (fun n => V n.val) :=
    fun n => hv n (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le (fun n : A => (w_pos hh (ha.1 _ n.property)).le) hle
  refine ⟨hw, (hw.tsum_le_tsum hle hs).trans hm, ?_, fun h => by rw [h]; rfl⟩
  intro heq
  have hsub : A ⊆ primes := by
    intro n hn
    by_contra hp
    have hlt := hw.tsum_lt_tsum (i := ⟨n, hn⟩) hle (hvlt n (ha.1 n hn) hp) hs
    exact (hlt.trans_le hm).ne heq
  exact by_contra fun hne => (proper_primes hsub hne hh).ne heq

theorem upper_above (m : Model C t)
    (ht : 0 ≤ t) (hr : piSum t = 1) (hh : t < h) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A < 1 := by
  obtain ⟨hs, hu, _⟩ := upper_at_or_below m ht le_rfl ha
  rw [hr] at hu
  have he : (fun n : A => w h n.val) ≤ (fun n => w t n.val) :=
    fun n => w_anti ht hh.le (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le
    (fun n : A => (w_pos (ht.trans hh.le) (ha.1 _ n.property)).le) he
  refine ⟨hw, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha'⟩
  · simp [F]
  exact (hw.tsum_lt_tsum (i := ⟨a, ha'⟩) he (w_strictAnti ht hh (ha.1 a ha')) hs).trans_le hu

theorem sharp_of_chain (m : Model C t) (ht : 0 ≤ t) (hc : piSum t = 1) (hh : 0 ≤ h) :
    Sharp t h := by
  have lower := fun (M : ℝ) => lower_one (M := M) hh
  unfold Sharp
  rcases le_or_gt h t with hle | hgt
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_at_or_below m hh hle ha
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
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_above m ht hc hgt ha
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


theorem translated_via_chain (hh : 0 ≤ h) : Sharp threshold h := by
  obtain ⟨C,hm,hs,hp,hc,_⟩ := proposition_chain
  apply sharp_of_chain (C := C) _ threshold_spec.nonneg threshold_spec.eq hh
  exact ⟨hm,hs,hp,fun n hn hnp =>
    (w_anti (by norm_num) threshold_spec.low.le hn).trans_lt (hc n hn hnp)⟩
end Farhi.Paper.Chain
