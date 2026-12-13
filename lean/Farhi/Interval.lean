import Farhi.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# The shifts for which a primitive set beats the primes

The proof uses finite maximizers. If a finite primitive set maximizes weight
inside a finite universe, we can replace any of its upper tails by the primes
in that tail. This gives the tail inequalities needed to increase the shift.
The argument does not use an estimate for the location of the transition.
-/

noncomputable section
open Finset Filter Topology

namespace Farhi

/-- Some primitive set has strictly larger translated sum than the primes. -/
def BeatsPrimes (h : ℝ) : Prop :=
  ∃ A : Set ℕ, Primitive A ∧ piSum h < F h A

namespace Interval

/-- The weighted gap between two finite sets can only increase, relative to
the initial multiplier, if all tails of the first dominate those of the second. -/
theorem weighted_gap (A P : Finset ℕ) (f r : ℕ → ℝ)
    (hA : ∀ n ∈ A, 2 ≤ n) (hP : ∀ n ∈ P, 2 ≤ n)
    (hr : ∀ k, 2 ≤ k → r k ≤ r (k + 1))
    (ht : ∀ k : ℕ, (∑ n ∈ P with k < n, f n) ≤ ∑ n ∈ A with k < n, f n) :
    r 2 * ((∑ n ∈ A, f n) - ∑ n ∈ P, f n) ≤
      (∑ n ∈ A, r n * f n) - ∑ n ∈ P, r n * f n := by
  let G (k : ℕ) (S : Finset ℕ) := ∑ n ∈ S, r (min k n) * f n
  have base (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) :
      G 2 S = r 2 * ∑ n ∈ S, f n := by
    unfold G
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => by rw [min_eq_left (hS n hn)]
  have step (k : ℕ) (S : Finset ℕ) :
      G (k + 1) S = G k S + (r (k + 1) - r k) * ∑ n ∈ S with k < n, f n := by
    unfold G
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : k < n
    · rw [if_pos hn, min_eq_left (Nat.succ_le_of_lt hn), min_eq_left hn.le]
      ring
    · rw [if_neg hn, min_eq_right (show n ≤ k + 1 by omega), min_eq_right (le_of_not_gt hn)]
      ring
  have bound (k : ℕ) (hk : 2 ≤ k) :
      r 2 * ((∑ n ∈ A, f n) - ∑ n ∈ P, f n) ≤ G k A - G k P := by
    induction k, hk using Nat.le_induction with
    | base => rw [base A hA, base P hP, mul_sub]
    | succ k hk ih =>
      rw [step, step]
      have hadd := mul_le_mul_of_nonneg_left (ht k) (sub_nonneg.mpr (hr k hk))
      linarith only [ih, hadd]
  let N := max 2 ((A ∪ P).sup id)
  have finalSum (S : Finset ℕ) (hS : S ⊆ A ∪ P) :
      G N S = ∑ n ∈ S, r n * f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := le_trans (Finset.le_sup (f := id) (hS hn)) (le_max_right _ _)
    rw [min_eq_right hnN]
  have hb := bound N (le_max_left _ _)
  rwa [finalSum A Finset.subset_union_left, finalSum P Finset.subset_union_right] at hb

private theorem mixed_primitive {A P : Finset ℕ} (hA : Primitive ↑A)
    (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    Primitive (↑((A.filter fun n => n ≤ k) ∪ (P.filter fun p => k < p)) : Set ℕ) := by
  constructor
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hn
    exact hn.elim (fun h => hA.1 n h.1) (fun h => (hP n h.1).two_le)
  intro m hm n hn hd
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hm hn
  rcases hn with ⟨hn, hnk⟩ | ⟨hn, _⟩
  · rcases hm with ⟨hm, _⟩ | ⟨_, hmk⟩
    · exact hA.2 m hm n hn hd
    · have hn2 := hA.1 n hn
      have hmn := Nat.le_of_dvd (by omega : 0 < n) hd
      omega
  · have hm2 : 2 ≤ m := hm.elim (fun h => hA.1 m h.1) (fun h => (hP m h.1).two_le)
    exact ((Nat.Prime.dvd_iff_eq (hP n hn) (show m ≠ 1 by omega)).mp hd).symm

/-- Optimize over subsets of the union of the challenger and a finite prime sample.
The resulting primitive set dominates the sample in every upper tail. -/
theorem find_dominating {A P : Finset ℕ} (hA : Primitive ↑A)
    (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    ∃ B : Finset ℕ, Primitive ↑B ∧ (∑ n ∈ A, f n) ≤ (∑ n ∈ B, f n) ∧
      ∀ k : ℕ, (∑ p ∈ P with k < p, f p) ≤ ∑ n ∈ B with k < n, f n := by
  classical
  let C := (A ∪ P).powerset.filter fun S : Finset ℕ => Primitive ↑S
  have hAC : A ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hA⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C (fun S => ∑ n ∈ S, f n) ⟨A, hAC⟩
  obtain ⟨hBsub, hBprim⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hBprim, hmax A hAC, fun k => ?_⟩
  let L := B.filter fun n => n ≤ k
  let H := P.filter fun p => k < p
  have hLC : L ∪ H ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, mixed_primitive hBprim hP k⟩
    exact Finset.union_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.mem_powerset.mp hBsub))
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_right)
  have hd : Disjoint L H := by
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    exact (not_lt_of_ge (Finset.mem_filter.mp hn).2) (Finset.mem_filter.mp hn').2
  have hmax' : (∑ n ∈ L ∪ H, f n) ≤ ∑ n ∈ B, f n := hmax _ hLC
  rw [Finset.sum_union hd] at hmax'
  have hpart := Finset.sum_filter_add_sum_filter_not B (fun n => k < n) f
  simp only [not_lt] at hpart
  change (∑ p ∈ H, f p) ≤ _
  change _ + (∑ n ∈ L, f n) = _ at hpart
  linarith only [hmax', hpart]

def ratio (h u : ℝ) (n : ℕ) :=
  (Real.log (n : ℝ) + h) / (Real.log (n : ℝ) + u)

private theorem ratio_pos {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 < ratio h u 2 :=
  div_pos (add_pos_of_pos_of_nonneg (log_pos (le_refl 2)) hh)
    (add_pos_of_pos_of_nonneg (log_pos (le_refl 2)) hu)

private theorem ratio_step {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (k : ℕ) (hk : 2 ≤ k) :
    ratio h u k ≤ ratio h u (k + 1) := by
  have hk' := log_pos hk
  have hk1 := log_pos (show 2 ≤ k + 1 by omega)
  have hu' := hh.trans hu
  have hl : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast Nat.le_succ k)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

private theorem ratio_mul {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    {n : ℕ} (hn : 2 ≤ n) : ratio h u n * w h n = w u n := by
  have hn' : 0 < n := by omega
  have hl := log_pos hn
  unfold ratio w
  field_simp

/-- Finite comparison with a uniform lower bound for the new gap. -/
theorem shift_gap {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u)
    {A P : Finset ℕ} (hA : Primitive ↑A) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ B : Finset ℕ, Primitive ↑B ∧
      ratio h u 2 * ((∑ n ∈ A, w h n) - ∑ p ∈ P, w h p) ≤
        (∑ n ∈ B, w u n) - ∑ p ∈ P, w u p := by
  obtain ⟨B, hB, hmax, htail⟩ := find_dominating hA hP (w h)
  have hu' := hh.trans hu
  have hp2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (hP p hp).two_le
  have hgap := weighted_gap B P (w h) (ratio h u) hB.1 hp2 (ratio_step hh hu) htail
  have heq (S : Finset ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
      (∑ n ∈ S, ratio h u n * w h n) = ∑ n ∈ S, w u n :=
    Finset.sum_congr rfl fun n hn => ratio_mul hh hu' (hs n hn)
  rw [heq B hB.1, heq P hp2] at hgap
  exact ⟨B, hB, le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hmax le_rfl) (ratio_pos hh hu').le) hgap⟩

private theorem finite_sum (h : ℝ) (A : Finset ℕ) :
    F h (A : Set ℕ) = ∑ n ∈ A, w h n := by
  unfold F
  rw [tsum_fintype]
  exact Finset.sum_finset_coe (w h) A

/-- A strict gain always has a finite witness, even though the definition
allows arbitrary primitive sets. A positive real `tsum` forces convergence. -/
theorem finite_witness {h : ℝ} (hh : 0 ≤ h) :
    BeatsPrimes h ↔ ∃ A : Finset ℕ, Primitive ↑A ∧ piSum h < ∑ n ∈ A, w h n := by
  constructor
  · rintro ⟨A, hA, ha⟩
    have hpi : 0 ≤ piSum h :=
      tsum_nonneg fun p : primes => (w_pos hh (primes_primitive.1 p p.property)).le
    have hs : Summable (fun n : A => w h n.val) := by
      by_contra hn
      have hzero : F h A = 0 := tsum_eq_zero_of_not_summable hn
      exact (not_lt_of_ge hpi) (ha.trans_eq hzero)
    have ht : Tendsto (fun S : Finset A => ∑ n ∈ S, w h n.val) atTop (𝓝 (F h A)) :=
      hs.hasSum
    obtain ⟨S, hS⟩ := (ht.eventually (lt_mem_nhds ha)).exists
    let e : A ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : ∀ n ∈ S.map e, n ∈ A := by
      intro n hn
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hn
      exact a.property
    refine ⟨S.map e, ⟨fun n hn => hA.1 n (hsub n hn),
      fun m hm n hn => hA.2 m (hsub m hm) n (hsub n hn)⟩, ?_⟩
    rw [Finset.sum_map]
    exact hS
  · rintro ⟨A, hA, ha⟩
    exact ⟨↑A, hA, by rwa [finite_sum]⟩

/-- Relative openness follows from one finite witness and continuity on
the nonnegative half-line. -/
theorem open_of_continuous (hc : ContinuousOn piSum (Set.Ici 0)) :
    IsOpen {h : Set.Ici (0 : ℝ) | BeatsPrimes h.val} := by
  refine isOpen_iff_mem_nhds.mpr fun h hh => ?_
  obtain ⟨A, hA, ha⟩ := (finite_witness h.property).mp hh
  have hc₁ : Continuous (fun u : Set.Ici (0 : ℝ) => piSum u.val) :=
    continuousOn_iff_continuous_restrict.mp hc
  have hc₂ : Continuous (fun u : Set.Ici (0 : ℝ) => ∑ n ∈ A, w u.val n) := by
    refine continuous_finset_sum _ fun n hn => ?_
    have hn2 := hA.1 n hn
    have hn' : 0 < n := by omega
    have hl := log_pos hn2
    unfold w
    refine continuous_const.div (continuous_const.mul (continuous_const.add continuous_subtype_val)) ?_
    intro u
    have hu : 0 ≤ u.val := u.property
    positivity
  refine Filter.mem_of_superset ((isOpen_lt hc₁ hc₂).mem_nhds (x := h) ha) fun u hu => ?_
  exact (finite_witness u.property).mpr ⟨A, hA, hu⟩

/-- Take a finite prime sample accurate at the new shift. At the old shift
its sum is bounded by the full prime sum, so the old gap suffices. -/
theorem upward_of_summable {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u)
    (hs : Summable (fun p : primes => w h p.val))
    (hs' : Summable (fun p : primes => w u p.val)) (hw : BeatsPrimes h) :
    BeatsPrimes u := by
  have hu' := hh.trans hu
  obtain ⟨A, hA, ha⟩ := (finite_witness hh).mp hw
  have hr := ratio_pos hh hu'
  have hgap := mul_pos hr (sub_pos.mpr ha)
  have ht : Tendsto (fun S : Finset primes => ∑ p ∈ S, w u p.val) atTop (𝓝 (piSum u)) :=
    hs'.hasSum
  obtain ⟨S, hS⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self (piSum u) hgap))).exists
  let e : primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let P := S.map e
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.property
  have hP₁ : (∑ p ∈ P, w h p) ≤ piSum h := by
    unfold P
    rw [Finset.sum_map]
    exact hs.sum_le_tsum S fun p _ => (w_pos hh (primes_primitive.1 p p.property)).le
  have hP₂ : piSum u - ratio h u 2 * ((∑ n ∈ A, w h n) - piSum h) < ∑ p ∈ P, w u p := by
    unfold P
    rw [Finset.sum_map]
    exact hS
  obtain ⟨B, hB, hb⟩ := shift_gap hh hu hA hP
  refine (finite_witness hu').mpr ⟨B, hB, ?_⟩
  linarith only [hP₂, hb, mul_le_mul_of_nonneg_left hP₁ hr.le]

end Interval
end Farhi
