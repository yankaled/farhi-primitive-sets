import Farhi.HighLayers
import Farhi.Tail

/-!
# Distance from the primes and the best possible stability constant

The weighted symmetric difference is additive over the missing primes
and extra composites. High homogeneous layers are disjoint from the
primes, and their weights exceed every fixed number below one. They
force the stated upper bound on any uniform stability constant.
-/

noncomputable section
namespace Farhi

def distanceSum (h : ℝ) (A : Set ℕ) : ℝ := F h ((primes \ A) ∪ (A \ primes))

def stabilityValues (h : ℝ) : Set ℝ :=
  {v | ∃ A : Set ℕ, Primitive A ∧ A ≠ primes ∧ (piSum h - F h A) / distanceSum h A = v}

variable {t h : ℝ} {A B : Set ℕ}

theorem weight_union (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hb : Primitive B)
    (hd : Disjoint A B) : F h (A ∪ B) = F h A + F h B :=
  Summable.tsum_union_disjoint (f := w h) hd ((ht.sharp hh).1 _ ha) ((ht.sharp hh).1 _ hb)

theorem weight_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (B : Set ℕ) :
    F h A = F h (A \ B) + F h (A ∩ B) := by
  have h := weight_union ht hh (primitive_subset ha (Set.diff_subset (t := B)))
    (primitive_subset ha Set.inter_subset_left) Set.disjoint_sdiff_inter
  rwa [Set.diff_union_inter] at h

theorem dist_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) :
    distanceSum h A = F h (primes \ A) + F h (A \ primes) := by
  apply weight_union ht hh (primitive_subset primes_primitive Set.diff_subset)
    (primitive_subset ha Set.diff_subset)
  exact Set.disjoint_left.mpr (fun _ hp hA => hp.2 hA.1)

theorem prime_split (ht : Root t) (hh : 0 ≤ h) (_ha : Primitive A) :
    piSum h = F h (primes \ A) + F h (primes ∩ A) :=
  weight_split ht hh primes_primitive A

theorem gap_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) :
    piSum h - F h A = F h (primes \ A) - F h (A \ primes) := by
  have hA := weight_split ht hh ha primes
  rw [Set.inter_comm] at hA
  linarith only [prime_split ht hh ha, hA]

theorem weight_nonneg (hh : 0 ≤ h) (ha : Primitive A) : 0 ≤ F h A :=
  tsum_nonneg fun n => (w_pos hh (ha.1 _ n.property)).le

theorem weight_pos (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hne : A.Nonempty) :
    0 < F h A := by
  obtain ⟨n,hn⟩ := hne
  exact (w_pos hh (ha.1 n hn)).trans_le
    (((ht.sharp hh).1 _ ha).le_tsum ⟨n,hn⟩ (fun a _ => (w_pos hh (ha.1 _ a.property)).le))

theorem dist_pos (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hne : A ≠ primes) :
    0 < distanceSum h A := by
  rw [dist_split ht hh ha]
  have hmiss : Primitive (primes \ A) := primitive_subset primes_primitive Set.diff_subset
  have hextra : Primitive (A \ primes) := primitive_subset ha Set.diff_subset
  by_cases hs : A ⊆ primes
  · obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp
      (fun hs' => hne (Set.Subset.antisymm hs hs'))
    exact add_pos_of_pos_of_nonneg (weight_pos ht hh hmiss ⟨p,hp,hp'⟩)
      (weight_nonneg hh hextra)
  · obtain ⟨n,hn,hn'⟩ := Set.not_subset.mp hs
    exact add_pos_of_nonneg_of_pos (weight_nonneg hh hmiss)
      (weight_pos ht hh hextra ⟨n,hn,hn'⟩)

theorem stability_le (ht : Root t) (hh : 0 ≤ h) {k : ℝ}
    (hk : k ∈ lowerBounds (stabilityValues h)) :
    k ≤ (piSum h - 1) / (piSum h + 1) := by
  have hp : 0 < piSum h := weight_pos ht hh primes_primitive ⟨2, Nat.prime_two⟩
  by_contra! hlt
  have hk₁ : -1 < k := by
    refine lt_trans ?_ hlt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hk₂ : 0 < 1 + k := by linarith
  have hc : (piSum h - k * piSum h) / (1 + k) < 1 := by
    rw [div_lt_iff₀ hk₂]
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  obtain ⟨m, hm, he⟩ := high_layer ht hh hc 1
  have ha := layer_primitive (zero_lt_one.trans hm)
  have hd := layer_disjoint hm
  have hne : layer m ≠ primes := by
    intro h
    exact Set.disjoint_left.mp hd (show 2 ∈ primes from Nat.prime_two) (h.symm ▸ Nat.prime_two)
  have hd' : distanceSum h (layer m) = piSum h + F h (layer m) := by
    rw [dist_split ht hh ha, sdiff_eq_left.mpr hd, sdiff_eq_left.mpr hd.symm]
    rfl
  have hb := hk (show (piSum h - F h (layer m)) / distanceSum h (layer m) ∈ stabilityValues h
    from ⟨layer m, ha, hne, rfl⟩)
  rw [le_div_iff₀ (dist_pos ht hh ha hne), hd'] at hb
  rw [div_lt_iff₀ hk₂] at he
  linarith only [hb, he]

end Farhi
