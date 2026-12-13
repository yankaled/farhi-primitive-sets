import Farhi.CrossRemainder

/-!
# A pointwise prime-sum enclosure

Taking logarithms of finite Euler products isolates the higher prime
powers. The estimates in this module pass those comparisons to the limit.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

private theorem series_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, q p t) atTop (𝓝 (primeSeries t)) := by
  let f : ℕ → ℝ := fun p => q p t
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hs : Summable (primes.indicator f) := hf.indicator primes
  have he : primeSeries t = ∑' p, primes.indicator f p := tsum_subtype primes f
  rw [he]
  apply hs.hasSum.tendsto_sum_nat.congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [Nat.primesBelow, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ primes from hp), if_pos hp]
  · rw [Set.indicator_of_notMem (show p ∉ primes from hp), if_neg hp]

private theorem log_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow.erase 2, -Real.log (1 - q p t))
      atTop (𝓝 (Real.log (oddZ t))) := by
  apply ((oddZ_product ht).log (oddZ_pos ht).ne').congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [Real.log_prod]
  · exact sum_congr rfl fun p _ => Real.log_inv _
  · intro p hp
    have hP := Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2
    exact (inv_pos.mpr (sub_pos.mpr (q_lt hP ht))).ne'

private theorem remainder_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow.erase 2, loss (q p t))
      atTop (𝓝 (Real.log (oddZ t) - (primeSeries t - q 2 t))) := by
  apply ((log_lim ht).sub ((series_lim ht).sub_const (q 2 t))).congr'
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h2 := Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_two⟩
  have he := sum_erase_add N.primesBelow (fun p => q p t) h2
  rw [← he, add_sub_cancel_right, ← sum_sub_distrib]
  rfl

theorem prime_lower {t : ℝ} (ht : 0 < t) :
    q 2 t + Real.log (oddZ t) - R t ≤ primeSeries t := by
  have h : Real.log (oddZ t) - (primeSeries t - q 2 t) ≤ R t := by
    refine le_of_tendsto (remainder_lim ht) (Eventually.of_forall fun N =>
      loss_sum_le ht _ ?_)
    intro p hp
    obtain ⟨hne, h⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primesBelow h, hne⟩
  linarith

theorem prime_upper {t : ℝ} (ht : 0 < t) :
    primeSeries t ≤ q 2 t + Real.log (oddZ t) - q 3 t ^ 2 / 2 := by
  have h : q 3 t ^ 2 / 2 ≤ Real.log (oddZ t) - (primeSeries t - q 2 t) := by
    refine ge_of_tendsto (remainder_lim ht) ?_
    filter_upwards [eventually_gt_atTop 3] with N hN
    have h3 : 3 ∈ N.primesBelow.erase 2 := mem_erase.mpr
      ⟨by decide, Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_three⟩⟩
    refine le_trans (loss_lower (q_pos Nat.prime_three t).le (q_lt Nat.prime_three ht))
      (single_le_sum (f := fun p => loss (q p t)) ?_ h3)
    intro p hp
    have hP := Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2
    exact loss_nonneg (q_pos hP t).le (q_lt hP ht)
  linarith

end Farhi.Cross
