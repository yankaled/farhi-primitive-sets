import Farhi.CrossLog

/-!
# Summing the prime-power errors

Beyond 15 we allow all odd integers. The resulting error coefficients
are bounded by consecutive differences of `1 / (4 * (2*k + 15))`.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

def small : Finset ℕ := {3, 5, 7, 11, 13}

theorem small_prime {p : ℕ} (hp : p ∈ small) : p.Prime := by
  simp only [small, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_mem {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hlt : p < 17) :
    p ∈ small := by
  have h : ∀ n : Fin 17, n.val.Prime → n.val ≠ 2 → n.val ∈ small := by decide
  exact h ⟨p,hlt⟩ hp hne

def R (t : ℝ) := (∑ p ∈ small, err p t) + decay 5.66 t * (1/60)

private def coeff (k : ℕ) := 1 / (4 * (2 * (k : ℝ) + 15))

private theorem coeff_diff (k : ℕ) : 0 ≤ coeff k - coeff (k+1) := by
  unfold coeff
  apply sub_nonneg.mpr
  push_cast
  gcongr
  linarith

private theorem coeff_sum (s : Finset ℕ) :
    (∑ k ∈ s, (coeff k - coeff (k+1))) ≤ 1 / 60 := by
  let N := s.sup id + 1
  have hs : s ⊆ range N := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => coeff_diff i)) ?_
  rw [sum_range_sub']
  apply le_trans (sub_le_self _ (show 0 ≤ coeff N by unfold coeff; positivity))
  norm_num [coeff]

private def idx (p : ℕ) := (p-17) / 2

private theorem idx_eq {p : ℕ} (hp : p.Prime) (hle : 17 ≤ p) :
    p = 2 * idx p + 17 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  unfold idx
  omega

private theorem log_large {p : ℕ} (hle : 17 ≤ p) : 2.83 ≤ Real.log p := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 17) (by exact_mod_cast hle))
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 17) 1 4
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem single_large {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) (hle : 17 ≤ p) :
    loss (q p t) ≤ decay 5.66 t * (coeff (idx p) - coeff (idx p + 1)) := by
  refine le_trans (loss_large hp ht (log_large hle)) ?_
  have hcoef : ∀ k : ℕ, 1 / (2 * (2*(k : ℝ)+17) * (2*(k : ℝ)+17-1))
      ≤ coeff k - coeff (k+1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := by positivity
    have hp : 0 < 2*(k : ℝ)+17-1 := by linarith
    unfold coeff
    push_cast
    field_simp
    nlinarith
  have he : (p : ℝ) = 2*(idx p : ℝ)+17 := by exact_mod_cast idx_eq hp hle
  rw [he, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hcoef (idx p)) (Real.exp_pos _).le

private theorem large_sum {t : ℝ} (ht : 0 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 17 ≤ p) :
    (∑ p ∈ s, loss (q p t)) ≤ decay 5.66 t * (1 / 60) := by
  have hinj : Set.InjOn idx s := by
    intro p hp r hr he
    obtain ⟨h₁,h₂⟩ := hs p hp
    obtain ⟨h₃,h₄⟩ := hs r hr
    exact (idx_eq h₁ h₂).trans (by rw [he, ← idx_eq h₃ h₄])
  have hbound := mul_le_mul_of_nonneg_left (coeff_sum (s.image idx))
    (show 0 ≤ decay 5.66 t from (Real.exp_pos _).le)
  rw [sum_image hinj, mul_sum] at hbound
  apply le_trans _ hbound
  exact sum_le_sum fun p hp => single_large ht (hs p hp).1 (hs p hp).2

theorem loss_sum_le {t : ℝ} (ht : 0 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) : (∑ p ∈ s, loss (q p t)) ≤ R t := by
  unfold R
  rw [← sum_filter_add_sum_filter_not s (fun p => p < 17)]
  apply add_le_add
  · have hsub : s.filter (fun p => p < 17) ⊆ small := by
      intro p hp
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      exact small_mem (hs p h).1 (hs p h).2 h'
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · exact sum_le_sum fun p hp => loss_small (small_prime (hsub hp)) ht
    · intro p hp _
      have h := small_prime hp
      exact le_trans (loss_nonneg (q_pos h t).le (q_lt h ht)) (loss_small h ht)
  · apply large_sum ht
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1, le_of_not_gt h'⟩

end Farhi.Cross
