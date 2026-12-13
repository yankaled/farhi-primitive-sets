import Farhi.Lower
import Farhi.Upper

/-!
# Sharp lower bounds above arbitrary cutoffs

Apply the universal lower bound at a much larger shift. The finitely
many terms below the cutoff tend to zero as the shift grows, and each
remaining term is at most its value at the original shift.
-/

noncomputable section
open Finset Filter Topology

namespace Farhi

private theorem low_vanishes (X : ℕ) :
    Tendsto (fun H : ℝ => ∑ n ∈ Ico 2 X, w H n) atTop (𝓝 0) := by
  have hterm (n : ℕ) (hn : n ∈ Ico 2 X) :
      Tendsto (fun H : ℝ => w H n) atTop (𝓝 0) := by
    have hn2 := (Finset.mem_Ico.mp hn).1
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have he : Tendsto (fun H : ℝ => (n:ℝ)*(Real.log n + H)) atTop atTop :=
      (tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hp
    exact tendsto_const_nhds.div_atTop he
  simpa using tendsto_finset_sum (Ico 2 X) hterm

/-- Above any threshold, finite primitive sets have translated sums exceeding
any prescribed number strictly below one. -/
theorem high_challenger {h c : ℝ} (hh : 0 ≤ h) (hc : c < 1) (X : ℕ) :
    ∃ S : Finset ℕ, Primitive ↑S ∧ (∀ n ∈ S, X ≤ n) ∧ c < ∑ n ∈ S, w h n := by
  by_contra hn
  obtain ⟨H, hH, hlow⟩ := ((eventually_ge_atTop h).and
    ((low_vanishes X).eventually (gt_mem_nhds (sub_pos.mpr hc)))).exists
  have hH₀ := hh.trans hH
  let M := c + ∑ n ∈ Ico 2 X, w H n
  have hM : M < 1 := by
    change (∑ n ∈ Ico 2 X, w H n) < 1 - c at hlow
    unfold M
    linarith
  refine hM.not_ge (lower_one hH₀ ?_)
  intro A hA
  apply finite_to_infinite hA (fun n hn => (w_pos hH₀ hn).le)
  intro S hS
  let T := S.filter fun n => X ≤ n
  let L := S.filter fun n => ¬ X ≤ n
  have hT : Primitive ↑T := primitive_subset hA (fun _ hm => hS (Finset.mem_filter.mp hm).1)
  have hhigh : (∑ n ∈ T, w h n) ≤ c :=
    le_of_not_gt (fun ht => hn ⟨T, hT, fun _ hm => (Finset.mem_filter.mp hm).2, ht⟩)
  have hlo : L ⊆ Ico 2 X := by
    intro n h
    obtain ⟨hnS, hnX⟩ := Finset.mem_filter.mp h
    exact Finset.mem_Ico.mpr ⟨hA.1 n (hS hnS), not_le.mp hnX⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => X ≤ n)]
  exact add_le_add
    ((Finset.sum_le_sum (s := T) fun n h => w_anti hh hH (hT.1 n h)).trans hhigh)
    (Finset.sum_le_sum_of_subset_of_nonneg hlo
      fun _ hm _ => (w_pos hH₀ (Finset.mem_Ico.mp hm).1).le)

/-- A finite challenger can approach one strictly from below. At a large
enough cutoff, no single summand can overshoot the prescribed interval. -/
theorem high_challenger_below {h c : ℝ} (hh : 0 ≤ h) (hc : c < 1) (X : ℕ) :
    ∃ S : Finset ℕ, Primitive ↑S ∧ (∀ n ∈ S, X ≤ n) ∧
      c < (∑ n ∈ S, w h n) ∧ (∑ n ∈ S, w h n) < 1 := by
  rcases lt_or_ge c 0 with hc₀ | hc₀
  · exact ⟨∅, by simp [Primitive], by simp, by simpa using hc₀, by simp⟩
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - c := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((1 - c) * Real.log 2))
  have hsmall (n : ℕ) (hn : 2 ≤ n) (hn' : N ≤ n) : w h n < 1 - c := by
    have h₁ := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn')
    have h₂ := (div_lt_iff₀ (by positivity)).mp h₁
    have h₃ : Real.log 2 ≤ Real.log n + h :=
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn)).trans (le_add_of_nonneg_right hh)
    have hp := log_pos hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold w
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ < (n:ℝ) * ((1 - c) * Real.log 2) := h₂
      _ ≤ (n:ℝ) * ((1 - c) * (Real.log n + h)) := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, ha, hw⟩ := high_challenger hh hc (max X N)
  let T := A.powerset.filter fun S : Finset ℕ => c < ∑ n ∈ S, w h n
  have hAT : A ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hw⟩
  obtain ⟨S, hS, hs⟩ := Finset.exists_min_image T Finset.card ⟨A, hAT⟩
  obtain ⟨hsub, hgt⟩ := Finset.mem_filter.mp hS
  have hSA := Finset.mem_powerset.mp hsub
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hgt
    exact hc₀.not_gt hgt
  obtain ⟨n, hn⟩ := hne
  have hremove : (∑ m ∈ S.erase n, w h m) ≤ c := by
    by_contra! h
    have hmem : S.erase n ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hSA), h⟩
    exact (Finset.card_erase_lt_of_mem hn).not_ge (hs _ hmem)
  refine ⟨S, primitive_subset hA hSA, fun m hm => le_trans (le_max_left _ _) (ha m (hSA hm)),
    hgt, ?_⟩
  have hlast := hsmall n (hA.1 n (hSA hn)) (le_trans (le_max_right _ _) (ha n (hSA hn)))
  rw [← Finset.sum_erase_add _ _ hn]
  linarith only [hlast, hremove]

end Farhi
