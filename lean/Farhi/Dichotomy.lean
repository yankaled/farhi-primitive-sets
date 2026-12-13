import Farhi.StabilityBase
import Farhi.Mixed

/-! At the crossing a fixed fraction of the mass on one side of the
partition of the primes is missing. Which side depends only on 2. -/
noncomputable section
namespace Farhi
open Finset

variable {t h : ℝ} {A : Set ℕ}

theorem present_prim (A : Set ℕ) : Primitive (primes ∩ A) :=
  primitive_subset primes_primitive Set.inter_subset_left

theorem mixed_two_in (ht : Root t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.005 ∧ ∀ A : Set ℕ, Primitive A → 2 ∈ A →
      F 0.78 (A \ primes) ≤ (1-η) * F t (primes \ A) := by
  obtain ⟨Y,hY⟩ := large_missing ht
  obtain ⟨δ,hδ,hd⟩ := positive_on_initial (P := fun p : ℕ => p.Prime ∧ 2 < p)
    (f := fun p => Root.routed t p (p*2)) (fun p h => ht.routed_into_two h.1 h.2) Y
  let η := min δ 0.005
  have he : 0 < η := lt_min hδ (by norm_num)
  have he' : η ≤ 0.005 := min_le_right _ _
  refine ⟨η, he, he', ?_⟩
  intro A ha h2
  have hq := weight_nonneg ht.nonneg (below_primes A)
  by_cases hbig : ∀ p ∈ primes \ A, Y ≤ p
  · exact (hY A ha hbig 0.78 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [he']) hq)
  push Not at hbig
  obtain ⟨p,hpm,hpY⟩ := hbig
  have hp : p.Prime := hpm.1
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun hh => hpm.2 (hh ▸ h2))
  have hm := mixed_bound ht ha (P := {2}) (Q := {p})
    (fun r hr => (mem_singleton.mp hr).symm ▸ And.intro Nat.prime_two h2)
    (fun r hr => (mem_singleton.mp hr).symm ▸ And.intro hp hpm.2)
  rw [sum_singleton, sum_singleton] at hm
  have hη : η ≤ Root.routed t p (p*2) := (min_le_left _ _).trans (hd _ hpY ⟨hp,hp2⟩)
  have hsp := prime_split ht ht.nonneg ha
  rw [ht.eq] at hsp
  have hu : F t (primes \ A) ≤ 1 := by
    linarith only [hsp,weight_nonneg ht.nonneg (present_prim A)]
  linarith only [hsp,hm,hη,mul_le_of_le_one_right he.le hu]

theorem mixed_pair (ht : Root t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.005 ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → F 0.78 (A \ primes) ≤ (1-η) * F t (primes \ A)) ∧
      (2 ∉ A → F 0.78 (A \ primes) + (1+η) * F t (primes ∩ A) ≤ 1) := by
  obtain ⟨η,hη,hη',hin⟩ := mixed_two_in ht
  refine ⟨η,hη,hη',fun A ha => ⟨hin A ha,fun h2 => ?_⟩⟩
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (show 1+η ≤ 1.01 by linarith) (weight_nonneg ht.nonneg
      (present_prim A))) _) (mixed_two_out ht ha h2)

theorem crossing_dichotomy (ht : Root t) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → η * F t (primes \ A) ≤ 1 - F t A) ∧
      (2 ∉ A → η * F t (primes ∩ A) ≤ 1 - F t A) := by
  obtain ⟨η,hη,_,h⟩ := mixed_pair ht
  refine ⟨η,hη,fun A ha => ?_⟩
  have hd := weights_decrease ht (by norm_num : (0:ℝ) ≤ 0.78) ht.low.le (comps_prim ha)
  have he := gap_split ht ht.nonneg ha
  have hs := prime_split ht ht.nonneg ha
  rw [ht.eq] at hs he
  exact ⟨fun h2 => by linarith only [hd, he, (h A ha).1 h2],
    fun h2 => by linarith only [hd, hs, he, (h A ha).2 h2]⟩

/-- Simultaneous comparison on all subsets of the primes. -/
theorem near_ratio (ht : Root t) {η : ℝ} (he : 0 < η) :
    ∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < t ∧ ∀ h ∈ Set.Icc h₀ t, ∀ S : Set ℕ,
      Primitive S → F h S ≤ (1+η) * F t S := by
  let h₀ := max ((0.78+t)/2) (t-η*Real.log 2)
  have h₁ : 0.78 < h₀ := lt_of_lt_of_le (by linarith [ht.low]) (le_max_left _ _)
  have h₂ : h₀ < t := max_lt (by linarith [ht.low])
    (sub_lt_self _ (mul_pos he (Real.log_pos (by norm_num))))
  refine ⟨h₀,h₁,h₂,?_⟩
  intro h hh S hS
  have hh₀ : 0 ≤ h := by linarith [hh.1]
  have ht' := hh.2
  have hle : Interval.ratio t h 2 ≤ 1 + η := by
    unfold Interval.ratio
    push_cast
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have hmin : t-η*Real.log 2 ≤ h := (le_max_right _ _).trans hh.1
    linarith only [hmin, mul_nonneg he.le hh₀]
  have hs := (ht.sharp ht.nonneg).1 _ hS
  unfold F
  rw [← tsum_mul_left]
  refine ((ht.sharp hh₀).1 _ hS).tsum_le_tsum ?_ (hs.mul_left _)
  intro n
  have hn := hS.1 _ n.property
  rw [← rescale hh₀ ht.nonneg hn]
  exact mul_le_mul_of_nonneg_right ((ratio_decreases hh₀ ht' _ _ le_rfl hn).trans hle)
    (w_pos ht.nonneg hn).le

end Farhi
