import Farhi.Dichotomy
import Farhi.Main

/-! Exact stability constant near the transition, with nonattainment. -/
noncomputable section
namespace Farhi

variable {t : ℝ}

theorem near_comparison (ht : Root t) :
    ∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < t ∧ ∀ h ∈ Set.Icc h₀ t, ∀ A : Set ℕ,
    Primitive A → A ≠ primes → piSum h * F h (A \ primes) < F h (primes \ A) := by
  obtain ⟨η,hη,hη',hm⟩ := mixed_pair ht
  obtain ⟨h₀,h₁,h₂,hr⟩ := near_ratio ht hη
  refine ⟨h₀,h₁,h₂,?_⟩
  intro h hh A ha hne
  have hh₀ : 0 ≤ h := by linarith [hh.1]
  have hb := comps_prim ha
  have hq := below_primes A
  have hp := pi_ge_one ht hh₀ hh.2
  have hp' := prime_positive ht hh₀
  have htA := present_prim A
  rcases (A \ primes).eq_empty_or_nonempty with hem | hnon
  · have he : F h (A \ primes) = 0 := by simp [hem,F]
    have hu := dist_pos ht hh₀ ha hne
    rw [dist_split ht hh₀ ha, he, add_zero] at hu
    rwa [he,mul_zero]
  have hc := weights_decrease_strict ht (by norm_num : (0:ℝ) ≤ 0.78)
    (h₁.trans_le hh.1) hb hnon
  refine (mul_lt_mul_of_pos_left hc hp').trans_le ?_
  by_cases h2 : 2 ∈ A
  · have hpi : piSum h ≤ 1+η := by
      have hle := hr h hh primes primes_primitive
      change piSum h ≤ (1+η)*piSum t at hle
      simpa only [ht.eq, mul_one] using hle
    have he : piSum h * (1-η) ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_right hpi (show 0 ≤ 1-η by linarith), sq_nonneg η]
    refine (mul_le_mul_of_nonneg_left ((hm A ha).1 h2) hp'.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (weight_nonneg ht.nonneg hq) he).trans
      (weights_decrease ht hh₀ hh.2 hq)
  · have hle := hr h hh _ htA
    have hsum : F 0.78 (A \ primes) + F h (primes ∩ A) ≤ 1 :=
      le_trans (add_le_add_right hle _) ((hm A ha).2 h2)
    have hx := mul_le_mul_of_nonneg_left hsum hp'.le
    have hy := mul_le_mul_of_nonneg_right hp (weight_nonneg hh₀ htA)
    linarith only [hx,hy,prime_split ht hh₀ ha]

theorem optimal_stability (ht : Root t) :
    ∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < t ∧ ∀ h ∈ Set.Icc h₀ t,
      IsGLB (stabilityValues h) ((piSum h-1)/(piSum h+1)) ∧
      (∀ A : Set ℕ, Primitive A → A ≠ primes →
        (piSum h-1)/(piSum h+1) < (piSum h-F h A)/distanceSum h A) := by
  obtain ⟨h₀,ha,hb,hc⟩ := near_comparison ht
  refine ⟨h₀,ha,hb,?_⟩
  intro h hh
  have hh₀ : 0 ≤ h := by linarith [hh.1]
  have hp := prime_positive ht hh₀
  have hstrict : ∀ A : Set ℕ, Primitive A → A ≠ primes →
      (piSum h-1)/(piSum h+1) < (piSum h-F h A)/distanceSum h A := by
    intro A hA hne
    rw [div_lt_div_iff₀ (by positivity) (dist_pos ht hh₀ hA hne),
      dist_split ht hh₀ hA, gap_split ht hh₀ hA]
    linarith only [hc h hh A hA hne]
  refine ⟨⟨?_, fun _ hk => stability_le ht hh₀ hk⟩, hstrict⟩
  rintro _ ⟨A,hA,hne,rfl⟩
  exact (hstrict A hA hne).le

/-- The stability theorem, including the two different losses at the crossing. -/
theorem sharp_stability :
    (∀ h ∈ Set.Ico (0 : ℝ) threshold, 0 < stability h) ∧
    (∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < threshold ∧ ∀ h ∈ Set.Icc h₀ threshold,
        stability h = (piSum h - 1)/(piSum h + 1) ∧
        stability h ∉ stabilityValues h) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → η * F threshold (primes \ A) ≤ 1 - F threshold A) ∧
      (2 ∉ A → η * F threshold (primes ∩ A) ≤ 1 - F threshold A)) := by
  refine ⟨fun _ hh => positive_stability threshold_spec hh.1 hh.2, ?_,
    crossing_dichotomy threshold_spec⟩
  obtain ⟨h₀,ha,hb,hc⟩ := optimal_stability threshold_spec
  refine ⟨h₀,ha,hb,fun h hh => ?_⟩
  obtain ⟨hglb,hst⟩ := hc h hh
  have he : stability h = (piSum h-1)/(piSum h+1) :=
    (isGLB_csInf (stability_nonempty h) ⟨_,hglb.1⟩).unique hglb
  refine ⟨he, ?_⟩
  rintro ⟨A,hA,hne,heq⟩
  exact (hst A hA hne).ne (heq.trans he).symm

end Farhi
