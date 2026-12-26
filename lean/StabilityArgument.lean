import StabilityVisits
import Farhi.Pointwise

/- OmitPath -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Interval Finset
variable {C : ℕ → Space → ℕ} {t : ℝ}
theorem lower_ratio (m : Model C t) (hh : 0 ≤ h) (ht : h ≤ t)
    (S : Finset ℕ) (ha : Primitive ↑S) (a : ℕ) (hap : a.Prime) (ha' : a ∉ S) :
    ∑ n ∈ S, ratio t h n * prob.real (hits C n) ≤ piSum h - omission t h a := by
  let Q := insert a ((down S).filter Nat.Prime)
  let R := fun p => if p = a then ratio t h (2*p) else ratio t h p
  have hq : ∀ p ∈ Q, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hap
    exact (mem_filter.mp hp).2
  let E := fun n p => hits C n ∩ (C 1 ⁻¹' {p})
  have hme (n p : ℕ) : MeasurableSet (E n p) := by
    have he : hits C n = ⋃ k, C k ⁻¹' {n} := by ext; simp [hits]
    unfold E
    rw [he]
    exact (MeasurableSet.iUnion fun k => m.meas k (measurableSet_singleton _)).inter
      (m.meas 1 (measurableSet_singleton _))
  have hpart (n : ℕ) (hn : n ∈ S) :
      prob.real (hits C n) = ∑ p ∈ Q, prob.real (E n p) := by
    have hd : (Q : Set ℕ).PairwiseDisjoint (E n) := by
      intro p _ q _ hne
      exact Set.disjoint_left.mpr fun x hx hy => hne ((show C 1 x = p from hx.2).symm.trans hy.2)
    have hu : hits C n = ⋃ p ∈ Q, E n p := by
      refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
      intro x hx
      have hp := root_prime m x
      have hv := root_divides m n (ha.1 n hn) x hx
      have hle := Nat.le_of_dvd (by have := ha.1 n hn; omega : 0 < n) hv
      have hmem : C 1 x ∈ Q := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_down.mpr ⟨hp.two_le,n,hn,hle,hv⟩,hp⟩)
      exact Set.mem_iUnion₂.mpr ⟨_,hmem,hx,rfl⟩
    rw [hu]
    exact measureReal_biUnion_finset hd (fun p _ => hme n p)
  have hcol (p : ℕ) (hp : p ∈ Q) : ∑ n ∈ S, prob.real (E n p) ≤ w t p := by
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
    _ ≤ ∑ n ∈ S, ∑ p ∈ Q, R p * prob.real (E n p) := by
      refine sum_le_sum fun n hn => ?_
      rw [hpart n hn,mul_sum]
      refine sum_le_sum fun p hp => ?_
      rcases (E n p).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have hd := root_divides m n (ha.1 n hn) x hx.1
      rw [show C 1 x = p from hx.2] at hd
      have hpos := ha.1 n hn
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      unfold R
      split
      next he =>
        have hne : p ≠ n := fun h => ha' (he ▸ h.symm ▸ hn)
        have hlt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < n) hd) hne
        have hp2 := (hq p hp).two_le
        exact ratio_decreases hh ht _ _ (by omega) (by
          obtain ⟨z,hz⟩ := hd
          have hz' : 2 ≤ z := by
            by_contra! h
            interval_cases z <;> simp_all only [mul_zero,mul_one]
            omega
          rw [hz,mul_comm 2]
          exact Nat.mul_le_mul_left _ hz')
      exact ratio_decreases hh ht _ _ (hq p hp).two_le (Nat.le_of_dvd (by omega : 0 < n) hd)
    _ ≤ ∑ p ∈ Q, R p * w t p := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum]
      have h2 := (hq p hp).two_le
      apply mul_le_mul_of_nonneg_left (hcol p hp)
      unfold R
      split <;> exact (ratio_positive hh (hh.trans ht) (by omega)).le
    _ ≤ _ := by
      have he : ∑ p ∈ Q, R p * w t p = ∑ p ∈ Q, (w h p - if p = a then omission t h a else 0) := by
        refine sum_congr rfl fun p hp => ?_
        rw [← rescale hh (hh.trans ht) (hq p hp).two_le]
        by_cases hpa : p = a
        · subst p; simp only [R,if_true,omission]; ring
        · simp [R,hpa]
      rw [he,sum_sub_distrib,sum_ite_eq',if_pos (mem_insert_self _ _)]
      exact sub_le_sub (prime_finite_le hh hq) le_rfl
end Farhi.Jumps.Stable
end

/- Positive -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Interval Finset

theorem omitted (hh : 0 ≤ h) (ht : h ≤ threshold) (ha : Primitive A)
    (hp : p.Prime) (ho : p ∉ A) : F h A ≤ piSum h - omission threshold h p := by
  apply (finite_to_infinite ha (V := w h) (c := piSum h - omission threshold h p)
    (fun _ hn => (w_pos hh hn).le) ?_).2
  intro S hs
  apply le_trans _ (lower_ratio from_jumps hh ht S (primitive_subset ha hs) p hp (fun h => ho (hs h)))
  refine sum_le_sum fun n hn => ?_
  have hn' := ha.1 n (hs hn)
  rw [← rescale hh threshold_spec.nonneg hn']
  apply mul_le_mul_of_nonneg_left _ (ratio_positive hh threshold_spec.nonneg hn').le
  by_cases hpr : n.Prime
  · rw [← first_law n hpr]
    exact measureReal_mono (fun x hx => ⟨1,hx⟩) (measure_ne_top prob _)
  · exact (from_jumps.comp _ hn' hpr).le

theorem positive (hh : 0 ≤ h) (hlt : h < threshold) :
    0 < stability h := by
  have ht := threshold_spec
  obtain ⟨Y, hY⟩ := rough
  obtain ⟨δ, hδ, hb⟩ := positive_on_initial (f := omission threshold h) (P := fun p => 2 ≤ p)
    (fun _ hp => omission_pos hh hlt hp) Y
  have hp := prime_positive ht hh
  refine lt_of_lt_of_le (show 0 < min (δ / (2*piSum h)) 0.002 by positivity)
    (le_csInf (stability_nonempty h) ?_)
  rintro _ ⟨A,ha,hne,rfl⟩
  have hd := dist_pos ht hh ha hne
  by_cases hbig : ∀ p ∈ primes \ A, Y ≤ p
  · apply le_trans (min_le_right _ _)
    rw [le_div_iff₀ hd, dist_split ht hh ha, gap_split ht hh ha]
    have hu := (hY A ha hbig).2 h hh hlt.le
    linarith only [hu, weight_nonneg hh (below_primes A)]
  · push Not at hbig
    obtain ⟨p,hpm,hpY⟩ := hbig
    have he := omitted hh hlt.le ha (show Nat.Prime p from hpm.1) hpm.2
    have hδ' := hb p hpY (primes_primitive.1 _ hpm.1)
    have hd' : distanceSum h A ≤ 2*piSum h := by
      rw [dist_split ht hh ha]
      linarith only [weight_le_pi ht hh hlt.le (below_primes A),
        weight_le_pi ht hh hlt.le (comps_prim ha)]
    refine le_trans (min_le_left _ _) (le_trans (b := δ / distanceSum h A) ?_ ?_)
    · exact div_le_div_of_nonneg_left hδ.le hd hd'
    · exact div_le_div_of_nonneg_right (by linarith only [he,hδ']) hd.le

end Farhi.Jumps.Stable
end

/- Best -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

theorem crossing :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → η * F threshold (primes \ A) ≤ 1 - F threshold A) ∧
      (2 ∉ A → η * F threshold (primes ∩ A) ≤ 1 - F threshold A) := by
  obtain ⟨η,hη,_,h⟩ := cases_J
  refine ⟨η,hη,fun A ha => ?_⟩
  have ht := threshold_spec
  have hd := visit_bound ha ht.low.le
  have he := gap_split ht ht.nonneg ha
  have hs := prime_split ht ht.nonneg ha
  rw [ht.eq] at hs he
  exact ⟨fun h2 => by linarith only [hd, he, (h A ha).1 h2],
    fun h2 => by linarith only [hd, hs, he, (h A ha).2 h2]⟩

theorem layer_sharp (hh : 0 ≤ h) {k : ℝ} (hk : k ∈ lowerBounds (stabilityValues h)) :
    k ≤ (piSum h-1)/(piSum h+1) := by
  have ht := threshold_spec
  have hp := prime_positive ht hh
  have hl := Paper.ViaLayers.shifted_limit hh
  apply ge_of_tendsto ((hl.const_sub (piSum h)).div (hl.const_add (piSum h)) (by positivity))
  filter_upwards [eventually_gt_atTop 1] with m hm
  have ha := layer_primitive (zero_lt_one.trans hm)
  have hd := layer_disjoint hm
  have hne : layer m ≠ primes := by
    intro he
    exact Set.disjoint_left.mp hd (show 2 ∈ primes from Nat.prime_two) (he.symm ▸ Nat.prime_two)
  have he : distanceSum h (layer m) = piSum h + F h (layer m) := by
    rw [dist_split ht hh ha, sdiff_eq_left.mpr hd, sdiff_eq_left.mpr hd.symm]
    rfl
  have hu := hk (show (piSum h - F h (layer m)) / distanceSum h (layer m) ∈ stabilityValues h
    from ⟨layer m, ha, hne, rfl⟩)
  rwa [he] at hu

theorem near_comparison :
    ∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < threshold ∧ ∀ h ∈ Set.Icc h₀ threshold, ∀ A : Set ℕ,
    Primitive A → A ≠ primes → piSum h * F h (A \ primes) < F h (primes \ A) := by
  have ht := threshold_spec
  obtain ⟨η,hη,hη',hm⟩ := cases_J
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
  have hv := hc.trans_le (visit_bound ha le_rfl)
  refine (mul_lt_mul_of_pos_left hv hp').trans_le ?_
  by_cases h2 : 2 ∈ A
  · have hpi : piSum h ≤ 1+η := by
      have hle := hr h hh primes primes_primitive
      change piSum h ≤ (1+η)*piSum threshold at hle
      simpa only [ht.eq, mul_one] using hle
    have he : piSum h * (1-η) ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_right hpi (show 0 ≤ 1-η by linarith), sq_nonneg η]
    refine (mul_le_mul_of_nonneg_left ((hm A ha).1 h2) hp'.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (weight_nonneg ht.nonneg hq) he).trans
      (weights_decrease ht hh₀ hh.2 hq)
  · have hle := hr h hh _ htA
    have hsum : J A + F h (primes ∩ A) ≤ 1 :=
      le_trans (add_le_add_right hle _) ((hm A ha).2 h2)
    have hx := mul_le_mul_of_nonneg_left hsum hp'.le
    have hy := mul_le_mul_of_nonneg_right hp (weight_nonneg hh₀ htA)
    linarith only [hx,hy,prime_split ht hh₀ ha]

theorem optimal_stability :
    ∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < threshold ∧ ∀ h ∈ Set.Icc h₀ threshold,
      IsGLB (stabilityValues h) ((piSum h-1)/(piSum h+1)) ∧
      (∀ A : Set ℕ, Primitive A → A ≠ primes →
        (piSum h-1)/(piSum h+1) < (piSum h-F h A)/distanceSum h A) := by
  have ht := threshold_spec
  obtain ⟨h₀,ha,hb,hc⟩ := near_comparison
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
  refine ⟨⟨?_, fun _ hk => layer_sharp hh₀ hk⟩, hstrict⟩
  rintro _ ⟨A,hA,hne,rfl⟩
  exact (hstrict A hA hne).le

/-- The stability theorem, including the two different losses at the crossing. -/
theorem theorem7 :
    (∀ h ∈ Set.Ico (0 : ℝ) threshold, 0 < stability h) ∧
    (∃ h₀ : ℝ, 0.78 < h₀ ∧ h₀ < threshold ∧ ∀ h ∈ Set.Icc h₀ threshold,
        stability h = (piSum h - 1)/(piSum h + 1) ∧
        stability h ∉ stabilityValues h) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → η * F threshold (primes \ A) ≤ 1 - F threshold A) ∧
      (2 ∉ A → η * F threshold (primes ∩ A) ≤ 1 - F threshold A)) := by
  refine ⟨fun _ hh => positive hh.1 hh.2, ?_,
    crossing⟩
  obtain ⟨h₀,ha,hb,hc⟩ := optimal_stability
  refine ⟨h₀,ha,hb,fun h hh => ?_⟩
  obtain ⟨hglb,hst⟩ := hc h hh
  have he : stability h = (piSum h-1)/(piSum h+1) :=
    (isGLB_csInf (stability_nonempty h) ⟨_,hglb.1⟩).unique hglb
  refine ⟨he, ?_⟩
  rintro ⟨A,hA,hne,heq⟩
  exact (hst A hA hne).ne (heq.trans he).symm

end Farhi.Jumps.Stable
end

/- PointLimits -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

theorem single (hh : 0 ≤ h) (ha : Primitive A) (hn : n ∈ A) : w h n ≤ F h A :=
  ((Paper.ViaLayers.theorem1 hh).1 _ ha).le_tsum ⟨n,hn⟩
    (fun a _ => (w_pos hh (ha.1 _ a.property)).le)

theorem stability_gap (hh : 0 ≤ h) (ht : h < threshold) (ha : Primitive A) (hne : A ≠ primes) :
    stability h * distanceSum h A ≤ piSum h - F h A := by
  have hb : BddBelow (stabilityValues h) := by
    refine ⟨0,?_⟩
    rintro _ ⟨B,hb,hne,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (weight_le_pi threshold_spec hh ht.le hb))
      (dist_pos threshold_spec hh hb hne).le
  rw [← le_div_iff₀ (dist_pos threshold_spec hh ha hne)]
  exact csInf_le hb (show (piSum h - F h A) / distanceSum h A ∈ stabilityValues h from ⟨A,ha,hne,rfl⟩)

variable {B : ℕ → Set ℕ}

theorem below (hh : 0 ≤ h) (ht : h < threshold) (ha : ∀ j, Primitive (B j))
    (hl : Tendsto (fun j => F h (B j)) atTop (𝓝 (piSum h))) : Pointwise B primes := by
  intro n
  by_cases hn : 2 ≤ n
  · have hp := theorem7.1 _ ⟨hh,ht⟩
    have hg := mul_pos hp (w_pos hh hn)
    filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
    by_contra ne
    have hne : B j ≠ primes := by intro e; exact ne (by rw [e])
    have he : w h n ≤ distanceSum h (B j) := by
      rw [dist_split threshold_spec hh (ha j)]
      by_cases hm : n ∈ B j
      · have hnp : n ∉ primes := fun h => ne (iff_of_true hm h)
        exact le_add_of_nonneg_of_le (weight_nonneg hh (below_primes _))
          (single hh (comps_prim (ha j)) ⟨hm,hnp⟩)
      have hnp : n ∈ primes := by by_contra h; exact ne (iff_of_false hm h)
      exact le_add_of_le_of_nonneg (single hh (below_primes _) ⟨hnp,hm⟩)
        (weight_nonneg hh (comps_prim (ha j)))
    exact hj.not_ge (le_sub_comm.mp ((mul_le_mul_of_nonneg_left he hp.le).trans
      (stability_gap hh ht (ha j) hne)))
  exact Eventually.of_forall fun j => iff_of_false
    (fun hm => hn ((ha j).1 _ hm)) (fun hm => hn (primes_primitive.1 _ hm))
end Farhi.Jumps.Stable
end

/- PointCross -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {h : ℝ} {x : Space}
theorem loss_at_member {f g : ℕ → ℝ} {B : Set ℕ}
    (hf : Summable (fun n : B => f n.val)) (hg : Summable (fun n : B => g n.val))
    (hle : ∀ n ∈ B, f n ≤ g n) {n : ℕ} (hn : n ∈ B) :
    g n - f n ≤ (∑' m : B, g m.val) - ∑' m : B, f m.val := by
  rw [← hg.tsum_sub hf]
  exact (hg.sub hf).le_tsum (⟨n, hn⟩ : B) (fun m _ => sub_nonneg.mpr (hle m m.property))

variable {A : ℕ → Set ℕ}
theorem above (hlt : threshold < h)
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 1)) :
    Pointwise A ∅ := by
  have ht := threshold_spec
  intro n
  by_cases hn : 2 ≤ n
  · have hg := sub_pos.mpr (w_strictAnti ht.nonneg hlt hn)
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
    refine iff_of_false (fun hmem => ?_) (Set.notMem_empty n)
    obtain ⟨hs, hu, _⟩ :=
      Argument.upper_at_or_below from_jumps ht.nonneg le_rfl (ha j)
    have hs' := (Paper.ViaLayers.theorem1 (ht.nonneg.trans hlt.le)).1 (A j) (ha j)
    have hcost := loss_at_member (f := w h) (g := w threshold) hs' hs
      (fun m hm => w_anti ht.nonneg hlt.le ((ha j).1 m hm)) hmem
    change w threshold n - w h n ≤ F threshold (A j) - F h (A j) at hcost
    rw [ht.eq] at hu
    change 1 - (w threshold n - w h n) < F h (A j) at hj
    linarith only [hcost, hu, hj]
  exact Eventually.of_forall fun j =>
    iff_of_false (fun h => hn ((ha j).1 n h)) (Set.notMem_empty n)


theorem nonprime (ha : ∀ j, Primitive (A j))
    (hl : Tendsto (fun j => F threshold (A j)) atTop (𝓝 1))
    (hc : ¬n.Prime) : ∀ᶠ j in atTop, n ∉ A j := by
  by_cases hn : 2 ≤ n
  · have ht := threshold_spec
    have hg := sub_pos.mpr (w_strictAnti (by norm_num : (0:ℝ) ≤ 0.78) ht.low hn)
    filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
    intro hm
    have hb := comps_prim (ha j)
    have hx := loss_at_member (f := w threshold) (g := w 0.78)
      ((Paper.ViaLayers.theorem1 ht.nonneg).1 _ hb)
      ((Paper.ViaLayers.theorem1 (by norm_num : (0:ℝ) ≤ 0.78)).1 _ hb)
      (fun k hk => w_anti (by norm_num) ht.low.le (hb.1 _ hk)) (n:=n) ⟨hm,hc⟩
    change w 0.78 n - w threshold n ≤ F 0.78 (A j \ primes) - F threshold (A j \ primes) at hx
    have hu : J (A j) + F threshold (primes ∩ A j) ≤ 1 := by
      obtain ⟨η,hη,_,hh⟩ := cases_J
      by_cases h2 : 2 ∈ A j
      · have hs := prime_split ht ht.nonneg (ha j)
        rw [ht.eq] at hs
        linarith only [hs,(hh _ (ha j)).1 h2,mul_nonneg hη.le (weight_nonneg ht.nonneg (below_primes (A j)))]
      linarith only [(hh _ (ha j)).2 h2,mul_nonneg hη.le (weight_nonneg ht.nonneg (present_prim (A j)))]
    have hs := weight_split ht ht.nonneg (ha j) primes
    rw [Set.inter_comm] at hs
    change 1 - (w 0.78 n - w threshold n) < F threshold (A j) at hj
    linarith only [hx,hu,visit_bound (ha j) le_rfl,hs,hj]
  exact Eventually.of_forall fun j hm => hn ((ha j).1 _ hm)

theorem agreement (ha : ∀ j, Primitive (A j))
    (hl : Tendsto (fun j => F threshold (A j)) atTop (𝓝 1))
    (hp : n.Prime) : ∀ᶠ j in atTop, n ∈ A j ↔ 2 ∈ A j := by
  obtain ⟨η,hη,he⟩ := theorem7.2.2
  have ht := threshold_spec
  have hg := mul_pos hη (w_pos ht.nonneg hp.two_le)
  filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self _ hg))] with j hj
  constructor
  · intro hn
    by_contra h2
    have hx := single ht.nonneg (present_prim (A j)) (n:=n) ⟨hp,hn⟩
    exact hj.not_ge (le_sub_comm.mp ((mul_le_mul_of_nonneg_left hx hη.le).trans ((he _ (ha j)).2 h2)))
  · intro h2
    by_contra hn
    have hx := single ht.nonneg (below_primes (A j)) (n:=n) ⟨hp,hn⟩
    exact hj.not_ge (le_sub_comm.mp ((mul_le_mul_of_nonneg_left hx hη.le).trans ((he _ (ha j)).1 h2)))
end Farhi.Jumps.Stable
end

/- Classify -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {h : ℝ} {x : Space}
variable {A : ℕ → Set ℕ}
theorem at_crossing
    (ha : ∀ j, Primitive (A j)) (hlim : Tendsto (fun j => F threshold (A j)) atTop (𝓝 1))
    {B : Set ℕ} (hb : Pointwise A B) : B = primes ∨ B = ∅ := by
  have char (n : ℕ) : n ∈ B ↔ n.Prime ∧ 2 ∈ B := by
    by_cases hp : n.Prime
    · obtain ⟨j, hn, h₂, he⟩ :=
        ((hb n).and ((hb 2).and (agreement ha hlim hp))).exists
      exact hn.symm.trans (he.trans (h₂.trans (and_iff_right hp).symm))
    obtain ⟨j, hn, he⟩ := ((hb n).and (nonprime ha hlim hp)).exists
    exact iff_of_false (fun h => he (hn.mpr h)) (fun h => hp h.1)
  by_cases h₂ : 2 ∈ B
  · exact Or.inl (Set.ext fun n => (char n).trans (and_iff_left h₂))
  · exact Or.inr (Set.ext fun n => by simp [char n, h₂])


theorem corollary8 {h : ℝ} (hh : 0 ≤ h) (B : Set ℕ) :
    (∃ A : ℕ → Set ℕ, (∀ j, Primitive (A j)) ∧
      Tendsto (fun j => F h (A j)) atTop (𝓝 (max (piSum h) 1)) ∧ Pointwise A B) ↔
      (h ≤ threshold ∧ B = primes) ∨ (threshold ≤ h ∧ B = ∅) := by
  have hlo (hle : h ≤ threshold) : 1 ≤ piSum h := by
    rw [← threshold_spec.eq]
    exact prime_strict.antitoneOn hh threshold_spec.nonneg hle
  have hhi (hle : threshold ≤ h) : piSum h ≤ 1 := by
    rw [← threshold_spec.eq]
    exact prime_strict.antitoneOn threshold_spec.nonneg hh hle
  constructor
  · rintro ⟨A, ha, hlim, hp⟩
    rcases lt_trichotomy h threshold with hlt | heq | hgt
    · rw [max_eq_left (hlo hlt.le)] at hlim
      exact Or.inl ⟨hlt.le, hp.unique (below hh hlt ha hlim)⟩
    · subst h
      rw [threshold_spec.eq, max_self] at hlim
      simpa only [le_refl, true_and] using at_crossing ha hlim hp
    · rw [max_eq_right (hhi hgt.le)] at hlim
      exact Or.inr ⟨hgt.le, hp.unique (above hgt ha hlim)⟩
  · rintro (⟨hle, rfl⟩ | ⟨hle, rfl⟩)
    · rw [max_eq_left (hlo hle)]
      exact ⟨fun _ => primes, fun _ => primes_primitive, tendsto_const_nhds,
        fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
    · rw [max_eq_right (hhi hle)]
      refine ⟨fun j => layer (j+1),fun j => layer_primitive (by omega),
        (Paper.ViaLayers.shifted_limit hh).comp (tendsto_add_atTop_nat 1),?_⟩
      intro n
      filter_upwards [eventually_gt_atTop (ArithmeticFunction.cardFactors n)] with j hj
      refine iff_of_false (fun he => ?_) (Set.notMem_empty n)
      change ArithmeticFunction.cardFactors n = j+1 at he
      omega

/-- Any pointwise convergent subsequence obeys the same restriction. -/
theorem subsequence {h : ℝ} (hh : 0 ≤ h) {A : ℕ → Set ℕ}
    (ha : ∀ j, Primitive (A j))
    (hlim : Tendsto (fun j => F h (A j)) atTop (𝓝 (max (piSum h) 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {B : Set ℕ} (hb : Pointwise (A ∘ φ) B) :
    (h ≤ threshold ∧ B = primes) ∨ (threshold ≤ h ∧ B = ∅) :=
  (corollary8 hh B).mp
    ⟨A ∘ φ, fun j => ha (φ j), hlim.comp hφ.tendsto_atTop, hb⟩


end Farhi.Jumps.Stable
end

#print axioms Farhi.Jumps.Stable.lower_ratio
#print axioms Farhi.Jumps.Stable.omitted
#print axioms Farhi.Jumps.Stable.positive
#print axioms Farhi.Jumps.Stable.crossing
#print axioms Farhi.Jumps.Stable.layer_sharp
#print axioms Farhi.Jumps.Stable.near_comparison
#print axioms Farhi.Jumps.Stable.optimal_stability
#print axioms Farhi.Jumps.Stable.theorem7
#print axioms Farhi.Jumps.Stable.single
#print axioms Farhi.Jumps.Stable.stability_gap
#print axioms Farhi.Jumps.Stable.below
#print axioms Farhi.Jumps.Stable.loss_at_member
#print axioms Farhi.Jumps.Stable.above
#print axioms Farhi.Jumps.Stable.nonprime
#print axioms Farhi.Jumps.Stable.agreement
#print axioms Farhi.Jumps.Stable.at_crossing
#print axioms Farhi.Jumps.Stable.corollary8
#print axioms Farhi.Jumps.Stable.subsequence
