import Farhi.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# The prime series at nonnegative shifts

On `2 ^ k ≤ p < 2 ^ (k + 1)`, the ratio of `w 0 p` to `log p` is at most
`1 / (2 ^ k * (k * log 2)^2)`. The primorial bound controls the sum of
`log p` in the block. Thus a convergent multiple of the reciprocal-square
series bounds the sums over blocks, uniformly in the shift.
-/

noncomputable section
open Finset
namespace Farhi

private theorem log_primes_le (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    (∑ p ∈ s, Real.log (p : ℝ)) ≤ N * Real.log 4 := by
  calc
    _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hP, hN⟩ := hs p hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hN), hP⟩
      · intro p hp _
        exact (log_pos (mem_filter.mp hp).2.two_le).le
    _ = Real.log (primorial N : ℝ) := by
      rw [primorial, Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2.pos.ne'
    _ ≤ Real.log ((4 : ℝ) ^ N) := by
      apply Real.log_le_log
      · exact_mod_cast primorial_pos N
      · exact_mod_cast primorial_le_four_pow N
    _ = _ := Real.log_pow 4 N

private def majorant (k : ℕ) :=
  (2 * Real.log 4 / (Real.log 2)^2) * (1 / (k : ℝ)^2)

private theorem majorant_summable : Summable majorant :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (2 * Real.log 4 / (Real.log 2)^2)

private theorem majorant_nonneg (k : ℕ) : 0 ≤ majorant k := by
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold majorant
  positivity

private theorem block_le (s : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = k) :
    (∑ p ∈ s, w 0 p) ≤ majorant k := by
  let D := (2 : ℝ)^k * (k * Real.log 2)^2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  calc
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) / D := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP, hK⟩ := hs p hp
      have hpos := log_pos hP.two_le
      have hpk : (2 : ℝ)^k ≤ p := by
        rw [← hK]
        exact_mod_cast Nat.pow_log_le_self 2 hP.ne_zero
      have hl : k * Real.log 2 ≤ Real.log p := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpk
      calc
        _ = Real.log (p : ℝ) / (p * (Real.log p)^2) := by
          have hp' := hP.pos
          unfold w
          rw [add_zero]
          field_simp
        _ ≤ _ := by unfold D; gcongr
    _ = (∑ p ∈ s, Real.log (p : ℝ)) / D := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ ((↑(2 ^ (k+1) : ℕ) : ℝ) * Real.log 4) / D := by
      refine div_le_div_of_nonneg_right (log_primes_le s _ ?_) hD.le
      intro p hp
      obtain ⟨hP, hK⟩ := hs p hp
      rw [← hK]
      exact ⟨hP, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le⟩
    _ = majorant k := by
      unfold majorant D
      push_cast
      rw [pow_succ]
      field_simp

private theorem finite_primes_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, w 0 p) ≤ ∑' k, majorant k := by
  let t := s.image (Nat.log 2)
  have hmem : ∀ p ∈ s, Nat.log 2 p ∈ t := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmem (w 0)]
  refine le_trans (sum_le_sum ?_) (majorant_summable.sum_le_tsum t fun k _ => majorant_nonneg k)
  intro k hk
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  have hpos : 0 < Nat.log 2 p := by
    have h := Nat.log_mono_right (b := 2) (hs p hp).two_le
    exact lt_of_lt_of_le (by decide : 0 < Nat.log 2 2) h
  apply block_le _ _ hpos
  intro q hq
  obtain ⟨hqs, hqk⟩ := mem_filter.mp hq
  exact ⟨hs q hqs, hqk⟩

/-- The prime series converges for every nonnegative shift. -/
theorem prime_summable {h : ℝ} (hh : 0 ≤ h) : Summable (fun p : primes => w h p.val) := by
  refine summable_of_sum_le (c := ∑' k, majorant k)
    (fun p => (w_pos hh (Nat.Prime.two_le p.property)).le) ?_
  intro s
  calc
    _ ≤ ∑ p ∈ s, w 0 p.val := by
      exact sum_le_sum fun p _ => w_anti le_rfl hh (Nat.Prime.two_le p.property)
    _ = ∑ p ∈ s.image Subtype.val, w 0 p := by
      rw [sum_image Subtype.val_injective.injOn]
    _ ≤ _ := by
      apply finite_primes_le
      intro p hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property

/-- Uniform domination by the unshifted prime series gives continuity at zero too. -/
theorem prime_continuous : ContinuousOn piSum (Set.Ici 0) := by
  refine continuousOn_tsum (f := fun (p : primes) h => w h p.val) ?_ (prime_summable le_rfl) ?_
  · intro p
    unfold w
    refine continuousOn_const.div (continuousOn_const.mul
      (continuousOn_const.add continuousOn_id)) ?_
    intro h hh
    have hP : p.val.Prime := p.property
    have hl := log_pos hP.two_le
    have hp := hP.pos
    have hh' : 0 ≤ h := hh
    positivity
  · intro p h hh
    have hP : p.val.Prime := p.property
    rw [Real.norm_of_nonneg (w_pos hh hP.two_le).le]
    exact w_anti le_rfl hh hP.two_le

/-- The single term indexed by 2 witnesses strict decrease. -/
theorem prime_strict : StrictAntiOn piSum (Set.Ici 0) := by
  intro h hh u hu hlt
  exact Summable.tsum_lt_tsum (i := (⟨2, Nat.prime_two⟩ : primes))
    (fun p => w_anti hh hlt.le (Nat.Prime.two_le p.property))
    (w_strictAnti hh hlt Nat.prime_two.two_le) (prime_summable hu) (prime_summable hh)

theorem crossing (ha : 1 < piSum 0.78) (hb : piSum 0.90 < 1) :
    ∃ t, 0.78 < t ∧ t < 0.90 ∧ piSum t = 1 := by
  have hc : ContinuousOn piSum (Set.Icc 0.78 0.90) :=
    prime_continuous.mono (fun x hx => le_trans (by norm_num : (0 : ℝ) ≤ 0.78) hx.1)
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Ioo' (by norm_num : (0.78 : ℝ) ≤ 0.90) hc ⟨hb, ha⟩
  exact ⟨t, ht.1, ht.2, he⟩

theorem crossing_unique {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht' : piSum t = 1) (hu' : piSum u = 1) : t = u :=
  prime_strict.injOn ht hu (ht'.trans hu'.symm)


/-- The terms indexed by 2 and 3 already exceed one. -/
theorem prime_zero_gt : 1 < piSum 0 := by
  have h2 : Real.log 2 < 7 / 10 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < (101 / 100)^70)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  have h3 : Real.log 3 < 28 / 25 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
      (by norm_num : (3 : ℝ)^5 ≤ 2 ^ 8)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have h2' : 1 / (2 * (7 / 10)) ≤ w 0 2 := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold w
    rw [add_zero]
    push_cast
    gcongr
  have h3' : 1 / (3 * (28 / 25)) ≤ w 0 3 := by
    have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    unfold w
    rw [add_zero]
    push_cast
    gcongr
  let p : primes := ⟨2, Nat.prime_two⟩
  let q : primes := ⟨3, Nat.prime_three⟩
  have hpq : p ≠ q := fun hp => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val hp)
  have h := (prime_summable (le_refl 0)).sum_le_tsum {p, q}
    (fun r _ => (w_pos le_rfl (Nat.Prime.two_le r.property)).le)
  rw [sum_pair hpq] at h
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 / (2 * (7 / 10)) + 1 / (3 * (28 / 25)))
    ((add_le_add h2' h3').trans h)

open Filter Topology

/-- Arbitrarily large shifts make the prime sum arbitrarily small. -/
theorem prime_tendsto_zero : Tendsto piSum atTop (𝓝 0) := by
  have hdom : ∀ p : primes, ∀ h ∈ Set.Ici 0, ‖w h p.val‖ ≤ w 0 p.val := by
    intro p h hh
    have hP := Nat.Prime.two_le p.property
    rw [Real.norm_of_nonneg (w_pos hh hP).le]
    exact w_anti le_rfl hh hP
  have hlim : ∀ p : primes, Tendsto (fun h => w h p.val) atTop (𝓝 0) := by
    intro p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast Nat.Prime.pos p.property
    have h : Tendsto (fun h : ℝ => (p.val : ℝ) * (Real.log p.val + h)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop hp
    simpa only [w, one_div] using tendsto_inv_atTop_zero.comp h
  have h := tendstoUniformlyOn_tsum (f := fun (p : primes) h => w h p.val)
    (prime_summable le_rfl) hdom
  have h' := h.tendstoUniformlyOnFilter.mono_right
    (le_principal_iff.mpr (Ici_mem_atTop 0))
  refine h'.tendsto_of_eventually_tendsto (L := fun _ => (0 : ℝ))
    (Eventually.of_forall fun s => ?_) tendsto_const_nhds
  simpa using tendsto_finset_sum s (fun p _ => hlim p)

/-- A unique positive crossing exists independently of any numerical enclosure. -/
theorem crossing_exists_unique : ∃! t, 0 < t ∧ piSum t = 1 := by
  obtain ⟨b, hb, h0b⟩ := ((prime_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hc : ContinuousOn piSum (Set.Icc 0 b) :=
    prime_continuous.mono (fun _ h => h.1)
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' h0b hc ⟨hb, prime_zero_gt⟩
  exact ⟨t, ⟨ht.1, he⟩, fun _ hu => crossing_unique hu.1.le ht.1.le hu.2 he⟩

end Farhi
