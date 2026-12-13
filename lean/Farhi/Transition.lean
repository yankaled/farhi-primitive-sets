import Farhi.Interval
import Farhi.Witness

/-!
# The qualitative transition for the translated Erdős sum

Among nonnegative shifts, the set where the primes lose is nonempty,
relatively open, and upward closed. It is a strict upper ray if the
primes are optimal at shift zero.
-/

open Filter Topology
namespace Farhi

theorem beatsPrimes_open :
    IsOpen {h : Set.Ici (0 : ℝ) | BeatsPrimes h.val} :=
  Interval.open_of_continuous prime_continuous

theorem beatsPrimes_mono {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (hw : BeatsPrimes h) :
    BeatsPrimes u :=
  Interval.upward_of_summable hh hu (prime_summable hh) (prime_summable (hh.trans hu)) hw

/-- A fixed primitive competitor beats the primes at all sufficiently large shifts. -/
theorem fixed_challenger :
    ∃ A : Set ℕ, Primitive A ∧ ∀ᶠ h : ℝ in atTop, piSum h < F h A := by
  obtain ⟨A, hA, hw⟩ := eventually_large_gap 0
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hw] with h hh hg
  exact sub_pos.mp (pos_of_mul_pos_right hg hh.le)

theorem beatsPrimes_nonempty : {h : ℝ | 0 ≤ h ∧ BeatsPrimes h}.Nonempty := by
  obtain ⟨A, hA, hw⟩ := fixed_challenger
  obtain ⟨h, hh, hg⟩ := ((eventually_ge_atTop (0:ℝ)).and hw).exists
  exact ⟨h, hh, A, hA, hg⟩

theorem beatsPrimes_ordConnected : Set.OrdConnected {h : ℝ | 0 ≤ h ∧ BeatsPrimes h} := by
  constructor
  intro x hx y _ z hz
  exact ⟨hx.1.trans hz.1, beatsPrimes_mono hx.1 hz.1 hx.2⟩

private theorem lower_challenger {h : ℝ} (hh : 0 < h) (hw : BeatsPrimes h) :
    ∃ u, 0 ≤ u ∧ BeatsPrimes u ∧ u < h := by
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp beatsPrimes_open
  have hmem : h ∈ U := by
    change (⟨h, hh.le⟩ : Set.Ici (0:ℝ)) ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hw
  have he : ∀ᶠ u in 𝓝[<] h, u ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hmem)
  have hpos : ∀ᶠ u in 𝓝[<] h, 0 < u := (lt_mem_nhds hh).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ u in 𝓝[<] h, u < h := self_mem_nhdsWithin
  obtain ⟨u, hu, hu₀, hu₁⟩ := (he.and (hpos.and hlt)).exists
  refine ⟨u, hu₀.le, ?_, hu₁⟩
  change (⟨u, hu₀.le⟩ : Set.Ici (0:ℝ)) ∈ {s : Set.Ici (0:ℝ) | BeatsPrimes s.val}
  rw [← hpre]
  exact hu

/-- If the unshifted primes are optimal, the interval has an excluded left endpoint. -/
theorem strict_ray_of_optimal_zero (h0 : ¬ BeatsPrimes 0) :
    ∃ c : ℝ, 0 ≤ c ∧ {h : ℝ | 0 ≤ h ∧ BeatsPrimes h} = Set.Ioi c := by
  let S := {h : ℝ | 0 ≤ h ∧ BeatsPrimes h}
  have hs : S.Nonempty := beatsPrimes_nonempty
  have hl : ∀ x ∈ S, (0:ℝ) ≤ x := fun _ hx => hx.1
  have hb : BddBelow S := ⟨0, hl⟩
  exact ⟨sInf S, le_csInf hs hl, by
    apply Set.ext
    intro h
    constructor
    · rintro ⟨hh, hw⟩
      have hpos : 0 < h := lt_of_le_of_ne hh fun he => h0 (he.symm ▸ hw)
      obtain ⟨u, hu, hw', hlt⟩ := lower_challenger hpos hw
      exact lt_of_le_of_lt (csInf_le hb (show u ∈ S from ⟨hu, hw'⟩)) hlt
    · intro hh
      obtain ⟨u, hu, hlt⟩ := exists_lt_of_csInf_lt hs hh
      exact ⟨hu.1.trans hlt.le, beatsPrimes_mono hu.1 hlt.le hu.2⟩⟩

/-- An unconditional interval description restricted to nonnegative shifts. -/
theorem qualitative_transition :
    ∃ c : ℝ, ∀ h : ℝ, 0 ≤ h → (BeatsPrimes h ↔ c < h) := by
  by_cases h0 : BeatsPrimes 0
  · exact ⟨-1, fun h hh => ⟨fun _ => by linarith, fun _ => beatsPrimes_mono le_rfl hh h0⟩⟩
  obtain ⟨c, _, he⟩ := strict_ray_of_optimal_zero h0
  refine ⟨c, fun h hh => ?_⟩
  change BeatsPrimes h ↔ h ∈ Set.Ioi c
  rw [← he]
  exact ⟨fun hw => ⟨hh, hw⟩, fun hw => hw.2⟩

end Farhi
