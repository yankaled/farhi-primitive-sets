import Farhi.Crossing
import Farhi.RootFlow

/-!
# Sharp translated Erdős sums on primitive sets

The threshold is defined by the equation for the prime series. We use
sets of naturals with every member at least 2. The public statement includes
summability of every series, existence of the least upper bound, the exact
equality cases, and the set of shifts for which some set beats the primes.
-/
noncomputable section
namespace Farhi

/-- The unique shift where the prime sum is one. -/
def threshold : ℝ := Classical.choose crossing_enclosed

theorem threshold_spec : Root threshold := by
  obtain ⟨hl, hu, he⟩ := Classical.choose_spec crossing_enclosed
  exact ⟨hl, hu, he⟩

theorem threshold_unique {t : ℝ} (ht : 0 ≤ t) : piSum t = 1 ↔ t = threshold :=
  ⟨fun he => crossing_unique ht threshold_spec.nonneg he threshold_spec.eq,
    fun he => he.symm ▸ threshold_spec.eq⟩

/-- Sharp translated Erdős inequality, least upper bound, and all equality cases. -/
theorem sharp_erdos_sums {h : ℝ} (hh : 0 ≤ h) :
    (∀ A : Set ℕ, Primitive A → Summable (fun n : A => w h n.val)) ∧
    IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ F h A = y} (max (piSum h) 1) ∧
    (∀ A : Set ℕ, Primitive A → (F h A = max (piSum h) 1 ↔ h ≤ threshold ∧ A = primes)) ∧
    ((∃ A : Set ℕ, Primitive A ∧ piSum h < F h A) ↔ threshold < h) :=
  threshold_spec.sharp hh

/-- Farhi's exceptional set is the open ray above the crossing. -/
theorem farhi_interval :
    {h : ℝ | 0 ≤ h ∧ ∃ A : Set ℕ, Primitive A ∧ piSum h < F h A} =
      Set.Ioi threshold := by
  ext h
  exact ⟨fun hh => (sharp_erdos_sums hh.1).2.2.2.mp hh.2, fun he =>
    ⟨threshold_spec.nonneg.trans he.le,
      (sharp_erdos_sums (threshold_spec.nonneg.trans he.le)).2.2.2.mpr he⟩⟩

/-- Above the crossing, every primitive set has a strictly better competitor. -/
theorem no_maximizer {h : ℝ} (hh : threshold < h) {A : Set ℕ} (ha : Primitive A) :
    ∃ B : Set ℕ, Primitive B ∧ F h A < F h B := by
  have h0 := threshold_spec.nonneg.trans hh.le
  obtain ⟨_, ⟨hu,hl⟩, he, _⟩ := sharp_erdos_sums h0
  by_contra hn
  have hb : F h A ∈ upperBounds (values h) := by
    rintro _ ⟨B, hB, rfl⟩
    exact le_of_not_gt fun h => hn ⟨B, hB, h⟩
  exact hh.not_ge (((he A ha).mp (le_antisymm (hu ⟨A, ha, rfl⟩) (hl hb))).1)

end Farhi
