import Farhi.Main

/-! Constructing literal random chains on the unit interval. The finite
row inequalities only give a subflow. Allocate each required part of
a row and route any excess along a legal edge. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Farhi.Paper.Chain

def μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure μ where
  measure_univ := by simp [μ, Real.volume_Ioc]
instance : NoAtoms μ := by unfold μ; infer_instance

theorem segment {A : Set ℝ} (ha : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ μ.real A) :
    ∃ x : ℝ, μ.real (A ∩ Set.Ioc 0 x) = r := by
  have hc : ContinuousOn (fun x : ℝ => μ.real (A ∩ Set.Ioc 0 x)) (Set.Icc 0 1) := by
    have hi : IntegrableOn (A.indicator (1 : ℝ → ℝ)) (Set.Icc 0 1) μ :=
      ((integrable_const (1 : ℝ)).indicator ha).integrableOn
    apply (intervalIntegral.continuousOn_primitive hi).congr
    intro x _
    dsimp only
    rw [integral_indicator_one ha,measureReal_restrict_apply ha]
  have he : μ.real (A ∩ Set.Ioc 0 1) = μ.real A := by
    rw [μ,measureReal_restrict_apply (ha.inter measurableSet_Ioc),measureReal_restrict_apply ha]
    simp [inter_assoc]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc zero_le_one hc
    (show r ∈ Set.Icc (μ.real (A ∩ Set.Ioc 0 0)) (μ.real (A ∩ Set.Ioc 0 1)) by
      simp [he,hr,hb])
  exact ⟨x,hx⟩

/-- Given a measurable state event and any row of nonnegative required
masses, split the event into disjoint measurable pieces. -/
theorem pieces {A : Set ℝ} (ha : MeasurableSet A) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ S : Finset ℕ, ∑ i ∈ S, f i ≤ μ.real A) :
    ∃ E : ℕ → Set ℝ, (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ A) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧ (∀ i, μ.real (E i) = f i) ∧
      (∀ i, (E i).Nonempty → 0 < f i) := by
  let R := fun n => ∑ i ∈ Finset.range n, f i
  let cut := fun r : ℝ => if h : 0 ≤ r ∧ r ≤ μ.real A then (segment ha h.1 h.2).choose else 0
  let x := fun n => cut (R n)
  have hx (n : ℕ) : μ.real (A ∩ Set.Ioc 0 (x n)) = R n := by
    have he : 0 ≤ R n ∧ R n ≤ μ.real A := ⟨Finset.sum_nonneg fun i _ => hf i, hb _⟩
    simp only [x,cut,dif_pos he]
    exact (segment ha he.1 he.2).choose_spec
  let C := fun i => A ∩ Set.Ioc 0 (x i)
  let E := fun i => if 0 < f i then C (i+1) \ C i else ∅
  have hc (i : ℕ) : MeasurableSet (C i) := ha.inter measurableSet_Ioc
  have hR : Monotone R := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ => hf k
  have hs {i j : ℕ} (h : R i < R j) : C i ⊆ C j := by
    have he : x i ≤ x j := by
      by_contra! hn
      have hi : C j ⊆ C i := inter_subset_inter_right A (Set.Ioc_subset_Ioc_right hn.le)
      have hj := measureReal_mono (μ := μ) hi
      rw [show μ.real (C i) = R i from hx i, show μ.real (C j) = R j from hx j] at hj
      exact h.not_ge hj
    exact inter_subset_inter_right A (Set.Ioc_subset_Ioc_right he)
  have hdis {i j : ℕ} (h : i < j) : Disjoint (E i) (E j) := by
    unfold E
    split_ifs with hi hj <;> try simp
    by_cases he : i+1 = j
    · subst j
      exact disjoint_left.mpr fun _ hx hy => hy.2 hx.1
    by_cases hlt : R (i+1) < R j
    · exact disjoint_left.mpr fun _ ha hb => hb.2 (hs hlt ha.1)
    -- Equal cumulative weights need equal cuts. Remove any ambiguity
    -- by choosing an endpoint as a function of the cumulative weight.
    have hle := hR (show i+1 ≤ j by omega)
    have heq := le_antisymm hle (le_of_not_gt hlt)
    have hx' : x (i+1) = x j := by
      unfold x
      simp only [heq]
    have hh : C (i+1) = C j := by unfold C; rw [hx']
    exact disjoint_left.mpr fun _ ha hb => hb.2 (hh ▸ ha.1)
  refine ⟨E,?_,?_,fun i j hij => ?_,?_,?_⟩
  · intro i
    unfold E
    split
    · exact (hc _).diff (hc _)
    · exact MeasurableSet.empty
  · intro i
    unfold E
    split
    · exact Set.diff_subset.trans inter_subset_left
    · exact empty_subset _
  · rcases lt_or_gt_of_ne hij with hl|hl
    · exact hdis hl
    · exact (hdis hl).symm
  · intro i
    have he : R (i+1) = R i + f i := Finset.sum_range_succ f i
    unfold E
    by_cases hi : 0 < f i
    · rw [if_pos hi, measureReal_diff (hs (show R i < R (i+1) by linarith)) (hc i)]
      unfold C
      rw [hx,hx,he]
      ring
    · rw [if_neg hi,measureReal_empty]
      exact le_antisymm (hf i) (le_of_not_gt hi)
  · intro i hi
    by_contra hn
    simp [E,hn] at hi
end Farhi.Paper.Chain
