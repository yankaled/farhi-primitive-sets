import Paper.Allocate
import Farhi.HighLayers

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Chain

def legal (m n : ℕ) := ∃ p : ℕ, p.Prime ∧ n = m*p

/-- One row of a possibly deficient flow. Mass left over after making
all allocations follows the legal fallback multiplier two. -/
theorem row {A : Set ℝ} (ha : MeasurableSet A) (m : ℕ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, 0 < f i → legal m i)
    (hb : ∀ S : Finset ℕ, ∑ i ∈ S, f i ≤ μ.real A) :
    ∃ Y : ℝ → ℕ, Measurable Y ∧ (∀ x, legal m (Y x)) ∧
      ∀ i, f i ≤ μ.real (A ∩ Y ⁻¹' {i}) := by
  classical
  obtain ⟨E,hm,he,hd,hv,hp⟩ := pieces ha hf hb
  let Y := fun x => if h : ∃ j, x ∈ E j then h.choose else m*2
  have mem (i : ℕ) : E i ⊆ Y ⁻¹' {i} := by
    intro x hx
    change Y x = i
    have h : ∃ j, x ∈ E j := ⟨i,hx⟩
    unfold Y
    rw [dif_pos h]
    exact by_contra fun hn => disjoint_left.mp (hd hn) h.choose_spec hx
  refine ⟨Y,?_,?_,fun i => (hv i).symm.trans_le (measureReal_mono (subset_inter (he i) (mem i)))⟩
  · apply measurable_to_countable
    intro x
    have heq (i : ℕ) : Y ⁻¹' {i} = E i ∪ (if m*2 = i then (⋃ j, E j)ᶜ else ∅) := by
      ext y
      constructor
      · intro hy
        change Y y = i at hy
        unfold Y at hy
        split at hy
        · next h => exact Or.inl (hy ▸ h.choose_spec)
        · next h => right; rw [if_pos hy]; simpa using h
      · rintro (h|h)
        · exact mem i h
        · split at h
          · next he =>
            change Y y = i
            have hn : ¬∃ j, y ∈ E j := by simpa using h
            rw [show Y y = m*2 by simp [Y,hn],he]
          · exact h.elim
    rw [heq]
    exact (hm _).union (by split; exact (MeasurableSet.iUnion hm).compl; exact MeasurableSet.empty)
  · intro x
    unfold Y
    split
    · next h => exact hs _ (hp _ ⟨x,h.choose_spec⟩)
    · exact ⟨2,Nat.prime_two,rfl⟩

def f (m n : ℕ) : ℝ :=
  if m = 1 then (if n.Prime then w threshold n else 0) else Root.routed threshold m n
def budget (m : ℕ) : ℝ :=
  if m = 1 then 1 else capacity (Root.routed threshold) (w threshold) m

theorem nn (m n : ℕ) : 0 ≤ f m n := by
  unfold f
  split
  · split
    · next h => exact (w_pos threshold_spec.nonneg h.two_le).le
    · exact le_rfl
  · exact threshold_spec.routed_flow.nonneg m n

theorem supports (m n : ℕ) (h : 0 < f m n) : legal m n := by
  unfold f at h
  split at h
  · next he =>
    split at h
    · next hp => exact ⟨n,hp,by simp [he]⟩
    · exact (lt_irrefl _ h).elim
  · exact Root.routed_step _ h.ne'

theorem bounded {m : ℕ} (hm : 0 < m) (S : Finset ℕ) : ∑ n ∈ S, f m n ≤ budget m := by
  by_cases h : m = 1
  · simp only [f,budget,if_pos h,← Finset.sum_filter]
    exact (prime_finite_le threshold_spec.nonneg (fun _ hn => (Finset.mem_filter.mp hn).2)).trans_eq
      threshold_spec.eq
  · simp only [f,budget,if_neg h]
    exact threshold_spec.routed_flow.out_le (by omega) S

theorem supplies {n : ℕ} (hn : 2 ≤ n) :
    budget n ≤ ∑ m ∈ Finset.Icc 1 n, f m n := by
  have hne : n ≠ 1 := by omega
  rw [budget,if_neg hne,capacity]
  split
  · next hp =>
    apply le_trans _ (Finset.single_le_sum (f := fun m => f m n)
      (fun m _ => nn m n) (Finset.mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ n by omega)))
    simp [f,hp]
  · unfold incoming
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => f m n)
      (Finset.Icc_subset_Icc (by decide : 1 ≤ (2:ℕ)) (le_refl n)) (fun m _ _ => nn m n))
    exact Finset.sum_le_sum fun i hi => by
      have := (Finset.mem_Icc.mp hi).1
      simp [f,show i ≠ 1 by omega]
end Farhi.Paper.Chain
