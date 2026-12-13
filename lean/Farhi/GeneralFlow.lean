import Farhi.TailCut
import Farhi.TailEstimate

/-!
# A flow inequality for arbitrary prescribed tails at two

For each vertex take the infimum of the arrival masses over finite
odd-prime cutoffs. Every finite antichain fits in some cutoff, so the
finite cut gives a uniform bound of one. All cutoffs have the same
explicit lower bound.
-/

noncomputable section
open Finset
namespace Farhi
open Transform

namespace Tails
variable {B D : ℕ → ℝ → ℝ}

def visit (B D : ℕ → ℝ → ℝ) (n : ℕ) := ⨅ N : ℕ, arrival B D (odds N) n

theorem visit_le (h : Tails B D) (n N : ℕ) : visit B D n ≤ arrival B D (odds N) n := by
  apply ciInf_le _ N
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact arrival_nonneg h (odds_valid i) _

theorem visit_cut (h : Tails B D) (S : Finset ℕ) (ha : Primitive (S : Set ℕ)) :
    ∑ n ∈ S, visit B D n ≤ 1 := by
  let N := (closure S).sup id
  have hs : ∀ n ∈ closure S, n.primeFactors ⊆ insert 2 (odds N) := by
    intro n hn p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hn' : n ≤ N := Finset.le_sup (f := id) hn
    have hp' := Nat.le_of_dvd (closure_pos hn) hd
    rw [odds_full]
    exact Kernel.mem_dirs.mpr ⟨hpr, by omega⟩
  exact (sum_le_sum fun n _ => visit_le h n N).trans (arrival_cut h (odds_valid N) ha hs)

theorem visit_lower (h : Tails B D) {n : ℕ} (hn : 2 ≤ n) {I : ℝ}
    (hi : Integral (lower B D n) I) : I ≤ (n : ℝ) * visit B D n := by
  have hn' : 0 < n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
  apply (div_le_iff₀' hpos).mp
  exact le_ciInf fun N => (div_le_iff₀' hpos).mpr (arrival_lower h N hn' hi)

end Tails

theorem general_flow {B D : ℕ → ℝ → ℝ} (h : Tails B D) :
    ∃ v : ℕ → ℝ, (∀ S : Finset ℕ, Primitive ↑S → ∑ n ∈ S, v n ≤ 1) ∧
    ∀ n : ℕ, 2 ≤ n →
      let e := n.factorization 2
      let l := Real.log n - (e : ℝ) * Real.log 2
      ∀ I : ℝ, Integral (fun t => decay l t * V (x t) *
        (D e t + l * (B e t - B (e+1) t / 2))) I → I ≤ n * v n :=
  ⟨Tails.visit B D, h.visit_cut, fun _ hn _ hi => h.visit_lower hn hi⟩

end Farhi
