import Paper.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! §8. The real Euler product at the transfer point. Analytic continuation
to a complex neighbourhood is a separate requirement. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper

def factor (z : ℝ) (p : OddPrime) :=
  (1-1/(p.val:ℝ)) ^ z / (1-z/(p.val:ℝ))
def P (z : ℝ) := (1/2:ℝ)^z * ∏' p, factor z p
def P2 := P 2
def extra (p : OddPrime) := 1 / ((p.val:ℝ)*(p.val-2:ℝ))

theorem P_one : P 1 = 1/2 := by
  have h (p : OddPrime) : factor 1 p = 1 := by
    have h3 := p3 p
    have h1 : 1/(p.val:ℝ) < 1 := (div_lt_one (by linarith : (0:ℝ)<p.val)).mpr (by linarith)
    rw [factor,rpow_one,div_self (sub_pos.mpr h1).ne']
  simp [P,h]

theorem at_two (p : OddPrime) : factor 2 p = 1 + extra p := by
  have h3 := p3 p
  have h1 : (0:ℝ) < p.val := by linarith
  have h2 : 0 < (p.val:ℝ)-2 := by linarith
  have h4 : 0 < 1-2/(p.val:ℝ) := sub_pos.mpr ((div_lt_one h1).mpr (by linarith))
  rw [factor,rpow_two,extra]
  field_simp
  ring

theorem extra_bounds (p : OddPrime) : 0 < extra p ∧ extra p ≤ (1/b)*term p := by
  have h3 := p3 p
  have h1 : (0:ℝ) < p.val := by linarith
  have h2 : 0 < (p.val:ℝ)-2 := by linarith
  have h4 : 0 < (p.val:ℝ)-1 := by linarith
  have hb := b_pos
  have hl : b ≤ log p.val := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith)
  unfold extra term
  constructor
  · positivity
  · field_simp
    nlinarith

theorem euler_two : Multipliable (factor 2) ∧ 0 < P2 := by
  have hs : Summable extra := (So_summable.mul_left (1/b)).of_nonneg_of_le
    (fun p => (extra_bounds p).1.le) (fun p => (extra_bounds p).2)
  have hm : Multipliable (factor 2) := by
    rw [funext at_two]
    exact Real.multipliable_one_add_of_summable hs
  have hp : 1 ≤ ∏' p, factor 2 p := by
    apply ge_of_tendsto' (show Tendsto (fun s : Finset OddPrime => ∏ p ∈ s, factor 2 p)
      atTop (𝓝 (∏' p, factor 2 p)) from hm.hasProd)
    intro s
    apply Finset.one_le_prod
    intro p _
    rw [at_two]
    exact le_add_of_nonneg_right (extra_bounds p).1.le
  refine ⟨hm,?_⟩
  unfold P2 P
  exact mul_pos (by positivity) (zero_lt_one.trans_le hp)
end Farhi.Paper
