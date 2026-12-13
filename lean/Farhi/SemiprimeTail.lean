import Farhi.Semiprime
import Farhi.PrimeTail

/-!
# The semiprime mass over a rough set

For a sufficiently large prime `p`, assign to it the two edges into
each `p * q` with `q ≥ p`, counting squares only once. The total is
strictly below the translated prime weight, uniformly in the finite
set of primes `q`.
-/

noncomputable section
open Finset
namespace Farhi

theorem pair_le_weight {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hpq : p ≤ q) (hbp : 1000 ≤ Real.log p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.90) :
    Kernel.pairEdge p q ≤ 1.005 * w t p * (Real.log p / (q * (Real.log p + Real.log q))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hbq : 1000 ≤ Real.log q := hbp.trans (Real.log_le_log hp' (by exact_mod_cast hpq))
  have hs : 0 < Real.log p + Real.log q := by linarith
  have hs' : 0 < Real.log p + Real.log q - 1 := by linarith
  have hw : 0 < Real.log p + t := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hp' hq')
  calc
    _ ≤ 1.001 / (Real.log p + Real.log q - 1) :=
      Kernel.pair_edge_bound hp hp2 hq (hp2.trans_le hpq) hbp hbq
    _ ≤ 1.002 / (Real.log p + Real.log q) := by
      rw [div_le_div_iff₀ hs' hs]
      linarith
    _ ≤ _ := by
      unfold w
      field_simp
      linarith

theorem semiprimeTail : ∃ Y : ℕ, ∀ p ≥ Y, Nat.Prime p → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ p ≤ q) → ∀ t : ℝ, 0 ≤ t → t ≤ 0.90 →
      ∑ q ∈ S, (Kernel.E p (p*q) + (if p = q then 0 else Kernel.E q (q*p))) ≤
        (0.99 : ℝ) * w t p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1000)
  refine ⟨max 3 N, ?_⟩
  intro p hp hprime S hS t ht ht'
  have hp2 : 2 < p := by omega
  have hbp : 1000 ≤ Real.log p := by
    have h := hN.trans_le (show (N : ℝ) ≤ p by exact_mod_cast (by omega : N ≤ p))
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr h).le
  have hs := ChebyshevTail.finite_prime_tail hprime (by linarith) S hS
  have hw := w_pos ht hprime.two_le
  calc
    _ ≤ ∑ q ∈ S, 1.005 * w t p * (Real.log p / (q * (Real.log p + Real.log q))) :=
      sum_le_sum fun q hq =>
        pair_le_weight hprime hp2 (hS q hq).1 (hS q hq).2 hbp ht ht'
    _ ≤ 1.005 * w t p * 0.98 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by linarith

end Farhi
