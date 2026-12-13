import Farhi.ProductFlow
import Farhi.PrimeLocal
import Farhi.Composite
import Farhi.Extremal
import Farhi.Lower

/-! The analytic estimates give a specific flow, with quantitative slack at
edges 2 → 2p. The root equation fixes the total starting mass. -/

noncomputable section
namespace Farhi

structure Root (t : ℝ) : Prop where
  low : 0.78 < t
  high : t < 0.90
  eq : piSum t = 1

namespace Root
open Kernel Transform

variable {t : ℝ} (ht : Root t)

theorem pos (ht : Root t) : 0 < t := lt_trans (by norm_num) ht.low

theorem nonneg (ht : Root t) : 0 ≤ t := ht.pos.le

theorem local_estimates (ht : Root t) : Estimates E r t where
  lo := Kernel.lo ht.nonneg ht.high.le
  hi := Kernel.hi ht.low.le
  comp n hn hc := (w_anti (by norm_num) ht.low.le hn).trans_lt (composite n hn hc)

theorem sharp (ht : Root t) {h : ℝ} (hh : 0 ≤ h) : Sharp t h :=
  sharp_of_flow ht.nonneg ht.eq Kernel.flow Kernel.root ht.local_estimates hh
    (fun _ hM => lower_one hh hM)

/-- The actual edge array used after reordering. -/
def routed (t : ℝ) := Transfer.move E (fun p => w t p - r p)

theorem routed_flow (ht : Root t) : Flow (routed t) (w t) := by
  have h := (prime_summable ht.nonneg).hasSum
  change HasSum _ (piSum t) at h
  rw [ht.eq] at h
  exact flow_move Kernel.flow Kernel.root h ht.local_estimates.lo ht.local_estimates.hi

theorem routed_incoming (t : ℝ) (n : ℕ) : incoming (routed t) n = incoming E n :=
  Transfer.move_incoming _ _ _

theorem routed_composite (ht : Root t) (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    w t n < incoming (routed t) n := by
  rw [routed_incoming]
  exact ht.local_estimates.comp n hn hc

theorem routed_odd {p q : ℕ} (t : ℝ) (hp : p.Prime) (hp2 : 2 < p) (hq2 : 2 < q) :
    routed t p (p*q) = E p (p*q) := by
  have he : p*q ≠ 2*p := by
    rw [Nat.mul_comm 2 p]
    exact (Nat.mul_lt_mul_of_pos_left hq2 hp.pos).ne'
  simp [routed, Transfer.move_odd E _ hp hp2, he]

theorem routed_step {m n : ℕ} (t : ℝ) (hne : routed t m n ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n = m*p := by
  let d := fun p => w t p - r p
  by_cases h : E m n = 0
  · by_cases hz : Transfer.delta d n = 0
    · exact (hne (by unfold d at hz; simp [routed, Transfer.move, h, hz])).elim
    obtain ⟨hn, hp, _⟩ := Transfer.delta_ne hz
    by_cases he : m = 2
    · exact ⟨_, hp, he.symm ▸ hn⟩
    by_cases he' : m = n/2
    · exact ⟨2, Nat.prime_two, hn.trans (by rw [he', Nat.mul_comm])⟩
    exact (hne (by simp [routed, Transfer.move, h, he, he'])).elim
  unfold E at h
  split at h
  · rename_i hm
    exact ⟨_, hm.2.2, (Nat.mul_div_cancel' hm.2.1).symm⟩
  exact (h rfl).elim

theorem routed_into_two (ht : Root t) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    0 < routed t p (p*2) := by
  rw [Nat.mul_comm p, routed, Transfer.move_odd _ _ hp hp2, if_pos rfl]
  linarith only [lo_strict ht.nonneg ht.high.le p hp hp2]

theorem routed_from_two (ht : Root t) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    0.01 * w t p ≤ routed t 2 (2*p) := by
  have hs := log_prime_ge_one hp2
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := (possible_margin hs).trans_le (prime_upper p hp hp2)
  have hw : (p:ℝ) * (1.01 * w 0.78 p) = 1.01 / (Real.log p + 0.78) := by
    unfold w
    field_simp
  rw [← hw] at h
  rw [routed, Transfer.move_two, Transfer.delta_eq _ hp hp2]
  linarith only [lt_of_mul_lt_mul_left h hp'.le, w_anti (by norm_num) ht.low.le hp.two_le]

end Root
end Farhi
