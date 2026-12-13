import Farhi.RootFlow
import Farhi.Loss
import Farhi.SemiprimeTail

/-! A uniform bound when all missing primes are large.
The factor 0.995 is sufficient for the stability theorem. -/

noncomputable section
namespace Farhi
open Finset

/-- Combine opposite orientations, keeping the diagonal exactly once. -/
theorem sort_pairs (Q : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ Q, ∑ q ∈ Q, f p q =
    ∑ p ∈ Q, ∑ q ∈ Q with p ≤ q, (f p q + if p = q then 0 else f q p) := by
  have aux (p q : ℕ) : (if p ≤ q then f p q + (if p = q then 0 else f q p) else 0)
      = (if p ≤ q then f p q else 0) + if p < q then f q p else 0 := by
    rcases lt_trichotomy p q with h|h|h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt]
  simp_rw [Finset.sum_filter, aux, sum_add_distrib]
  rw [sum_comm (f := fun p q => if p < q then f q p else 0), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by by_cases h : p ≤ q <;> simp [h]

theorem finite_weight_le {h : ℝ} (hh : 0 ≤ h) {A : Set ℕ} (ha : Primitive A)
    (hs : Summable (fun n : A => w h n.val))
    {Q : Finset ℕ} (hQ : (Q : Set ℕ) ⊆ A) : ∑ p ∈ Q, w h p ≤ F h A := by
  let f : Q ↪ A := ⟨fun n => ⟨n.val, hQ n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun p : A => p.val) he)⟩
  have hb := hs.sum_le_tsum (Q.attach.map f)
    (fun p _ => (w_pos hh (ha.1 p p.property)).le)
  rw [sum_map] at hb
  simpa only [f, Function.Embedding.coeFn_mk, Finset.sum_attach] using hb

private theorem large_weight {n : ℕ} (hn : 2 ≤ n) (hl : 1000 ≤ Real.log n)
    (hc : ¬ n.Prime) {h : ℝ} (hh : 0 ≤ h) : w h n ≤ 1.005 * incoming Kernel.E n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' := log_pos hn
  have hle : w 0 n ≤ 1.005 * w 0.78 n := by
    unfold w
    rw [add_zero, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le, hp]
  exact (w_anti le_rfl hh hn).trans (hle.trans
    (mul_le_mul_of_nonneg_left (Kernel.composite n hn hc).le (by norm_num)))

theorem nonneg_F {h : ℝ} (hh : 0 ≤ h) {A : Set ℕ} (ha : Primitive A) : 0 ≤ F h A :=
  tsum_nonneg fun n : A => (w_pos hh (ha.1 n n.property)).le

theorem below_primes (A : Set ℕ) : Primitive (primes \ A) :=
  primitive_subset primes_primitive Set.diff_subset

theorem comps_prim {A : Set ℕ} (ha : Primitive A) : Primitive (A \ primes) :=
  primitive_subset ha Set.diff_subset

/-- Missing primes are large enough that the total mass in pair edges
is bounded by a constant strictly smaller than one times their cost. -/
theorem large_missing {t : ℝ} (ht : Root t) :
    ∃ Y : ℕ, ∀ A : Set ℕ, Primitive A → (∀ p ∈ primes \ A, Y ≤ p) →
      ∀ h : ℝ, 0 ≤ h → F h (A \ primes) ≤ 0.995 * F t (primes \ A) := by
  obtain ⟨L, hL⟩ := semiprimeTail
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1000)
  let Y := max 3 (max L N)
  refine ⟨Y, ?_⟩
  intro A ha hlarge h hh
  have hm := below_primes A
  have hmn := nonneg_F ht.nonneg hm
  have hbn := comps_prim ha
  suffices hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A \ primes →
      ∑ n ∈ S, w h n ≤ 0.995 * F t (primes \ A) from
    (finite_to_infinite hbn (fun _ hn => (w_pos hh hn).le) hb).2
  intro S hS
  have hprim := primitive_subset hbn hS
  have hc : ∀ n ∈ S, ¬Nat.Prime n := fun n hn => (hS hn).2
  let Q := (down S).filter Nat.Prime
  have hQ : (Q : Set ℕ) ⊆ primes \ A := by
    intro p hp
    obtain ⟨hd, hpr⟩ := mem_filter.mp hp
    obtain ⟨_, n, hn, _, hpn⟩ := mem_down.mp hd
    exact ⟨hpr, fun hpa => hc n hn (ha.2 p hpa n (hS hn).1 hpn ▸ hpr)⟩
  have hy : ∀ p ∈ Q, 2 < p ∧ L ≤ p ∧ N ≤ p := by
    intro p hp
    have h := hlarge p (hQ hp)
    unfold Y at h
    omega
  have hlog : ∀ n ∈ S, 1000 ≤ Real.log n := by
    intro n hn
    have hn' := hprim.1 n hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hpn := Nat.le_of_dvd (by omega : 0 < n) hd
    have hpQ : p ∈ Q := mem_filter.mpr
      ⟨mem_down.mpr ⟨hp.two_le, n, hn, hpn, hd⟩, hp⟩
    have hN' := (hy p hpQ).2.2.trans hpn
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).mpr
      (hN.trans_le (by exact_mod_cast hN'))).le
  have hpQ : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hpair : ∑ p ∈ Q, ∑ q ∈ Q, Root.routed t p (p*q) ≤
      0.99 * ∑ p ∈ Q, w t p := by
    rw [sort_pairs Q (fun p q => Root.routed t p (p*q)), Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    let T := Q.filter fun q => p ≤ q
    have hT : ∀ q ∈ T, Nat.Prime q ∧ p ≤ q :=
      fun q hq => ⟨hpQ q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    refine le_trans (le_of_eq (sum_congr (s₁ := T) rfl ?_))
      (hL p (hy p hp).2.1 (hpQ p hp) T hT t ht.nonneg ht.high.le)
    intro q hq
    have hq' := (mem_filter.mp hq).1
    rw [Root.routed_odd t (hpQ p hp) (hy p hp).1 (hy q hq').1,
      Root.routed_odd t (hpQ q hq') (hy q hq').1 (hy p hp).1]
  have hcut := pair_cut ht.routed_flow (fun _ _ => Root.routed_step t)
    (Q := Q) hprim hc (fun _ hp => hp)
  simp_rw [Root.routed_incoming] at hcut
  have hqle := finite_weight_le ht.nonneg hm ((ht.sharp ht.nonneg).1 _ hm) hQ
  calc
    _ ≤ ∑ n ∈ S, 1.005 * incoming Kernel.E n :=
      sum_le_sum fun n hn => large_weight (hprim.1 n hn) (hlog n hn) (hc n hn) hh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [hcut, hpair, hqle, hmn]

end Farhi
