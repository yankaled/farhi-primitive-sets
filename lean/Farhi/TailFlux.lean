import Farhi.TailKernel

/-!
# Finite conservation with prescribed tails at two

Differentiate the vertex mass. On each odd axis the difference between
outgoing and incoming density comes from the geometric distribution.
At two it is exactly the derivative of the prescribed cell mass.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Tails
open Kernel Transform

variable {B D : ℕ → ℝ → ℝ} {Q : Finset ℕ} {n p : ℕ} {t : ℝ}

theorem flux_in_two (h : Tails B D) (Q : Finset ℕ) (hn : 0 < n) (t : ℝ) :
    (if 2 ∈ n.primeFactors then flux B D Q (n / 2) 2 t else 0) = raw Q n t * D (v₂ n) t := by
  by_cases h2 : 2 ∈ n.primeFactors
  · obtain ⟨_, hd, _⟩ := Nat.mem_primeFactors.mp h2
    have he := Nat.div_mul_cancel hd
    have hm := (cofactor hn hd).1
    have hr : raw Q n t = raw Q (n / 2) t / 2 := by
      simpa only [he] using raw_two Q hm t
    have hv : v₂ n = v₂ (n / 2) + 1 := by
      simpa only [he, v₂_two] using v₂_mul hm (by decide : 0 < 2)
    rw [if_pos h2, flux, if_pos rfl, hr, hv]
    ring
  have he : v₂ n = 0 := by simpa [v₂, ← Nat.support_factorization] using h2
  rw [if_neg h2, he, h.dzero, mul_zero]

theorem flux_in_odd (B D : ℕ → ℝ → ℝ) (Q : Finset ℕ) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (t : ℝ) :
    (if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0) =
      state B Q n t * ((n.factorization p : ℝ) * rate p / (1 - q p t)) := by
  by_cases h : p ∈ n.primeFactors
  · have hd := (Nat.mem_primeFactors.mp h).2.1
    have he := Nat.div_mul_cancel hd
    have hm := (cofactor hn hd).1
    have hm' : state B Q n t = state B Q (n / p) t * q p t := by
      simpa only [he] using state_odd B Q hm hp hp2 t
    have hv : n.factorization p = (n / p).factorization p + 1 := by
      calc
        _ = ((n / p) * p).factorization p := by rw [he]
        _ = _ := by simp [Nat.factorization_mul hm.ne' hp.ne_zero, hp.factorization_self]
    rw [if_pos h, flux, if_neg hp2, hm', hv, Nat.cast_add, Nat.cast_one]
    ring
  have hnd : ¬p ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  simp [h, Nat.factorization_eq_zero_of_not_dvd hnd]

theorem odd_balance (B D : ℕ → ℝ → ℝ) (Q : Finset ℕ) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (ht : 0 ≤ t) :
    flux B D Q n p t - (if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0) =
      state B Q n t * (rate p * q p t / (1 - q p t) - (n.factorization p : ℝ) * rate p) := by
  have hne := (one_sub_q_pos hp ht).ne'
  rw [flux_in_odd B D Q hn hp hp2, flux, if_neg hp2]
  field_simp
  ring

theorem raw_deriv (hQ : valid Q) (n : ℕ) (ht : 0 ≤ t) :
    HasDerivAt (raw Q n)
      (raw Q n t * ((∑ p ∈ Q, rate p * q p t / (1 - q p t)) - ell n)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-ell n)).exp).div_const (n : ℝ)
  convert (normFactor_deriv hQ.primes ht).mul h using 1
  unfold raw decay
  ring

theorem cell_deriv (h : Tails B D) (e : ℕ) (ht : 0 < t) :
    HasDerivAt (cell B e) (D (e+1) t / 2 - D e t) t := by
  convert (h.deriv e t ht).sub ((h.deriv (e+1) t ht).div_const 2) using 1
  ring

theorem filter_primes (hs : n.primeFactors ⊆ insert 2 Q) :
    (insert 2 Q).filter (fun p => p ∈ n.primeFactors) = n.primeFactors := by
  ext p
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩

theorem balance (h : Tails B D) (hQ : valid Q) (hn : 0 < n)
    (hs : n.primeFactors ⊆ insert 2 Q) (ht : 0 < t) :
    HasDerivAt (state B Q n)
      ((∑ p ∈ insert 2 Q, flux B D Q n p t) -
        ∑ p ∈ n.primeFactors, flux B D Q (n / p) p t) t := by
  have hi : (∑ p ∈ n.primeFactors, flux B D Q (n / p) p t) =
      ∑ p ∈ insert 2 Q, if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0 := by
    rw [← sum_filter, filter_primes hs]
  have he : (∑ p ∈ Q, (flux B D Q n p t -
        (if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0))) =
      state B Q n t * ((∑ p ∈ Q, rate p * q p t / (1 - q p t)) - ell n) := by
    rw [ell_on hQ hn hs, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun p hp => odd_balance B D Q hn (hQ p hp).1 (hQ p hp).2 ht.le
  rw [hi, ← sum_sub_distrib, sum_insert hQ.not_two, he, flux_in_two h Q hn, flux, if_pos rfl]
  convert (raw_deriv hQ n ht.le).mul (cell_deriv h (v₂ n) ht) using 1
  unfold state
  ring

theorem state_cont (h : Tails B D) (hQ : valid Q) (n : ℕ) :
    ContinuousWithinAt (state B Q n) (Set.Ici 0) 0 := by
  have hc (e : ℕ) := h.cont e 0 (Set.self_mem_Ici)
  exact (raw_deriv hQ n le_rfl).continuousAt.continuousWithinAt.mul
    ((hc _).sub ((hc _).div_const _))

theorem cell_limit (h : Tails B D) (e : ℕ) :
    Tendsto (cell B e) atTop (𝓝 (if e = 0 then 1 else 0)) := by
  have hl : Tendsto (B e) atTop (𝓝 (if e = 0 then 1 else 0)) := by
    split
    · next he =>
      subst e
      rw [show B 0 = fun _ => 1 by funext t; exact h.zero t]
      exact tendsto_const_nhds
    · exact h.limit _ (by omega)
  unfold cell
  simpa using hl.sub ((h.limit (e+1) (by omega)).div_const 2)

theorem raw_limit (hQ : valid Q) (hn : 0 < n) :
    Tendsto (raw Q n) atTop (𝓝 ((if ell n = 0 then 1 else 0) / (n : ℝ))) := by
  have hdec : Tendsto (decay (ell n)) atTop (𝓝 (if ell n = 0 then 1 else 0)) := by
    split
    · next hzero =>
      rw [hzero, show decay 0 = fun _ => 1 by funext y; simp [decay]]
      exact tendsto_const_nhds
    · next hne => exact tends_zero ((ell_nonneg hn).lt_of_ne' hne)
  unfold raw
  simpa using (normFactor_tendsto hQ.primes).mul (hdec.div_const (n : ℝ))

theorem state_limit (h : Tails B D) (hQ : valid Q) (hn : 0 < n) :
    Tendsto (state B Q n) atTop (𝓝 (if n = 1 then 1 else 0)) := by
  have ht := (raw_limit hQ hn).mul (cell_limit h (v₂ n))
  unfold state
  by_cases h1 : n = 1
  · subst n
    simpa using ht
  by_cases hv : v₂ n = 0
  · have hl : ell n ≠ 0 := by
      simp [ell, hv, (Farhi.log_pos (show 2 ≤ n by omega)).ne']
    simpa only [if_neg h1, if_neg hl, zero_div, zero_mul] using ht
  simpa only [if_neg h1, if_neg hv, mul_zero] using ht

end Farhi.Tails
