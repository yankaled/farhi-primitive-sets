import Paper.Paths

/-! Proposition (chain) from §2, with an explicit probability space.
This realizes the routed edge lower bounds, without assuming their row
inequalities are equalities. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Chain
open Kernel

theorem first (p : ℕ) (hp : p.Prime) :
    μ.real (path 1 ⁻¹' {p}) = w threshold p := by
  let V := fun n => μ.real (path 1 ⁻¹' {n})
  have hfin (S : Finset ℕ) (_ : (S : Set ℕ) ⊆ primes) : ∑ n ∈ S, V n ≤ 1 := by
    let E := fun i => path 1 ⁻¹' {i}
    have hd : (S : Set ℕ).PairwiseDisjoint E := by
      intro a _ b _ hn
      exact disjoint_left.mpr fun x hx hy => hn ((show path 1 x = a from hx).symm.trans hy)
    have hm (i : ℕ) (_ : i ∈ S) : MeasurableSet (E i) := (state 1).meas (measurableSet_singleton _)
    exact (measureReal_biUnion_finset hd hm).symm.trans_le
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  obtain ⟨hs,hb⟩ := finite_to_infinite primes_primitive (V := V) (fun _ _ => measureReal_nonneg) hfin
  have hlo (q : ℕ) (hq : q.Prime) : w threshold q ≤ V q := by
    have hh := (state 1).lower q hq.pos (ArithmeticFunction.cardFactors_apply_prime hq)
    simpa only [budget, if_neg hq.ne_one, capacity, if_pos hq, V, path] using hh
  apply le_antisymm _ (hlo p hp)
  by_contra! hlt
  have hh := (prime_summable threshold_spec.nonneg).tsum_lt_tsum
    (i := (⟨p,hp⟩ : primes)) (fun q => hlo q q.property) hlt hs
  exact (lt_irrefl (1:ℝ)) ((threshold_spec.eq.symm.trans_lt hh).trans_le hb)

theorem visit (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    w 0.78 n < μ.real {x | ∃ k, path k x = n} := by
  have hh := (state (Ω n)).lower n (by omega) rfl
  rw [budget,if_neg (by omega : n ≠ 1),capacity,if_neg hc,Root.routed_incoming] at hh
  exact ((Kernel.composite n hn hc).trans_le hh).trans_le
    (measureReal_mono (fun x hx => ⟨Ω n, hx⟩))

theorem cost_pos {m p : ℕ} (hm : 0 < m) (hp : p.Prime) : 0 < cost Z m p := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < density Z m p t := by
    have hz : 0 < Z t := by
      rw [Z_eq ht]
      apply div_pos _ (oddZ_pos ht)
      have hx := one_sub_q_pos Nat.prime_two ht.le
      rwa [q_two] at hx
    have hr := rate_pos hp
    have hq := q_pos hp t
    have hd := one_sub_q_pos hp ht.le
    unfold Kernel.density Kernel.mass
    positivity
  have he : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi 0))] density Z m p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae he (density_integrable hm hp)).mpr
  have hi : Set.Ioi (0:ℝ) ⊆ Function.support (density Z m p) ∩ Set.Ioi 0 :=
    fun t ht => ⟨(hpos t ht).ne',ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hi)

theorem ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    0 < μ.real (path 1 ⁻¹' {p} ∩ path 2 ⁻¹' {p*q}) := by
  apply lt_of_lt_of_le _ ((next_step 1).2 p hp.pos (ArithmeticFunction.cardFactors_apply_prime hp) (p*q))
  rw [f,if_neg hp.ne_one]
  rcases hp.two_le.eq_or_lt with he|he
  · subst p
    rcases hq.two_le.eq_or_lt with hq'|hq'
    · subst q
      have hc : Root.routed threshold 2 (2*2) = E 2 (2*2) := by
        norm_num [Root.routed,Transfer.move,Transfer.delta]
      rw [hc,E_mul (by decide) Nat.prime_two]
      exact cost_pos (by decide) Nat.prime_two
    · exact lt_of_lt_of_le (mul_pos (by norm_num) (w_pos threshold_spec.nonneg hq.two_le))
        (threshold_spec.routed_from_two hq hq')
  · rcases hq.two_le.eq_or_lt with hq'|hq'
    · subst q
      exact threshold_spec.routed_into_two hp he
    · rw [Root.routed_odd _ hp he hq',E_mul hp.two_le hq]
      exact cost_pos hp.pos hq

theorem proposition_chain :
    ∃ C : ℕ → ℝ → ℕ, (∀ k, Measurable (C k)) ∧
      (∀ x, C 0 x = 1 ∧ ∀ k, ∃ p : ℕ, p.Prime ∧ C (k+1) x = C k x * p) ∧
      (∀ p : ℕ, p.Prime → μ.real (C 1 ⁻¹' {p}) = w threshold p) ∧
      (∀ n : ℕ, 2 ≤ n → ¬n.Prime → w 0.78 n < μ.real {x | ∃ k, C k x = n}) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → 0 < μ.real (C 1 ⁻¹' {p} ∩ C 2 ⁻¹' {p*q})) :=
  ⟨path,fun k => (state k).meas,saturated,first,visit,ordered⟩
end Farhi.Paper.Chain
