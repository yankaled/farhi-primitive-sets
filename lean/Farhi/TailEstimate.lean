import Farhi.TailIntegral

/-!
# A prime-cutoff independent lower bound

Every finite odd Euler normalizer dominates the reciprocal odd zeta
factor, hence the explicit polynomial `V`. The odd arrivals dominate
the logarithm of the odd part multiplied by the vertex mass. At two,
the incoming term is exact.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Tails
open Kernel Transform

variable {B D : ℕ → ℝ → ℝ} {Q : Finset ℕ} {n p N : ℕ} {t : ℝ}

def odds (N : ℕ) := (dirs (N+2)).erase 2

theorem odds_valid (N : ℕ) : valid (odds N) := by
  intro p hp
  obtain ⟨hne, h⟩ := mem_erase.mp hp
  exact ⟨dirs_prime _ p h, hne⟩

theorem odds_full (N : ℕ) : insert 2 (odds N) = dirs (N+2) :=
  insert_erase (mem_dirs.mpr ⟨Nat.prime_two, by omega⟩)

theorem V_le_normFactor (N : ℕ) (ht : 0 < t) : V (x t) ≤ normFactor (odds N) t := by
  have hz : Z t ≤ normFactor (dirs (N+2)) t := by
    refine le_of_tendsto (normFactor_limit ht.le) ?_
    filter_upwards [eventually_ge_atTop (N+2)] with M hM
    have hsub : dirs (N+2) ⊆ dirs M := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_dirs.mp hp
      exact mem_dirs.mpr ⟨h1, h2.trans hM⟩
    exact prod_le_prod_of_subset_of_le_one hsub
      (fun p hp => (one_sub_q_pos (dirs_prime _ p hp) ht.le).le)
      (fun p hp _ => sub_le_self _ (q_pos (dirs_prime _ p hp) _).le)
  have he : normFactor (dirs (N+2)) t = (1 - q 2 t) * normFactor (odds N) t := by
    rw [← odds_full N, normFactor, prod_insert (odds_valid N).not_two]
    rfl
  rw [Z_eq ht, ← q_two t, div_eq_mul_one_div, he] at hz
  exact (V_le_inv ht).trans (le_of_mul_le_mul_left hz (one_sub_q_pos Nat.prime_two ht.le))

theorem odd_frontier (h : Tails B D) (hQ : valid Q) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (ht : 0 < t) :
    state B Q n t * ((n.factorization p : ℝ) * rate p) ≤
      (if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0) := by
  rw [flux_in_odd B D Q hn hp hp2]
  have hrate := rate_pos hp
  apply mul_le_mul_of_nonneg_left _ (state_nonneg h hQ _ ht.le)
  rw [le_div_iff₀ (one_sub_q_pos hp ht.le)]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (q_pos hp _).le)

theorem frontier (h : Tails B D) (hQ : valid Q) (hn : 0 < n) (ht : 0 < t) :
    raw Q n t * (D (v₂ n) t + ell n * cell B (v₂ n) t) ≤
      ∑ p ∈ n.primeFactors, flux B D Q (n / p) p t := by
  let R := n.primeFactors.erase 2
  have hR : valid R := by
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hmem).1, hne⟩
  have hs : n.primeFactors ⊆ insert 2 R := by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨h, hp⟩)
  have hi : (∑ p ∈ n.primeFactors, flux B D Q (n / p) p t) =
      ∑ p ∈ insert 2 R, if p ∈ n.primeFactors then flux B D Q (n / p) p t else 0 := by
    rw [← sum_filter, filter_primes hs]
  have hm : raw Q n t * (D (v₂ n) t + ell n * cell B (v₂ n) t) =
      raw Q n t * D (v₂ n) t + state B Q n t * ell n := by
    unfold state
    ring
  rw [hi, sum_insert hR.not_two, flux_in_two h Q hn, hm, add_le_add_iff_left,
    ell_on hR hn hs, mul_sum]
  exact sum_le_sum fun p hp => odd_frontier h hQ hn (hR p hp).1 (hR p hp).2 ht

def lower (B D : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  decay (ell n) t * V (x t) * (D (v₂ n) t + ell n * cell B (v₂ n) t)

theorem lower_le (h : Tails B D) (N : ℕ) (hn : 0 < n) (ht : 0 < t) :
    lower B D n t ≤ (n : ℝ) * ∑ p ∈ n.primeFactors, flux B D (odds N) (n / p) p t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 ≤ decay (ell n) t := (Real.exp_pos _).le
  have hnon := add_nonneg (h.dnonneg (v₂ n) t ht)
    (mul_nonneg (ell_nonneg hn) (cell_nonneg h (v₂ n) ht.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (frontier h (odds_valid N) hn ht) hn'.le)
  unfold lower
  rw [← mul_assoc (n : ℝ), show (n : ℝ) * raw (odds N) n t =
    decay (ell n) t * normFactor (odds N) t by unfold raw; field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (V_le_normFactor N ht) hd) hnon

theorem arrival_lower (h : Tails B D) (N : ℕ) (hn : 0 < n) {I : ℝ}
    (hi : Integral (lower B D n) I) : I ≤ (n : ℝ) * arrival B D (odds N) n :=
  hi.le ((arrival_integral h (odds_valid N) hn).scale (n : ℝ)) fun _ ht => lower_le h N hn ht

end Farhi.Tails
