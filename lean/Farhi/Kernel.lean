import Farhi.Edge
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The finite product and the pointwise flux identity

The exponent of the factor 2 grows at rate 1. Each other prime has
rate equal to its natural logarithm. For a finite set of primes `D`,
the product of the factors `1 - q p t` normalizes the vertex masses.

At a vertex whose prime divisors all belong to `D`, direct
differentiation gives the outgoing densities minus the incoming ones.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Kernel

def rate (p : ℕ) : ℝ := if p = 2 then 1 else Real.log p

def q (p : ℕ) (t : ℝ) : ℝ := Real.exp (-rate p * t) / (p : ℝ)

/-- The decay exponent of a vertex. -/
def score (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p

def normFactor (D : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ D, (1 - q p t)

/-- The mass, for a given normalizing function `z`. -/
def mass (z : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  z t * (Real.exp (-score n * t) / (n : ℝ))

/-- Instantaneous flux from `n` to `n * p`. -/
def density (z : ℝ → ℝ) (n p : ℕ) (t : ℝ) : ℝ :=
  mass z n t * (((n.factorization p : ℝ) + 1) * rate p * q p t / (1 - q p t))

/-- Integrated flux from `n` to `n * p`. -/
def cost (z : ℝ → ℝ) (n p : ℕ) : ℝ :=
  ∫ t in Set.Ioi 0, density z n p t

variable {n p : ℕ} {D : Finset ℕ} {t : ℝ}

theorem rate_pos (hp : p.Prime) : 0 < rate p := by
  unfold rate
  split
  · exact one_pos
  exact log_pos hp.two_le

theorem q_pos (hp : p.Prime) (t : ℝ) : 0 < q p t :=
  div_pos (Real.exp_pos _) (by exact_mod_cast hp.pos)

theorem q_half (hp : p.Prime) (ht : 0 ≤ t) : q p t ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hex : Real.exp (-rate p * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos hp).le) ht)
  unfold q
  gcongr

theorem one_sub_q_pos (hp : p.Prime) (ht : 0 ≤ t) : 0 < 1 - q p t := by
  linarith [q_half hp ht]

theorem score_on (hD : n.primeFactors ⊆ D) :
    score n = ∑ p ∈ D, (n.factorization p : ℝ) * rate p := by
  apply sum_subset hD
  intro p _ hp
  have he : n.factorization p = 0 := by
    simpa [← Nat.support_factorization] using hp
  simp [he]

theorem score_add {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    score (m * n) = score m + score n := by
  have he := Nat.primeFactors_mul hm hn
  unfold score at *
  rw [he]
  rw [show (∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * rate p) =
    ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m.factorization p : ℝ) * rate p from
      score_on subset_union_left]
  rw [show (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p) =
    ∑ p ∈ m.primeFactors ∪ n.primeFactors, (n.factorization p : ℝ) * rate p from
      score_on subset_union_right]
  simp [Nat.factorization_mul hm hn, add_mul, sum_add_distrib]

@[simp] theorem score_one : score 1 = 0 := by simp [score]

theorem score_prime (hp : p.Prime) : score p = rate p := by
  simp [score, hp.primeFactors, hp.factorization_self]

theorem score_pos (hn : 1 < n) : 0 < score n := by
  apply sum_pos _ (Nat.nonempty_primeFactors.mpr hn)
  intro p hp
  obtain ⟨h, hpn, hn'⟩ := Nat.mem_primeFactors.mp hp
  exact mul_pos (by exact_mod_cast h.factorization_pos_of_dvd hn' hpn) (rate_pos h)

theorem score_nonneg (n : ℕ) : 0 ≤ score n := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (by positivity) (rate_pos (Nat.mem_primeFactors.mp hp).1).le

theorem normFactor_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    0 ≤ normFactor D t :=
  prod_nonneg fun p hp => (one_sub_q_pos (hD p hp) ht).le

theorem normFactor_le_one (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    normFactor D t ≤ 1 :=
  prod_le_one (fun p hp => (one_sub_q_pos (hD p hp) ht).le)
    (fun p hp => sub_le_self _ (q_pos (hD p hp) _).le)

theorem mass_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ mass (normFactor D) n t :=
  mul_nonneg (normFactor_nonneg hD ht) (by positivity)

theorem mass_le_one (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (ht : 0 ≤ t) :
    mass (normFactor D) n t ≤ 1 := by
  have hex : Real.exp (-score n * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (score_nonneg n)) ht)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_one₀ (normFactor_le_one hD ht) (by positivity)
    ((div_le_one (by positivity : 0 < (n : ℝ))).mpr (hex.trans h1))

theorem mass_mul (z : ℝ → ℝ) (hn : 0 < n) (hp : p.Prime) (t : ℝ) :
    mass z (n * p) t = mass z n t * q p t := by
  unfold mass q
  rw [score_add hn.ne' hp.ne_zero, score_prime hp, neg_add, add_mul, Real.exp_add, Nat.cast_mul]
  ring

theorem q_deriv (p : ℕ) (t : ℝ) :
    HasDerivAt (q p) (-rate p * q p t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-rate p)).exp).div_const (p : ℝ)
  convert h using 1
  unfold q
  ring

theorem normFactor_deriv (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    HasDerivAt (normFactor D)
      (normFactor D t * ∑ p ∈ D, rate p * q p t / (1 - q p t)) t := by
  induction D using Finset.induction_on with
  | empty => simpa [normFactor] using hasDerivAt_const t (1 : ℝ)
  | @insert p D hpd ih =>
    have hp := hD p (mem_insert_self _ _)
    have hd := ih (fun r hr => hD r (mem_insert_of_mem hr))
    have hne := (one_sub_q_pos hp ht).ne'
    have his : normFactor (insert p D) = fun x => (1 - q p x) * normFactor D x := by
      funext x
      simp [normFactor, hpd]
    rw [his, sum_insert hpd]
    convert ((q_deriv p t).const_sub 1).mul hd using 1
    field_simp

theorem mass_deriv (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (ht : 0 ≤ t) :
    HasDerivAt (mass (normFactor D) n)
      (mass (normFactor D) n t *
        ((∑ p ∈ D, rate p * q p t / (1 - q p t)) - score n)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-score n)).exp).div_const (n : ℝ)
  convert (normFactor_deriv hD ht).mul h using 1
  unfold mass
  ring

theorem unit_balance (z : ℝ → ℝ) (hn : 0 < n) (hp : p.Prime) (ht : 0 ≤ t) :
    density z n p t - (if p ∈ n.primeFactors then density z (n / p) p t else 0) =
      mass z n t * (rate p * q p t / (1 - q p t) - (n.factorization p : ℝ) * rate p) := by
  have hne := (one_sub_q_pos hp ht).ne'
  by_cases h : p ∈ n.primeFactors
  · rw [if_pos h]
    have hd := (Nat.mem_primeFactors.mp h).2.1
    have he := Nat.div_mul_cancel hd
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hm' : mass z n t = mass z (n / p) t * q p t := by
      simpa only [he] using mass_mul z hm hp t
    have hv : n.factorization p = (n / p).factorization p + 1 := by
      calc
        _ = ((n / p) * p).factorization p := by rw [he]
        _ = _ := by simp [Nat.factorization_mul hm.ne' hp.ne_zero, hp.factorization_self]
    unfold density
    rw [hm', hv, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [if_neg h]
  have hnd : ¬p ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  simp [density, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Finite conservation law. -/
theorem balance (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D)
    (ht : 0 ≤ t) :
    HasDerivAt (mass (normFactor D) n)
      ((∑ p ∈ D, density (normFactor D) n p t) -
        ∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t) t := by
  convert mass_deriv hD n ht using 1
  rw [score_on hs, ← sum_sub_distrib, mul_sum]
  have hfilter : (D.filter (fun p => p ∈ n.primeFactors)) = n.primeFactors := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  have he : (∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t) =
      ∑ p ∈ D, if p ∈ n.primeFactors then density (normFactor D) (n / p) p t else 0 := by
    rw [← sum_filter, hfilter]
  rw [he, ← sum_sub_distrib]
  exact sum_congr rfl fun p hp => unit_balance _ hn (hD p hp) ht

/-- Finite prime sets used to exhaust the Euler product. -/
def dirs (N : ℕ) : Finset ℕ := (Icc 2 N).filter Nat.Prime

theorem dirs_prime (N : ℕ) : ∀ p ∈ dirs N, Nat.Prime p :=
  fun _ hp => (mem_filter.mp hp).2

theorem mem_dirs {N : ℕ} : p ∈ dirs N ↔ p.Prime ∧ p ≤ N := by
  simp only [dirs, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.two_le, h.2⟩, h.1⟩⟩

/-- The limiting normalizer. This includes the factor at 2, so it equals
`(1 - q 2 t)` divided by the odd zeta sum when `t > 0`. -/
def Z (t : ℝ) : ℝ := ⨅ N : ℕ, normFactor (dirs N) t

/-- The edge weight indexed by source and destination. -/
def E (m n : ℕ) : ℝ :=
  if 2 ≤ m ∧ m ∣ n ∧ (n / m).Prime then cost Z m (n / m) else 0

/-- The budget arriving at a prime from the root. -/
def r (p : ℕ) : ℝ := cost Z 1 p

theorem E_mul {m : ℕ} (hm : 2 ≤ m) (hp : p.Prime) :
    E m (m * p) = cost Z m p := by
  have hm' : 0 < m := by omega
  simp [E, hm, Nat.mul_div_cancel_left _ hm', hp]

theorem cofactor {m : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    0 < n / m ∧ n / m ∣ n ∧ n / (n / m) = m := by
  have hm := Nat.pos_of_dvd_of_pos hd hn
  have hx := Nat.div_pos (Nat.le_of_dvd hn hd) hm
  have he := Nat.div_mul_cancel hd
  exact ⟨hx, ⟨m, he.symm⟩, by simpa only [he] using Nat.mul_div_cancel_left m hx⟩

theorem incoming_eq (hn : 2 ≤ n) (hc : ¬n.Prime) :
    incoming E n = ∑ p ∈ n.primeFactors, cost Z (n / p) p := by
  have hn' : 0 < n := by omega
  unfold incoming E
  rw [← sum_filter]
  symm
  apply sum_bij (fun p _ => n / p)
  · intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hpos, hd', he⟩ := cofactor hn' hd
    have h2 : 2 ≤ n / p := by
      by_contra h
      have h1 : n / p = 1 := by omega
      rw [h1, Nat.div_one] at he
      exact hc (he.symm ▸ hpr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, Nat.div_le_self _ _⟩, h2, hd', by rwa [he]⟩
  · intro p hp q hq h
    have he := (cofactor hn' (Nat.mem_primeFactors.mp hp).2.1).2.2
    rw [h, (cofactor hn' (Nat.mem_primeFactors.mp hq).2.1).2.2] at he
    exact he.symm
  · intro m hm
    obtain ⟨_, _, hd, hp⟩ := mem_filter.mp hm
    obtain ⟨_, hd', he⟩ := cofactor hn' hd
    exact ⟨n / m, Nat.mem_primeFactors.mpr ⟨hp, hd', hn'.ne'⟩, he⟩
  · intro p hp
    rw [(cofactor hn' (Nat.mem_primeFactors.mp hp).2.1).2.2]

end Farhi.Kernel
