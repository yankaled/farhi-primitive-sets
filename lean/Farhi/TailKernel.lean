import Farhi.TailDefs
import Farhi.Bonus
import Farhi.OddEnvelope

/-!
# Changing the entire exponent distribution at two

Keep the usual geometric tails at odd primes in a finite set.
At two, prescribe general survival functions `B` with negative
derivatives `D`. The unnormalized mass contains the ordinary
Dirichlet weight of the odd part of the integer.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Tails
open Kernel Transform

variable {B D : ℕ → ℝ → ℝ} {Q : Finset ℕ} {m n p : ℕ} {t : ℝ}

def valid (Q : Finset ℕ) := ∀ p ∈ Q, Nat.Prime p ∧ p ≠ 2

theorem valid.primes (hQ : valid Q) : ∀ p ∈ Q, Nat.Prime p := fun p hp => (hQ p hp).1

theorem valid.not_two (hQ : valid Q) : 2 ∉ Q := fun h => (hQ 2 h).2 rfl

theorem valid.all_primes (hQ : valid Q) : ∀ p ∈ insert 2 Q, Nat.Prime p := by
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  exact (hQ p h).1

def v₂ (n : ℕ) : ℕ := n.factorization 2

def ell (n : ℕ) := Real.log n - (v₂ n : ℝ) * Real.log 2

def cell (B : ℕ → ℝ → ℝ) (e : ℕ) (t : ℝ) := B e t - B (e+1) t / 2

def raw (Q : Finset ℕ) (n : ℕ) (t : ℝ) := normFactor Q t * (decay (ell n) t / n)

def state (B : ℕ → ℝ → ℝ) (Q : Finset ℕ) (n : ℕ) (t : ℝ) :=
  raw Q n t * cell B (v₂ n) t

/-- Density on the edge from `n` to `n * p`. -/
def flux (B D : ℕ → ℝ → ℝ) (Q : Finset ℕ) (n p : ℕ) (t : ℝ) :=
  if p = 2 then raw Q n t * (D (v₂ n + 1) t / 2)
  else state B Q n t * (((n.factorization p : ℝ) + 1) * rate p * q p t / (1 - q p t))

def cost (B D : ℕ → ℝ → ℝ) (Q : Finset ℕ) (n p : ℕ) :=
  ∫ t in Set.Ioi 0, flux B D Q n p t

def arrival (B D : ℕ → ℝ → ℝ) (Q : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ n.primeFactors, cost B D Q (n / p) p

theorem v₂_mul (hm : 0 < m) (hn : 0 < n) : v₂ (m * n) = v₂ m + v₂ n := by
  simp [v₂, Nat.factorization_mul hm.ne' hn.ne']

@[simp] theorem v₂_two : v₂ 2 = 1 := Nat.prime_two.factorization_self

@[simp] theorem v₂_one : v₂ 1 = 0 := by simp [v₂]

theorem v₂_odd (hp : p.Prime) (hp2 : p ≠ 2) : v₂ p = 0 := by
  simp [v₂, hp.factorization, hp2]

@[simp] theorem ell_one : ell 1 = 0 := by simp [ell]
@[simp] theorem ell_two : ell 2 = 0 := by simp [ell]

theorem ell_mul (hm : 0 < m) (hn : 0 < n) : ell (m*n) = ell m + ell n := by
  unfold ell
  rw [v₂_mul hm hn, Nat.cast_add, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  ring

theorem ell_odd (hp : p.Prime) (hp2 : p ≠ 2) : ell p = rate p := by
  simp [ell, v₂_odd hp hp2, rate, hp2]

theorem ell_on (hQ : valid Q) (hn : 0 < n) (hs : n.primeFactors ⊆ insert 2 Q) :
    ell n = ∑ p ∈ Q, (n.factorization p : ℝ) * rate p := by
  have he := score_on hs
  rw [score_formula hn.ne', sum_insert hQ.not_two, show rate 2 = 1 by simp [rate]] at he
  unfold ell v₂
  linarith

theorem ell_nonneg (hn : 0 < n) : 0 ≤ ell n := by
  let Q := n.primeFactors.erase 2
  have hQ : valid Q := by
    intro p hp
    obtain ⟨hne, h⟩ := mem_erase.mp hp
    exact ⟨(Nat.mem_primeFactors.mp h).1, hne⟩
  have hs : n.primeFactors ⊆ insert 2 Q := by
    intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨h, hp⟩)
  rw [ell_on hQ hn hs]
  exact sum_nonneg fun p hp => mul_nonneg (by positivity) (rate_pos (hQ p hp).1).le

theorem raw_odd (Q : Finset ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (t : ℝ) :
    raw Q (n*p) t = raw Q n t * q p t := by
  unfold raw decay q
  rw [ell_mul hn hp.pos, ell_odd hp hp2, neg_add, add_mul, Real.exp_add, Nat.cast_mul]
  ring

theorem raw_two (Q : Finset ℕ) (hn : 0 < n) (t : ℝ) : raw Q (n*2) t = raw Q n t / 2 := by
  unfold raw
  rw [ell_mul hn (by decide : 0 < 2), ell_two, add_zero, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem state_odd (B : ℕ → ℝ → ℝ) (Q : Finset ℕ) (hn : 0 < n) (hp : p.Prime)
    (hp2 : p ≠ 2) (t : ℝ) : state B Q (n*p) t = state B Q n t * q p t := by
  unfold state
  rw [raw_odd Q hn hp hp2, v₂_mul hn hp.pos, v₂_odd hp hp2, add_zero]
  ring

theorem raw_nonneg (hQ : valid Q) (n : ℕ) (ht : 0 ≤ t) : 0 ≤ raw Q n t :=
  mul_nonneg (normFactor_nonneg hQ.primes ht) (div_nonneg (Real.exp_pos _).le (by positivity))

theorem raw_le (hQ : valid Q) (hn : 0 < n) (ht : 0 ≤ t) : raw Q n t ≤ 1 := by
  have he : decay (ell n) t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ell_nonneg hn)) ht)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_one₀ (normFactor_le_one hQ.primes ht)
    (div_nonneg (Real.exp_pos _).le (by positivity))
    ((div_le_one (by positivity : 0 < (n : ℝ))).mpr (he.trans h1))

theorem cell_nonneg (h : Tails B D) (e : ℕ) (ht : 0 ≤ t) : 0 ≤ cell B e t := by
  unfold cell
  linarith [h.step e t ht]

theorem cell_le (h : Tails B D) (e : ℕ) (ht : 0 ≤ t) : cell B e t ≤ 1 := by
  unfold cell
  linarith [h.le_one e t ht, h.nonneg (e+1) t ht]

theorem state_nonneg (h : Tails B D) (hQ : valid Q) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ state B Q n t := mul_nonneg (raw_nonneg hQ n ht) (cell_nonneg h _ ht)

theorem state_le (h : Tails B D) (hQ : valid Q) (hn : 0 < n) (ht : 0 ≤ t) :
    state B Q n t ≤ 1 :=
  mul_le_one₀ (raw_le hQ hn ht) (cell_nonneg h _ ht) (cell_le h _ ht)

theorem flux_nonneg (h : Tails B D) (hQ : valid Q) (n : ℕ) (hp : p.Prime) (ht : 0 < t) :
    0 ≤ flux B D Q n p t := by
  unfold flux
  split
  · exact mul_nonneg (raw_nonneg hQ n ht.le)
      (div_nonneg (h.dnonneg _ _ ht) (by norm_num))
  have hq := q_pos hp t
  have hr := rate_pos hp
  have hden := one_sub_q_pos hp ht.le
  exact mul_nonneg (state_nonneg h hQ n ht.le) (by positivity)

theorem cost_nonneg (h : Tails B D) (hQ : valid Q) (n : ℕ) (hp : p.Prime) :
    0 ≤ cost B D Q n p := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact flux_nonneg h hQ n hp ht

theorem arrival_nonneg (h : Tails B D) (hQ : valid Q) (n : ℕ) :
    0 ≤ arrival B D Q n :=
  sum_nonneg fun _ hp => cost_nonneg h hQ _ (Nat.mem_primeFactors.mp hp).1

end Farhi.Tails
