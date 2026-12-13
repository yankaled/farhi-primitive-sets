import Farhi.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A Taylor coefficient test for real exponential sums

For an integer triple `(u, a, b)`, use the summand `(a + b x) exp(u x)`.
Its coefficient of degree `n+1`, multiplied by `(n+1)!`, is
`(a u + (n+1) b) u^n`. The test checks the constant and the first
fifteen degrees exactly. A single lower bound at degree sixteen
controls all higher degrees.
-/

noncomputable section
namespace Farhi.Taylor

structure Term where
  u : ℕ
  a : ℤ
  b : ℤ
deriving DecidableEq

def eval (x : ℝ) (t : Term) : ℝ := (t.a + t.b*x) * Real.exp (t.u*x)

def coeff (n : ℕ) (t : Term) : ℤ := (t.a * t.u + ((n : ℤ)+1) * t.b) * (t.u : ℤ)^n

def low (v : ℕ) (t : Term) : ℤ :=
  (min 0 (t.a * t.u) + 16 * (if t.u = v then t.b else min 0 t.b)) * (t.u : ℤ)^15

def total {α : Type} [AddMonoid α] (L : List Term) (f : Term → α) := (L.map f).sum

@[simp] theorem total_nil {α : Type} [AddMonoid α] (f : Term → α) : total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} [AddMonoid α] (t : Term) (L : List Term) (f : Term → α) :
    total (t :: L) f = f t + total L f := by simp [total]

def valid (v : ℕ) (L : List Term) : Bool :=
  L.all (fun t => decide (t.u ≤ v)) &&
  decide (total L Term.a = 0) &&
  decide (0 ≤ total L (low v)) &&
  (List.range 15).all (fun n => decide (0 ≤ total L (coeff n)))

/-- Estimate one term at degree `j+16` by comparing the base with the greatest base.
Only terms with this greatest base can contribute a positive lower bound. -/
private theorem estimate (v : ℕ) (t : Term) (hu : t.u ≤ v) (j : ℕ) :
    ((j:ℤ) + 16) * (v:ℤ)^j * low v t ≤ 16 * coeff (j+15) t := by
  let A := t.a * (t.u:ℤ)
  let B := if t.u = v then t.b else min 0 t.b
  let C := min 0 A + 16 * B
  have ha : ((j:ℤ)+16) * min 0 A ≤ 16 * A := by
    have hj : 0 ≤ (j:ℤ) := by positivity
    linarith only [mul_nonpos_of_nonneg_of_nonpos hj (min_le_left (0:ℤ) A), min_le_right (0:ℤ) A]
  have hb : B ≤ t.b := by
    unfold B
    split
    · exact le_rfl
    · exact min_le_right _ _
  have hc : ((j:ℤ)+16) * C ≤ 16 * (A + ((j:ℤ)+16)*t.b) := by
    unfold C
    linarith only [ha, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℤ) ≤ j + 16)]
  have hv : (v:ℤ)^j * C ≤ (t.u:ℤ)^j * C := by
    by_cases h : t.u = v
    · rw [h]
    · have hc' : C ≤ 0 := by
        unfold C B
        rw [if_neg h]
        linarith only [min_le_left (0:ℤ) A, min_le_left (0:ℤ) t.b]
      exact mul_le_mul_of_nonpos_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _) hc'
  calc
    _ = (((j:ℤ)+16) * (t.u:ℤ)^15) * ((v:ℤ)^j * C) := by unfold C A B low; ring
    _ ≤ (((j:ℤ)+16) * (t.u:ℤ)^15) * ((t.u:ℤ)^j * C) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (t.u:ℤ)^(j+15) * (((j:ℤ)+16) * C) := by rw [pow_add]; ring
    _ ≤ (t.u:ℤ)^(j+15) * (16 * (A + ((j:ℤ)+16)*t.b)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold coeff A; push_cast; ring

private theorem estimate_total (v : ℕ) (L : List Term) (hu : ∀ t ∈ L, t.u ≤ v) (j : ℕ) :
    ((j:ℤ) + 16) * (v:ℤ)^j * total L (low v) ≤ 16 * total L (coeff (j+15)) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [total_cons, total_cons, mul_add, mul_add]
    exact add_le_add (estimate v t (hu _ (by simp)) j) (ih (fun s hs => hu s (by simp [hs])))

private theorem term_series (t : Term) (x : ℝ) :
    HasSum (fun n : ℕ => (coeff n t : ℝ) * x^(n+1) / (n+1).factorial)
      (eval x t - t.a) := by
  have he : HasSum (fun n : ℕ => ((t.u:ℝ)*x)^n / n.factorial) (Real.exp (t.u*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he' := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at he'
  have hs := (he'.mul_left (t.a:ℝ)).add (he.mul_left ((t.b:ℝ)*x))
  rw [show eval x t - t.a = (t.a:ℝ)*(Real.exp (t.u*x)-1) + (t.b:ℝ)*x*Real.exp (t.u*x)
    by unfold eval; ring]
  refine hs.congr_fun fun n => ?_
  unfold coeff
  rw [Nat.factorial_succ, mul_pow, pow_succ, pow_succ, mul_pow]
  push_cast
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp

private theorem list_series (L : List Term) (x : ℝ) :
    HasSum (fun n : ℕ => ((total L (coeff n) : ℤ) : ℝ) * x^(n+1) / (n+1).factorial)
      (total L (eval x) - total L Term.a) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [total_cons, Int.cast_add]
    rw [add_sub_add_comm]
    refine ((term_series t x).add ih).congr_fun fun n => ?_
    rw [add_mul, add_div]

theorem nonneg {v : ℕ} {L : List Term} (h : valid v L = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ total L (eval x) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨hbase, ha⟩, hl⟩, hsmall⟩ := h
  have hcoef (n : ℕ) : 0 ≤ total L (coeff n) := by
    by_cases hn : n < 15
    · exact hsmall n hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hn)
      have hlarge := estimate_total v L hbase j
      have hz := mul_nonneg (by positivity : (0:ℤ) ≤ ((j:ℤ)+16)*(v:ℤ)^j) hl
      linarith
  have hs := list_series L x
  rw [ha, Int.cast_zero, sub_zero] at hs
  refine hs.nonneg fun n => ?_
  have hc : 0 ≤ ((total L (coeff n) : ℤ) : ℝ) := by exact_mod_cast hcoef n
  positivity

/-- Clearing a common exponential converts a sum to a polynomial in `exp(-x)`. -/
def poly (x : ℝ) (t : Term) : ℝ := (t.a + t.b*x) * Real.exp (-x)^(600 - t.u)

private theorem poly_eq {L : List Term} (h : ∀ t ∈ L, t.u ≤ 600) (x : ℝ) :
    total L (poly x) = Real.exp (-x)^600 * total L (eval x) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have hu := h t (by simp)
    have he : Real.exp (-x)^(600 - t.u) = Real.exp (-x)^600 * Real.exp (t.u*x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hu]
      congr 1
      ring
    rw [total_cons, total_cons, ih (fun s hs => h s (by simp [hs]))]
    unfold poly eval
    rw [he]
    ring

theorem poly_nonneg {v : ℕ} {L : List Term} (hv : v ≤ 600)
    (h : valid v L = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ total L (poly x) := by
  have hu : ∀ t ∈ L, t.u ≤ v := by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  rw [poly_eq (fun t ht => (hu t ht).trans hv)]
  exact mul_nonneg (by positivity) (nonneg h hx)

end Farhi.Taylor
