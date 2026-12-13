import Farhi.BernsteinData

/-!
# A finite Bernstein-basis certificate

Given monomial coefficients, recover the coefficients of the homogeneous
form in `z` and `1-z` by Horner's rule. At each step the constant term
is multiplied by the appropriate power of `z + (1-z)`. Nonnegative
coefficients of that form certify a sign on the whole unit interval.
-/

namespace Farhi.Cutoff.Basis

def mix (k : ℤ) (u v : List ℤ) : List ℤ :=
  List.zipWith (fun a b => a + k*b) u v

def pascal : ℕ → List ℤ
  | 0 => [1]
  | n+1 => mix 1 (0 :: pascal n) (pascal n ++ [0])

def convertRow (a : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, j => [a j]
  | n+1, j => mix (a j) (0 :: convertRow a n (j+1)) (pascal (n+1))

def positive (a : ℕ → ℤ) : Bool := (convertRow a 35 0).all fun x => decide (0 ≤ x)

noncomputable section
open Finset

def form (z y : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: L => a * y ^ L.length + z * form z y L

variable (z y : ℝ)

@[simp] theorem length_pascal (n : ℕ) : (pascal n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascal, mix, ih]

@[simp] theorem length_convert (a : ℕ → ℤ) (n j : ℕ) : (convertRow a n j).length = n+1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [convertRow, mix, ih, length_pascal]

theorem form_mix {u v : List ℤ} (k : ℤ) (h : u.length = v.length) :
    form z y (mix k u v) = form z y u + k * form z y v := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    simp [hv, mix, form]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hv : u.length = v.length := by simpa using h
      have hm : mix k (a::u) (b::v) = (a+k*b) :: mix k u v := rfl
      have hl : (mix k u v).length = u.length := by simp [mix, hv]
      rw [hm, form, hl, ih hv, form, form, hv]
      push_cast
      ring

theorem form_append (L : List ℤ) : form z y (L ++ [0]) = y * form z y L := by
  induction L with
  | nil => simp [form]
  | cons a L ih =>
    rw [List.cons_append, form, form, ih, List.length_append, List.length_singleton, pow_succ]
    ring

theorem form_pascal (n : ℕ) : form z y (pascal n) = (z+y)^n := by
  induction n with
  | zero => simp [pascal, form]
  | succ n ih =>
    rw [pascal, form_mix z y 1 (by simp), form_append, form, ih, pow_succ]
    push_cast
    ring

theorem form_eq (a : ℕ → ℤ) (n j : ℕ) :
    form z (1-z) (convertRow a n j) =
      ∑ k ∈ range (n+1), (a (j+k) : ℝ) * z^k := by
  induction n generalizing j with
  | zero => simp [convertRow, form]
  | succ n ih =>
    rw [convertRow, form_mix z (1-z) _ (by simp), form_pascal, form, ih,
      show z+(1-z) = 1 by ring, one_pow]
    conv_rhs => rw [sum_range_succ']
    rw [mul_sum]
    simp only [Int.cast_zero, zero_mul, zero_add, Nat.add_zero, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show j+1+k = j+(k+1) by omega, pow_succ]
    ring

theorem form_nonneg {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (L : List ℤ)
    (hL : L.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ form z y L := by
  induction L with
  | nil => simp [form]
  | cons a L ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    have ha : 0 ≤ (a : ℝ) := by exact_mod_cast hL.1
    have h := ih hL.2
    rw [form]
    positivity

theorem positive_sound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) {a : ℕ → ℤ}
    (ha : positive a = true) : 0 ≤ ∑ j ∈ range 36, (a j : ℝ) * z^j := by
  have h := form_nonneg hz (sub_nonneg.mpr hz') (convertRow a 35 0) ha
  rw [form_eq] at h
  simpa only [Nat.zero_add] using h

end
end Farhi.Cutoff.Basis
