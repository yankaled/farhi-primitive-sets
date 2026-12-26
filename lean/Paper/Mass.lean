import Farhi.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Data.Nat.Factorization.Basic

/-! Section 4. A finite marginal and its total mass on an arbitrary set of distinct
exponent vectors. There is no geometric-law restriction on the odd primes. -/
noncomputable section
open Finset MeasureTheory Filter Topology
namespace Farhi.Paper

abbrev Law := ℕ → ℕ → ℝ → ℝ

def cell (T : Law) (p j : ℕ) (t : ℝ) := T p j t - T p (j+1) t
def rate (T : Law) (p j : ℕ) (t : ℝ) := -deriv (T p (j+1)) t
def mass (T : Law) (P : Finset ℕ) (n : ℕ) (t : ℝ) :=
  ∏ p ∈ P, cell T p (n.factorization p) t
def total (T : Law) (P D : Finset ℕ) (t : ℝ) := ∑ n ∈ D, mass T P n t
def edge (T : Law) (P : Finset ℕ) (n p : ℕ) (t : ℝ) :=
  (∏ r ∈ P.erase p, cell T r (n.factorization r) t) * rate T p (n.factorization p) t

/-- Only the properties needed on the indicated interval. It suffices that
the tails stay nonnegative, even if some mass escapes to infinity. -/
structure Laws (T : Law) (δ : ℝ) : Prop where
  pos : 0 < δ
  one : ∀ p : ℕ, p.Prime → ∀ t ∈ Set.Ioc 0 δ, T p 0 t = 1
  nn : ∀ p : ℕ, p.Prime → ∀ j, ∀ t ∈ Set.Ioc 0 δ, 0 ≤ T p j t
  strict : ∀ p : ℕ, p.Prime → ∀ j, ∀ t ∈ Set.Ioc 0 δ, 0 < cell T p j t
  anti : ∀ p : ℕ, p.Prime → ∀ j, AntitoneOn (T p j) (Set.Ioc 0 δ)
  ac : ∀ p : ℕ, p.Prime → ∀ j, ∀ a ∈ Set.Ioc 0 δ, AbsolutelyContinuousOnInterval (T p j) a δ

variable {T : Law} {P D : Finset ℕ} {δ t a : ℝ}

theorem total_le (h : Laws T δ) (ht : t ∈ Set.Ioc 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hpos : ∀ n ∈ D, 0 < n) (hfull : ∀ n ∈ D, n.primeFactors ⊆ P) :
    total T P D t ≤ 1 := by
  classical
  let box := fun p => range (D.sup (fun n => n.factorization p) + 1)
  let f := fun n : ℕ => fun (p : ℕ) (_ : p ∈ P) => n.factorization p
  let g := fun v : ∀ p ∈ P, ℕ => ∏ x ∈ P.attach, cell T x.val (v x.val x.property) t
  have inj : Set.InjOn f D := by
    intro m hm n hn he
    apply Nat.eq_of_factorization_eq (hpos m hm).ne' (hpos n hn).ne'
    intro p
    by_cases hmem : p ∈ P
    · exact congrFun (congrFun he p) hmem
    have hm' : p ∉ m.primeFactors := fun q => hmem (hfull m hm q)
    have hn' : p ∉ n.primeFactors := fun q => hmem (hfull n hn q)
    simp only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hm' hn'
    exact hm'.trans hn'.symm
  have sub : D.image f ⊆ P.pi box := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact Finset.mem_pi.mpr fun p _ => mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun m : ℕ => m.factorization p) hn))
  calc
    total T P D t = ∑ v ∈ D.image f, g v := by
      rw [sum_image inj]
      exact sum_congr rfl fun n _ => (prod_attach P (fun p => cell T p (n.factorization p) t)).symm
    _ ≤ ∑ v ∈ P.pi box, g v := sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
      prod_nonneg fun x _ => (h.strict _ (hp _ x.property) _ _ ht).le
    _ = ∏ p ∈ P, ∑ j ∈ box p, cell T p j t :=
      (Finset.prod_sum (κ := fun _ => ℕ) P box (fun p j => cell T p j t)).symm
    _ ≤ 1 := by
      refine prod_le_one (fun p hP => sum_nonneg fun j _ => (h.strict p (hp p hP) j _ ht).le) ?_
      intro p hP
      unfold box cell
      rw [sum_range_sub' (fun j => T p j t), h.one p (hp p hP) _ ht]
      exact sub_le_self _ (h.nn p (hp p hP) _ _ ht)

theorem total_ac (h : Laws T δ) (ha : a ∈ Set.Ioc 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Finset ℕ) :
    AbsolutelyContinuousOnInterval (total T P D) a δ := by
  have H (n : ℕ) : AbsolutelyContinuousOnInterval (mass T P n) a δ := by
    unfold mass
    induction P using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact ((LipschitzWith.const _).lipschitzOnWith).absolutelyContinuousOnInterval
    | @insert p P hmem ih =>
      simp only [prod_insert hmem]
      have h1 := h.ac p (hp p (mem_insert_self _ _))
      exact ((h1 _ _ ha).sub (h1 _ _ ha)).fun_mul (ih (fun i hi => hp i (mem_insert_of_mem hi)))
  unfold total
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ((LipschitzWith.const _).lipschitzOnWith).absolutelyContinuousOnInterval
  | @insert n D hn ih =>
    simp only [sum_insert hn]
    exact (H n).add ih
end Farhi.Paper
