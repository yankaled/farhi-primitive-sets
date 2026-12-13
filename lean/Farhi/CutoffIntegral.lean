import Farhi.BernsteinData
import Farhi.CutoffDefs

/-! Evaluating the entrance bound in Appendix C.
All 180 exponential terms are integrated before removing the constant
coefficient. There is a separate check at parameter zero. -/
noncomputable section
namespace Farhi.Cutoff
open Finset MeasureTheory
open Transform (decay x Integral)

private theorem many {S : Finset ℕ} {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ i ∈ S, Integral (f i) (a i)) :
    Integral (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, a i) := by
  have hi := fun i (hi : i ∈ S) => (h i hi).ok
  refine ⟨integrable_finset_sum S hi, ?_⟩
  rw [integral_finset_sum S hi]
  exact sum_congr rfl fun i hi => (h i hi).eq

private theorem V_series (t : ℝ) :
    (∑ i ∈ range 5, (v i : ℝ) * decay i t) = 10 * V (x t) := by
  have he (i : ℕ) : decay (i : ℝ) t = x t ^ i := by
    unfold decay x
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  norm_num [sum_range_succ, v, V]
  ring

private theorem zero_v : ∑ i ∈ range 5, (v i : ℝ) = 0 := by
  norm_num [sum_range_succ,v]

def u (a b : ℕ → ℤ) (j i : ℕ) : ℤ :=
  v i * (((6*j+i : ℕ) : ℤ)*b j - 2*(i:ℤ)*a j)

private theorem flat_sum {α : Type} (f : ℕ → ℕ → α) (g : α → ℝ) (n k : ℕ) :
    (((List.range n).flatMap fun j => (List.range k).map (f j)).map g).sum =
      ∑ j ∈ range n, ∑ i ∈ range k, g (f j i) := by
  have row (j : ℕ) : (((List.range k).map (f j)).map g).sum =
      ∑ i ∈ range k, g (f j i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.map_append,
        List.sum_append, ih, sum_range_succ]; simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, row]

theorem value_eq (a b : ℕ → ℤ) (l : ℝ) :
    value (terms a b) l = ∑ j ∈ range 36, ∑ i ∈ range 5,
      (u a b j i : ℝ) / (l + (6*(j:ℝ)+i)) := by
  let f := fun j i : ℕ => (6*j+i, u a b j i)
  let g := fun p : ℕ × ℤ => (p.2:ℝ)/(l+p.1)
  have he : (List.range 36).flatMap (fun j => (List.range 5).map (f j)) =
      f 0 0 :: terms a b := by rfl
  have h := flat_sum f g 36 5
  rw [he, List.map_cons, List.sum_cons, show g (f 0 0) = 0 by simp [g,f,u], zero_add] at h
  unfold value
  refine h.trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
  simp [f, g]

private def part (e j i : ℕ) (l t : ℝ) :=
  (v i : ℝ) * (2 * (l + 6*j) * (c e j : ℝ) - l*(c (e+1) j : ℝ)) *
    decay (l + (6*(j:ℝ)+i)) t

private def moment (e j i : ℕ) (l : ℝ) :=
  (v i : ℝ) * (2 * (c e j : ℝ) - (c (e+1) j : ℝ)) +
    (u (c e) (c (e+1)) j i : ℝ)/(l + (6*(j:ℝ)+i))

private theorem part_integral {e : ℕ} {l : ℝ} (hl : 0 ≤ l) (ho : e = 0 → 0 < l)
    (j i : ℕ) : Integral (part e j i l) (moment e j i l) := by
  by_cases h : 0 < l + (6*(j:ℝ)+i)
  · have hd : Integral (decay (l + (6*(j:ℝ)+i))) (1/(l + (6*(j:ℝ)+i))) := by
      refine (Transform.decay_integral h 0).congr (fun t => ?_) ?_ <;> simp
    refine (hd.scale ((v i : ℝ) * (2 * (l + 6*j) * (c e j : ℝ) -
      l*(c (e+1) j : ℝ)))).congr (fun _ => rfl) ?_
    unfold moment u
    push_cast
    field_simp
    ring
  have hj : j = 0 := by
    by_contra h'
    have hp : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h'
    exact h (by positivity)
  have he : 0 < e := Nat.pos_of_ne_zero fun he => h (by have := ho he; positivity)
  subst j
  unfold part
  simp [moment, u, c_zero e he, c_zero (e+1) (by omega)]
  exact ⟨integrable_zero _ _ _, integral_zero _ _⟩


private theorem add_decay (l : ℝ) (j i : ℕ) (t : ℝ) :
    decay (l + (6*(j:ℝ)+i)) t = decay l t * decay (6*(j:ℝ)) t * decay i t := by
  unfold decay
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem sum_parts (e : ℕ) (l t : ℝ) :
    ∑ j ∈ range 36, ∑ i ∈ range 5, part e j i l t =
      1000000 * (decay l t * V (x t) * (D e t + l * (B e t - B (e+1) t/2))) := by
  have row (j : ℕ) : ∑ i ∈ range 5, part e j i l t =
      10 * V (x t) * decay l t *
      (2 * ((c e j : ℝ) * (6*j) * decay (6*j) t) +
        l*(2*((c e j : ℝ)*decay (6*j) t) - (c (e+1) j : ℝ)*decay (6*j) t)) := by
    rw [← V_series, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [part, add_decay]
    ring
  simp_rw [row]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    ← mul_sum, D_eq, B_eq, B_eq]
  ring

private theorem sum_moments (e : ℕ) (l : ℝ) :
    ∑ j ∈ range 36, ∑ i ∈ range 5, moment e j i l =
      value (terms (c e) (c (e+1))) l := by
  rw [value_eq]
  refine sum_congr rfl fun j _ => ?_
  unfold moment
  rw [sum_add_distrib, ← sum_mul, zero_v, zero_mul, zero_add]

/-- The total mass lower bound is a rational function of the log of the odd part. -/
theorem cutoff_integral {e : ℕ} {l : ℝ} (hl : 0 ≤ l) (ho : e = 0 → 0 < l) :
    Integral (fun t => decay l t * V (x t) * (D e t + l * (B e t - B (e+1) t/2)))
      (value (terms (c e) (c (e+1))) l / 1000000) := by
  have h : Integral (fun t => ∑ j ∈ range 36, ∑ i ∈ range 5, part e j i l t)
      (∑ j ∈ range 36, ∑ i ∈ range 5, moment e j i l) :=
    many (f := fun j t => ∑ i ∈ range 5, part e j i l t)
      (fun j _ => many (f := fun i => part e j i l) (fun i _ => part_integral hl ho j i))
  refine (h.scale (1/1000000)).congr (fun t => ?_) ?_
  · rw [sum_parts]
    ring
  · rw [sum_moments]
    ring

end Farhi.Cutoff

