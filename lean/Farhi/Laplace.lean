import Farhi.Rational
import Farhi.EnvelopeDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Evaluate the Laplace transforms by linearity, retaining integrability. -/
noncomputable section
open MeasureTheory
namespace Farhi.Transform

structure Integral (f : ℝ → ℝ) (b : ℝ) : Prop where
  ok : IntegrableOn f (Set.Ioi 0)
  eq : (∫ t in Set.Ioi (0 : ℝ), f t) = b

namespace Integral
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (hf : Integral f a) (hg : Integral g b) :
    Integral (fun t => f t + g t) (a+b) := by
  refine ⟨hf.ok.add hg.ok, ?_⟩
  rw [integral_add hf.ok hg.ok, hf.eq, hg.eq]

theorem sub (hf : Integral f a) (hg : Integral g b) :
    Integral (fun t => f t - g t) (a-b) := by
  refine ⟨hf.ok.sub hg.ok, ?_⟩
  rw [integral_sub hf.ok hg.ok, hf.eq, hg.eq]

theorem scale (c : ℝ) (hf : Integral f a) :
    Integral (fun t => c * f t) (c*a) := by
  refine ⟨hf.ok.const_mul c, ?_⟩
  rw [integral_const_mul, hf.eq]

theorem congr (hf : Integral f a) (he : ∀ t, f t = g t) (he' : a = b) :
    Integral g b := by
  rw [← funext he, ← he']
  exact hf

theorem le (hf : Integral f a) (hg : Integral g b) (he : ∀ t, 0 < t → f t ≤ g t) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.ok hg.ok measurableSet_Ioi he

end Integral

def decay (s t : ℝ) := Real.exp (-s*t)
def x (t : ℝ) := Real.exp (-t)

theorem decay_shift (s t : ℝ) (k : ℕ) :
    decay (s+k) t = decay s t * x t ^ k := by
  unfold decay x
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem decay_integral {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integral (fun t => decay s t * x t ^ k) (1/(s+k)) := by
  have h : -(s + (k : ℝ)) < 0 := by exact neg_neg_of_pos (by positivity)
  simp_rw [← decay_shift]
  refine ⟨integrableOn_exp_mul_Ioi h 0, ?_⟩
  unfold decay
  rw [integral_exp_mul_Ioi h 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

theorem V_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t)) (B s) := by
  have d := decay_integral hs
  have hw := ((((d 0).sub ((d 1).scale (3/10))).sub ((d 2).scale (7/10))).add
    ((d 3).scale (3/10))).sub ((d 4).scale (3/10))
  refine hw.congr (fun t => ?_) ?_
  · unfold V
    ring
  · unfold B
    push_cast
    ring

theorem U_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * U (x t)) (C s) := by
  have d := decay_integral hs
  have hw := (((d 0).sub ((d 2).scale (3/2))).add (d 3)).sub ((d 4).scale (1/2))
  refine hw.congr (fun t => ?_) ?_
  · unfold U
    ring
  · unfold C
    push_cast
    ring

theorem decay_one (s t : ℝ) : decay (s+1) t = decay s t * x t := by
  simpa using decay_shift s t 1

theorem decay_two (s t : ℝ) : decay (s+2) t = decay s t * x t ^ 2 := by
  simpa using decay_shift s t 2

def base (s t : ℝ) := decay s t * V (x t) * (1 - x t / 2) * s

theorem A_integral {s : ℝ} (hs : 0 < s) :
    Integral (base s) (A s) := by
  have h := V_integral (show 0 < s+1 by positivity)
  refine (((V_integral hs).sub (h.scale (1/2))).scale s).congr (fun t => ?_) ?_
  · unfold base
    rw [decay_one]
    ring
  · unfold A
    ring

theorem P_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t) * (1 - (x t)^2 / 4) * s) (P s) := by
  have h := V_integral (show 0 < s+2 by positivity)
  refine (((V_integral hs).sub (h.scale (1/4))).scale s).congr (fun t => ?_) ?_
  · rw [decay_two]
    ring
  · unfold P
    ring

theorem G_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * U (x t) * ((1 - x t / 2)*(s + 0.55*x t) - x t/2))
      (G s) := by
  have h := U_integral (show 0 < s+1 by positivity)
  have h' := U_integral (show 0 < s+2 by positivity)
  have h₀ := ((U_integral hs).sub (h.scale (1/2))).scale s
  refine ((h₀.add (h.scale (1/20))).sub (h'.scale (11/40))).congr (fun t => ?_) ?_
  · rw [decay_one, decay_two]
    ring
  · unfold G
    ring

theorem even_integral {s : ℝ} (hs : 0 < s) (r : ℝ) :
    Integral (fun t => decay s t * V (x t) * ((1 - x t / 2)*s + r*x t/2))
      (A s + r * B (s+1)/2) := by
  have h := V_integral (show 0 < s+1 by positivity)
  refine ((A_integral hs).add (h.scale (r/2))).congr (fun t => ?_) ?_
  · unfold base
    rw [decay_one]
    ring
  · ring

theorem odd_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t) * (1 - x t / 2) *
        (s + s * Real.exp (-(1+t)*(s/2))))
      (A s + 2/3 * Real.exp (-s/2) * A (3*s/2)) := by
  have h := A_integral (show 0 < 3*s/2 by positivity)
  refine ((A_integral hs).add (h.scale (2/3 * Real.exp (-s/2)))).congr (fun t => ?_) rfl
  have he : Real.exp (-s/2) * decay (3*s/2) t = decay s t * Real.exp (-(1+t)*(s/2)) := by
    unfold decay
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold base
  linear_combination (s * V (x t) * (1 - x t / 2)) * he

end Farhi.Transform
