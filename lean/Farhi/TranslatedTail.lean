import Farhi.Arbitrary
import Farhi.TailResult

/-! A quantitative bound for the unrestricted fixed shift on a tail. -/
namespace Farhi

/-- A single logarithmic threshold works simultaneously for every shift ≥ -C. -/
theorem cubic_tail {C : ℝ} (hC : 0 ≤ C) {X : ℕ} (hX : 49 * (C+20)^3 ≤ Real.log X)
    {h : ℝ} (hh : -C ≤ h) : TailSharp X h := by
  have hp : (0:ℝ) < X := by
    have hpos := (cubic_exceeds C hC).trans_le hX
    have hx : X ≠ 0 := by
      intro h
      rw [h,Nat.cast_zero,Real.log_zero] at hpos
      exact hC.not_gt hpos
    exact_mod_cast Nat.pos_of_ne_zero hx
  have hl (n : ℕ) (hn : X ≤ n) : 49 * (C+20)^3 ≤ Real.log n :=
    hX.trans (Real.log_le_log hp (by exact_mod_cast hn))
  obtain ⟨v,hv,hw⟩ := cubic_certificate C hC
  exact tail_sharp_of_certificate
    (M := X) (u := -C) (fun n hn => by linarith only [(cubic_exceeds C hC).trans_le (hl _ hn)])
    hv (fun n hn => hw n (hl n hn)) le_rfl hh

theorem every_fixed_shift (h : ℝ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → TailSharp X h := by
  obtain ⟨N,hl,v,hv,hw⟩ := arbitrary_certificate (max 0 (-h)) (le_max_left _ _)
  refine ⟨N,fun X hx => tail_sharp_of_certificate ?_ hv hw hx ?_⟩
  · intro n hn
    linarith only [hl n hn]
  · linarith only [le_max_right (0:ℝ) (-h)]

end Farhi
