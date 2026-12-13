import Farhi.CutoffPoly
import Farhi.BernsteinData

/-!
# Verification of the eleven cutoff polynomials

Every row is evaluated in the Lean kernel. The positivity theorem
applies to all real `l` above the stated cutoff.
-/

namespace Farhi.Cutoff

set_option maxRecDepth 12000

private theorem row0 : passes 0 (terms (c 0) (c 1)) = true := by decide +kernel
private theorem row1 : passes 1 (terms (c 1) (c 2)) = true := by decide +kernel
private theorem row2 : passes 2 (terms (c 2) (c 3)) = true := by decide +kernel
private theorem row3 : passes 3 (terms (c 3) (c 4)) = true := by decide +kernel
private theorem row4 : passes 4 (terms (c 4) (c 5)) = true := by decide +kernel
private theorem row5 : passes 5 (terms (c 5) (c 6)) = true := by decide +kernel
private theorem row6 : passes 6 (terms (c 6) (c 7)) = true := by decide +kernel
private theorem row7 : passes 7 (terms (c 7) (c 8)) = true := by decide +kernel
private theorem row8 : passes 8 (terms (c 8) (c 9)) = true := by decide +kernel
private theorem row9 : passes 9 (terms (c 9) (c 10)) = true := by decide +kernel
private theorem row10 : passes 10 (terms (c 10) (c 11)) = true := by decide +kernel

theorem all_rows {e : ℕ} (he : e ≤ 10) : passes e (terms (c e) (c (e+1))) = true := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

theorem row_bound {e : ℕ} (he : e ≤ 10) {l : ℝ} (hl : 0 ≤ l)
    (hlo : 6.9 - 0.694*e ≤ l) :
    20*50000 < (l + 0.693*e - 0.01) * value (terms (c e) (c (e+1))) l :=
  passes_sound (all_rows he) hl hlo

end Farhi.Cutoff

