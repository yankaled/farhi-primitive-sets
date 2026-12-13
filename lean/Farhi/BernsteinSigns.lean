import Farhi.BernsteinBasis

/-! Kernel-checked signs of the derivatives and of consecutive tail differences. -/

namespace Farhi.Cutoff

def derivativeRow (e j : ℕ) : ℤ := c e j * (6*(j : ℤ))
def stepRow (e j : ℕ) : ℤ := 2*c e j - c (e+1) j

def signs (e : ℕ) := Basis.positive (derivativeRow e) && Basis.positive (stepRow e)

set_option maxRecDepth 5000 in
private theorem all_signs : ∀ e : Fin 11, signs e.val = true := by decide +kernel

theorem signs_ok (e : ℕ) : signs e = true := by
  rcases le_or_gt 10 e with he | he
  · have h10 := all_signs ⟨10,by decide⟩
    change signs 10 = true at h10
    unfold signs derivativeRow stepRow at h10 ⊢
    rw [c_cap e he, c_cap (e+1) (by omega)]
    exact h10
  exact all_signs ⟨e,by omega⟩

end Farhi.Cutoff
