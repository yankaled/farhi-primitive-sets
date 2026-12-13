import Farhi.Basic

/-! Integer residues and their evaluation in the cutoff certificate. -/
namespace Farhi.Cutoff

def v : ℕ → ℤ
  | 0 => 10
  | 1 => -3
  | 2 => -7
  | 3 => 3
  | _ => -3

/-- Omit the first pair because its index is zero. -/
def terms (c d : ℕ → ℤ) : List (ℕ × ℤ) :=
  ((List.range 36).flatMap fun j => (List.range 5).map fun i =>
    (6*j+i, v i * (((6*j+i : ℕ) : ℤ)*d j - 2*(i:ℤ)*c j))).tail

noncomputable def value (L : List (ℕ × ℤ)) (l : ℝ) : ℝ :=
  (L.map fun ru => (ru.2 : ℝ) / (l + ru.1)).sum

end Farhi.Cutoff
