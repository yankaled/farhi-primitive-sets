import Farhi.Envelope
import Farhi.OddBounds

/-!
# The three reciprocal zeta estimates

Combine the quadrature bounds with the checked polynomial certificates.
-/

noncomputable section
namespace Farhi

theorem V_le_inv {t : ℝ} (ht : 0 < t) : V (Real.exp (-t)) ≤ 1 / oddZ t := by
  have hp := oddZ_pos ht
  have hu := oddZ_le_Zplus ht
  exact ((le_div_iff₀ (hp.trans_le hu)).mpr (V_le ht)).trans (one_div_le_one_div_of_le hp hu)

theorem inv_le_U {t : ℝ} (ht : 0 < t) : 1 / oddZ t ≤ U (Real.exp (-t)) := by
  have hp := Zminus_pos ht
  exact (one_div_le_one_div_of_le hp (Zminus_le_oddZ ht)).trans
    ((div_le_iff₀ hp).mpr (U_ge ht))

theorem inv_le_Ustar {t : ℝ} (ht : 0 < t) : 1 / oddZ t ≤ Ustar t := by
  have hp := Zminus_pos ht
  exact (one_div_le_one_div_of_le hp (Zminus_le_oddZ ht)).trans
    ((div_le_iff₀ hp).mpr (Ustar_ge ht))

end Farhi
