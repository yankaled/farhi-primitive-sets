import Paper.Jets
import Paper.Weights
/-! §9. Propagation of coefficient errors. The transfer estimates for
the remainders in the complex sector are hypotheses, not proved here. -/
noncomputable section
open Real Filter Topology Asymptotics
namespace Farhi.Paper.Layers

def slopeTerm (s : ℝ) := b * (log b + γ - 5/4 + s) + Xi2/2
def normalPlain (P : ℝ) (k : ℕ) := 2^k/P * (F 0 (layer k) - 1)
def normalWeight (P C : ℝ) (k : ℕ) := 2^k/P * (value (W C 0) (layer k) - 1)
def plain (s : ℝ) (k : ℕ) :=
  -b/4*k^2 + b*k*log k + slopeTerm s*k - b*(log k)^2
def weighted (C : ℝ) (k : ℕ) := (C-Cstar)/2*k - 2*b*(log k)^2
def jetPlain (s : ℝ) (k : ℕ) :=
  -b/4 * ((k:ℝ)+1)*(k+2) + (b/2+b*log (2*b)+Xi2/2+b*s)*(k+1) +
    4*b*deriv (coef k) 2 - 2*b*deriv (deriv (coef k)) 1
def jetWeight (C : ℝ) (k : ℕ) :=
  (C-Cstar)/2*((k:ℝ)+1) - 4*b*deriv (deriv (coef k)) 1
def rem (k : ℕ) := (b-H k)^2 - H2 k - (log k)^2

theorem constant_term (k : ℕ) (s : ℝ) :
    jetPlain s k - plain s k =
    slopeTerm s + 5*b/4 + b*log k + b*((k:ℝ)+1)*(H k-log k-γ) - b*rem k := by
  have hd := neg_eq_iff_eq_neg.mp (log_over_square k)
  unfold jetPlain plain rem slopeTerm
  rw [hd,square_log_over_linear,Hstep,Real.log_mul (by norm_num : (2:ℝ)≠0) b_pos.ne']
  rw [show log 2 = b from rfl]
  have hx : ((k:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem weighted_term (k : ℕ) (C : ℝ) :
    jetWeight C k - weighted C k = (C-Cstar)/2 - 2*b*rem k := by
  unfold jetWeight weighted rem
  rw [square_log_over_linear]
  ring

theorem errors {k : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ log k) :
    |((k:ℝ)+1)*(H k-log k-γ)| ≤ 2 ∧ |rem k| ≤ 12 * log k := by
  obtain ⟨he,hke⟩ := hc hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he' : H k - log k - γ ≤ 1 := by nlinarith
  have hg : 0 ≤ γ := by unfold γ; linarith [one_half_lt_eulerMascheroniConstant]
  have hg' : γ ≤ 1 := by unfold γ; linarith [eulerMascheroniConstant_lt_two_thirds]
  have hb := b_pos
  have hb' : b ≤ 1 := by unfold b; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : |H k-b-log k| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |H k-b+log k| ≤ 4*log k := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := h2_bounds k
  constructor
  · rw [abs_of_nonneg (mul_nonneg (by positivity) he)]
    linarith
  · rw [show rem k = (H k-b-log k)*(H k-b+log k) - H2 k by unfold rem; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hh.1]
    linarith [mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)]

def logk (k : ℕ) := log k
def loglogScale (k : ℕ) := log k * log (log k)

theorem plain_error (s : ℝ) :
    (fun k => jetPlain s k - plain s k) =O[atTop] logk := by
  refine isBigO_iff.mpr ⟨|slopeTerm s + 5*b/4| + 15*b, ?_⟩
  have ht : Tendsto logk atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1)] with k hk hl
  change 1 ≤ log k at hl
  have h := errors hk hl
  have hb := b_pos
  have h1 := abs_le.mp (show |b*((k:ℝ)+1)*(H k-log k-γ)| ≤ b*2 by
    rw [mul_assoc,abs_mul,abs_of_pos hb]; gcongr; exact h.1)
  have h2 := abs_le.mp (show |b*rem k| ≤ b*(12*log k) by
    rw [abs_mul,abs_of_pos hb]; gcongr; exact h.2)
  have h3 := abs_le.mp (show |slopeTerm s+5*b/4| ≤ |slopeTerm s+5*b/4| * log k from
    le_mul_of_one_le_right (abs_nonneg _) hl)
  rw [constant_term,Real.norm_eq_abs, Real.norm_eq_abs,logk,abs_of_pos (show 0 < log k by linarith)]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem weight_error (C : ℝ) :
    (fun k => jetWeight C k - weighted C k) =O[atTop] loglogScale := by
  refine isBigO_iff.mpr ⟨|(C-Cstar)/2| + 24*b, ?_⟩
  have ht : Tendsto logk atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with k hk hl hll
  change 1 ≤ log k at hl
  change 1 ≤ log (log k) at hll
  have hb := b_pos
  have h2 := (errors hk hl).2
  rw [weighted_term,Real.norm_eq_abs,Real.norm_eq_abs,loglogScale,
    abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ log k) (by linarith : 0 ≤ log (log k)))]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*b)]
  calc
    _ ≤ (|(C-Cstar)/2| + 24*b) * log k := by
      nlinarith [abs_nonneg ((C-Cstar)/2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hll) (by positivity)

theorem transfer {f g h r : ℕ → ℝ} (h₁ : (fun k => f k - g k) =O[atTop] r)
    (h₂ : (fun k => g k - h k) =O[atTop] r) : (fun k => f k - h k) =O[atTop] r := by
  simpa only [sub_add_sub_cancel] using h₁.add h₂

/-- Here P denotes P(2) and s denotes P'(2)/P(2). The two input estimates
are after contour transfer, including restoration of the tails and the
Laplace weight comparison. -/
theorem layers_of_transfer {P s : ℝ}
    (h₀ : (fun k => normalPlain P k - jetPlain s k) =O[atTop] logk)
    (h₁ : ∀ C, (fun k => normalWeight P C k - jetWeight C k) =O[atTop] loglogScale) :
    ((fun k => normalPlain P k - plain s k) =O[atTop] logk) ∧
    ∀ C, (fun k => normalWeight P C k - weighted C k) =O[atTop] loglogScale :=
  ⟨transfer h₀ (plain_error s), fun C => transfer (h₁ C) (weight_error C)⟩
end Farhi.Paper.Layers
