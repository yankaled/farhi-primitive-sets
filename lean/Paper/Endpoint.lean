import Paper.BinaryLaw
import Paper.Lower
/-! §§7,10. Integrated domination for the exact exit law. The two
analytic estimates still needed are stated separately below. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Farhi.Paper

def actual (α : ℝ) := Jlaw (combine (Binary.B α))

def profile (α K : ℝ) (n : ℕ) (t : ℝ) :=
  let H := Odd.H t
  exp (-(L n)*t) * (1+t*(2*b*(H-log H)+betaStar+2*b*α*(log H/H)-K/H^2)) / n

def truncated (α K σ : ℝ) (n : ℕ) (t : ℝ) :=
  if L n ≤ exp (σ * Odd.H t) then profile α K n t else 0

/-- Pointwise estimate (local) on exactly the retained range L ≤ t^(-σ),
with one error constant for all n. The derivative is only needed a.e. -/
def LocalEstimate (α K σ δ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᵐ t : ℝ, t ∈ Ioo 0 δ → L n ≤ exp (σ * Odd.H t) →
    profile α K n t ≤ actual α n t

/-- The scalar integral estimate after truncation. Here weight uses
the nonnegative part, so the assertion is used for small δ. -/
def ScalarEstimate (α K σ δ : ℝ) : Prop :=
  Tendsto (fun n => Y n * (normalized (integralMass (truncated α K σ) δ) n -
    coeff Cstar (2*b*α) n)) atTop (𝓝 shift)

def UpperInput (α : ℝ) : Prop :=
  ∃ K σ δ : ℝ, 0 ≤ K ∧ 1 < σ ∧ 0 < δ ∧ δ ≤ exp (-10000) ∧
    LocalEstimate α K σ δ ∧ ScalarEstimate α K σ δ

theorem integrated {α K σ δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (h0 : 0 < δ)
    (hd : δ ≤ exp (-10000)) (he : LocalEstimate α K σ δ) {n : ℕ} (hn : 2 ≤ n) :
    integralMass (truncated α K σ) δ n ≤ integralMass (actual α) δ n := by
  have hd' := hd.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  have hl := realize h0 hd' (Binary.binary_law ha ha' hd)
  have hs : Primitive (↑({n} : Finset ℕ) : Set ℕ) := by simp [Primitive,hn]
  have hw : weight (actual α) δ n ≤ 1 := by
    simpa only [Finset.sum_singleton,actual] using flux_fin hl (law_limit _ hd') {n} hs
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hw)
  apply lintegral_mono_ae
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [he n hn] with t ht hm
  unfold truncated
  split
  · next h => exact ENNReal.ofReal_le_ofReal (ht hm h)
  · simp

theorem upper_reduction {α C D : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (hi : UpperInput α)
    (hc : C ≤ Cstar) (hd : D ≤ 2*b*α) : ∀ᶠ X in atTop, sharpTail (W C D) X := by
  obtain ⟨K,σ,δ,_,_,hδ,hs,he,hl⟩ := hi
  have hs' := hs.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  refine upper_of_local (realize hδ hs' (Binary.binary_law ha ha' hs)) (law_limit _ hs') ?_
  filter_upwards [hl.eventually (lt_mem_nhds shift_pos),Y_top.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop 2] with n hn hy h2
  apply lt_of_lt_of_le _ (integrated ha ha' hδ hs he h2)
  apply norm_lt h2
  rw [norm_W C D n h2]
  have hy' : 0 < Y n := by linarith
  have hle : coeff C D n ≤ coeff Cstar (2*b*α) n :=
    add_le_add (add_le_add le_rfl hc)
      (mul_le_mul_of_nonneg_right hd (div_nonneg (Real.log_pos hy).le hy'.le))
  exact hle.trans_lt (sub_pos.mp (pos_of_mul_pos_right hn hy'.le))
end Farhi.Paper
