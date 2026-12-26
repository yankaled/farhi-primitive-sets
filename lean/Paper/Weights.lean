import Paper.Constants
import Farhi.TailResult
import Farhi.HighLayers

/-! Literal weights of §§1 and 10, including their domain. C and D vary
independently: §1 uses D=0, §10 fixes C=C*. -/
noncomputable section
open Real Filter Topology Finset
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper
def L (n : ℕ) := log n
def Y (n : ℕ) := log (L n)
def coeff (C D : ℝ) (n : ℕ) := 2*b*(Y n - log (Y n)) + C + D * (log (Y n) / Y n)
def W (C D : ℝ) (n : ℕ) := 1 / (n * L n) + coeff C D n / (n * L n ^ 2)
def value (f : ℕ → ℝ) (A : Set ℕ) := ∑' n : A, f n.val
def converges (f : ℕ → ℝ) (A : Set ℕ) := Summable (fun n : A => f n.val)
def strictTail (f : ℕ → ℝ) (X : ℕ) :=
  ∀ A : Set ℕ, Primitive A → Above X A → converges f A ∧ value f A < 1
def sharpTail (f : ℕ → ℝ) (X : ℕ) :=
  strictTail f X ∧ IsLUB {y | ∃ A : Set ℕ, Primitive A ∧ Above X A ∧ value f A = y} 1

theorem weight_id (C D : ℝ) (n : ℕ) :
    W C D n = 1 / (n * L n) + (2*b*(Y n - log (Y n)) + C) / (n * L n ^ 2) +
      D * log (Y n) / (n * L n ^ 2 * Y n) := by
  unfold W coeff
  rw [add_div, ← add_assoc, ← mul_div_assoc, div_div, mul_comm (Y n)]

theorem L_top : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem Y_top : Tendsto Y atTop atTop := tendsto_log_atTop.comp L_top

theorem coeff_bounds (C D : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ coeff C D n ∧ coeff C D n ≤ L n := by
  have hb := b_pos
  filter_upwards [Y_top.eventually (eventually_ge_atTop 1),
    Y_top.eventually (eventually_ge_atTop ((|C|+|D|)/b)),
    Y_top.eventually (eventually_ge_atTop (4*b+2)),
    L_top.eventually (eventually_gt_atTop 0)] with n hn hC he hl
  have hy : 0 < Y n := by linarith
  have hc := (div_le_iff₀ hb).mp hC
  have hlog := Real.log_le_sub_one_of_pos hy
  have hlog' := Real.log_nonneg hn
  have hj : log (Y n) ≤ Y n / 2 := by
    have hx := log_le_sub_one_of_pos (half_pos hy)
    rw [log_div hy.ne' (by norm_num)] at hx
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hd : |D * (log (Y n) / Y n)| ≤ |D| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hlog' hy.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hy).mpr (by linarith))
  have hx := quadratic_le_exp_of_nonneg hy.le
  rw [show exp (Y n) = L n from exp_log hl] at hx
  have hb' : b ≤ 1 := by unfold b; linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold coeff
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  constructor
  · nlinarith [neg_abs_le C]
  · nlinarith [le_abs_self C]

theorem W_bounds (C D : ℝ) :
    ∀ᶠ n in atTop, w 0 n ≤ W C D n ∧ W C D n ≤ 2 * w 0 n := by
  filter_upwards [coeff_bounds C D, eventually_ge_atTop 2] with n hc hn
  have hl : 0 < L n := Farhi.log_pos hn
  have hn' : 0 < n := by omega
  unfold W w
  rw [add_zero]
  change 1 / (n * L n) ≤ _ ∧ _ ≤ 2 * (1 / (n * L n))
  constructor
  · exact le_add_of_nonneg_right (div_nonneg hc.1 (by positivity))
  · field_simp
    linarith [hc.2]

theorem W_summable (C D : ℝ) {A : Set ℕ} (ha : Primitive A) :
    converges (W C D) A := by
  have hs := ((sharp_erdos_sums (le_refl (0:ℝ))).1 A ha).mul_left 2
  apply hs.of_norm_bounded_eventually
  have he : Tendsto (fun n : A => n.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [he.eventually (W_bounds C D)] with n hn
  rw [Real.norm_of_nonneg ((w_pos le_rfl (ha.1 n n.property)).le.trans hn.1)]
  exact hn.2

theorem sharp_of_strict {C D : ℝ} {X : ℕ} (hs : strictTail (W C D) X) :
    sharpTail (W C D) X := by
  refine ⟨hs, ?_, ?_⟩
  · rintro _ ⟨A,ha,hx,rfl⟩
    exact (hs A ha hx).2.le
  · intro c hc
    by_contra! hlt
    obtain ⟨N,hN⟩ := eventually_atTop.1 (W_bounds C D)
    obtain ⟨S,hS,hX,hw⟩ := high_challenger (le_refl (0:ℝ)) hlt (max N X)
    have he : value (W C D) ↑S ≤ c := hc ⟨↑S,hS,fun n hn => (le_max_right _ _).trans (hX n hn),rfl⟩
    rw [value,Finset.tsum_subtype'] at he
    exact hw.not_ge ((sum_le_sum fun n hn => (hN n ((le_max_left _ _).trans (hX n hn))).1).trans he)

/-- A level eventually avoids every fixed finite initial segment.
This only needs Ω to be single-valued, and avoids a growth assumption. -/
theorem layers_above (N : ℕ) : ∀ᶠ k in atTop, Above N (layer k) := by
  filter_upwards [eventually_gt_atTop ((range N).sup fun i => Ω i)] with k hk n hn
  by_contra! hlt
  have hu := Finset.le_sup (f := fun i => Ω i) (mem_range.mpr hlt)
  exact hk.not_ge ((show Ω n = k from hn) ▸ hu)
end Farhi.Paper
