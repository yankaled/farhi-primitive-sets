import LayerAsymptotics
import UniformJumps

/- GrowthLimit -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.ViaLayers
open Layers

theorem two_pow {k n : ℕ} (hk : 0 < k) (hn : n ∈ layer k) : 2^k ≤ n := by
  have hp := (layer_primitive hk).1 n hn
  have he : Ω n = k := hn
  rw [← he, ArithmeticFunction.cardFactors_apply]
  simpa only [Nat.prod_primeFactorsList (show n ≠ 0 by omega)] using
    n.primeFactorsList.pow_card_le_prod 2 (fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le)

theorem plain_limit : Tendsto (fun k => Farhi.F 0 (layer k)) atTop (𝓝 1) := by
  obtain ⟨C,hC,hb⟩ := Final.theorem14.2.exists_pos
  let s := b*(log b+γ-5/4+deriv P 2/P2)+Xi2/2
  have hp := euler_two.2
  have hpos := b_pos
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ)<2 by norm_num)).const_mul
    ((C+3*b+|s|)*P2)
  rw [mul_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hb.bound,eventually_ge_atTop 1] with k he hk
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn' : 0 < (k:ℝ) := by linarith
  have hj := Real.log_nonneg hn
  have hu : log k ≤ k := by linarith [log_le_sub_one_of_pos hn']
  have hk2 : (k:ℝ) ≤ k^2 := by nlinarith
  change ‖2^k / P2 * (Farhi.F 0 (layer k)-1) -
    (-b/4*(k:ℝ)^2+b*k*log k+s*k-b*(log k)^2)‖ ≤ C*‖log k‖ at he
  rw [Real.norm_of_nonneg hj,Real.norm_eq_abs,abs_le] at he
  have hv : |(2:ℝ)^k / P2 * (Farhi.F 0 (layer k)-1)| ≤ (C+3*b+|s|)*k^2 := by
    have h1 := mul_le_mul_of_nonneg_left (hu.trans hk2) hC.le
    have h2 : b*k*log k ≤ b*k*k := by gcongr
    have h3 : b*(log k)^2 ≤ b*(k:ℝ)^2 := by gcongr
    have h4 : |s*k| ≤ |s| * (k:ℝ)^2 := by rw [abs_mul,abs_of_pos hn']; gcongr
    have h5 : 0 ≤ b*k*log k := by positivity
    have h6 : 0 ≤ b*(log k)^2 := by positivity
    have h7 : 0 ≤ b*(k:ℝ)^2 := by positivity
    rw [abs_le] at h4 ⊢
    constructor <;> linarith only [h1,h2,h3,h4,h5,h6,h7,he]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^k/P2)] at hv
  rw [Real.norm_eq_abs]
  field_simp at hv ⊢
  linarith only [hv]
end Farhi.Paper.ViaLayers
end

/- ShiftLimit -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.ViaLayers
open Layers

theorem shifted_limit {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun k => Farhi.F h (layer k)) atTop (𝓝 1) := by
  have hv := (tendsto_const_nhds (x := h)).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_mul_const b_pos)
  have hd := hv.const_add 1
  rw [add_zero] at hd
  have hl := plain_limit.div hd one_ne_zero
  rw [div_one] at hl
  have hb : ∀ᶠ k in atTop, Farhi.F 0 (layer k) / (1+h/(k*b)) ≤ Farhi.F h (layer k) ∧
      Farhi.F h (layer k) ≤ Farhi.F 0 (layer k) := by
    filter_upwards [eventually_gt_atTop 0,plain_limit.eventually (lt_mem_nhds zero_lt_one)]
      with k hk he
    have ha := layer_primitive hk
    have hn : 0 < (k:ℝ) := by exact_mod_cast hk
    have hp := b_pos
    have hs : Summable (fun n : layer k => w 0 n.val) := by
      by_contra hf
      change 0 < Farhi.F 0 (layer k) at he
      rw [Farhi.F,tsum_eq_zero_of_not_summable hf] at he
      exact lt_irrefl _ he
    have hj : (fun n : layer k => w h n.val) ≤ fun n => w 0 n.val :=
      fun n => w_anti le_rfl hh (ha.1 _ n.property)
    have hu := hs.of_nonneg_of_le (fun n : layer k => (w_pos hh (ha.1 _ n.property)).le) hj
    refine ⟨?_,hu.tsum_le_tsum hj hs⟩
    rw [div_le_iff₀ (by positivity), Farhi.F, Farhi.F, ← tsum_mul_right]
    apply hs.tsum_le_tsum _ (hu.mul_right _)
    intro n
    have hn' := ha.1 n.val n.property
    have hnn : 0 < (n.val:ℝ) := by exact_mod_cast (show 0 < n.val by omega)
    have hj' := Farhi.log_pos hn'
    have hx : (k:ℝ)*b ≤ log n.val := by
      have hq : (2:ℝ)^k ≤ n.val := by exact_mod_cast two_pow hk n.property
      simpa only [Real.log_pow,b] using Real.log_le_log (by positivity) hq
    change w 0 n.val ≤ w h n.val * (1+h/(k*b))
    unfold w
    rw [add_zero]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hx hh]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl plain_limit
    (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)
end Farhi.Paper.ViaLayers
end

/- DirectOne -/
noncomputable section
open Filter Topology
namespace Farhi.Paper.ViaLayers
open Farhi.Jumps.Argument
variable {h : ℝ}

/-- The manuscript uses the ordinary layer limit, then n ≥ 2^k for the shift.
Here the ordinary limit follows internally from the expansion in §9. -/
theorem theorem1 (hh : 0 ≤ h) : Sharp threshold h :=
  theorem1_via_layer_limit hh (shifted_limit hh)

theorem eventually_beats (hh : threshold < h) :
    ∀ᶠ k in atTop, piSum h < Farhi.F h (layer k) ∧ Farhi.F h (layer k) < 1 := by
  have hn := threshold_spec.nonneg.trans hh.le
  have hp := prime_strict threshold_spec.nonneg hn hh
  rw [threshold_spec.eq] at hp
  filter_upwards [(shifted_limit hn).eventually (lt_mem_nhds hp),
    eventually_gt_atTop 0] with k he hk
  exact ⟨he,(Farhi.Jumps.Argument.upper_above from_jumps threshold_spec.nonneg threshold_spec.eq hh
    (layer_primitive hk)).2⟩

theorem all_four : (∀ t : ℝ, 0 ≤ t → Sharp threshold t) ∧
    Theorem2 ∧ WeightedCorollary3 ∧ Theorem14 ∧ Theorem15 :=
  ⟨fun _ => theorem1, Final.thresholds_and_layers⟩
end Farhi.Paper.ViaLayers
end

#print axioms Farhi.Paper.ViaLayers.two_pow
#print axioms Farhi.Paper.ViaLayers.plain_limit
#print axioms Farhi.Paper.ViaLayers.shifted_limit
#print axioms Farhi.Paper.ViaLayers.theorem1
#print axioms Farhi.Paper.ViaLayers.eventually_beats
#print axioms Farhi.Paper.ViaLayers.all_four
