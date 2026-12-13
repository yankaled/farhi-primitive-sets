import Farhi.Dirichlet
import Farhi.Geometric
import Farhi.Layers

/-!
# Every upper bound for translated primitive sums is at least one

We take finite geometric quadratures of the Dirichlet series with coefficients
`z ^ Ω n`. Above, we group by the primitive layers `Ω n = k`. Below, we use
the weighted Euler product. First send the number of grid points to infinity,
then let `z` increase to one, then let the right endpoint `δ` decrease to zero.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi
namespace Grid

variable {h M z δ : ℝ}

private theorem summand_le (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (N n : ℕ) :
    (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) *
      (if n = 1 then 0 else dTerm z (t δ z r) n))) ≤
      if n = 1 then 0 else z ^ Ω n * w h n := by
  by_cases h1 : n = 1
  · simp [h1]
  by_cases h0 : n = 0
  · simp only [h0, dTerm_zero z (t_pos hδ hz _)]
    simp [w]
  have hn : 2 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have ha : 0 < Real.log n + h := add_pos_of_pos_of_nonneg (log_pos hn) hh
  simp only [if_neg h1]
  calc
    _ ≤ (z ^ Ω n / (n : ℝ)) * ∑ r ∈ range N,
        gap δ z r * Real.exp (-t δ z r * (Real.log n + h)) := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      have ht := t_le hδ hz hz' r
      have hg := gap_pos hδ hz hz' r
      calc
        _ ≤ gap δ z r * (Real.exp (-t δ z r*h) * dTerm z (t δ z r) n) := by
          have hd := dTerm_nonneg hz.le (t δ z r) n
          gcongr
        _ = _ := by
          rw [dTerm, show -(1+t δ z r) = -t δ z r - 1 by ring,
            Real.rpow_sub_one hn'.ne', Real.rpow_def_of_pos hn',
            show -t δ z r * (Real.log n + h) =
              -t δ z r*h + Real.log n * -t δ z r by ring, Real.exp_add]
          ring
    _ ≤ (z ^ Ω n / (n : ℝ)) * (1 / (Real.log n + h)) :=
      mul_le_mul_of_nonneg_left (exp_sum_le hδ hz ha N) (by positivity)
    _ = _ := by simp only [w, div_eq_mul_inv, mul_inv_rev]; ring

private theorem quadrature_le (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) (N : ℕ) :
    (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) * (dirichlet z (t δ z r) - 1))) ≤
      M * z / (1-z) := by
  obtain ⟨hs, hb⟩ := layer_bound_of_ceiling hh hz hz' hM
  apply le_trans _ hb
  refine hasSum_le (summand_le hh hδ hz hz' N) ?_ hs.hasSum
  refine hasSum_sum fun r _ => ?_
  have hs' := hasSum_ite_sub_hasSum
    (dTerm_summable hz.le hz'.le (t_pos hδ hz r)).hasSum 1
  rw [dTerm_one] at hs'
  exact (hs'.mul_left _).mul_left _

private theorem estimate (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) (N : ℕ) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * (δ^(1-z) - t δ z N ^ (1-z))) - (1-z) * δ) ≤ M * z := by
  have hz0 := sub_pos.mpr hz'
  have hsum : Real.exp (-(1-z) * eulerCost) *
      (∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - δ ≤
      ∑ r ∈ range N, gap δ z r * (dirichlet z (t δ z r) - 1) := by
    have hg : ∑ r ∈ range N, gap δ z r ≤ δ := by
      rw [gap_sum]
      exact sub_le_self _ (t_pos hδ hz N).le
    apply le_trans (sub_le_sub le_rfl hg)
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [mul_sub, mul_one, mul_left_comm]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (dirichlet_ge hz hz' (t_pos hδ hz r))
      (gap_pos hδ hz hz' r).le) le_rfl
  have hq := (le_div_iff₀ hz0).mp (quadrature_le hh hδ hz hz' hM N)
  rw [show (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) * (dirichlet z (t δ z r) - 1))) =
    Real.exp (-δ*h) * (∑ r ∈ range N, gap δ z r * (dirichlet z (t δ z r) - 1)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _] at hq
  have hp := power_sum_ge hδ hz hz' N
  calc
    _ ≤ Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
        ((1-z) * ∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - (1-z) * δ) := by
      gcongr
    _ = (Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
        (∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - δ)) * (1-z) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le) hz0.le) hq

theorem geometric_bound_of_ceiling (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * δ^(1-z)) - (1-z) * δ) ≤ M * z := by
  have hlim : Tendsto (fun N => t δ z N ^ (1-z)) atTop (𝓝 0) := by
    have hp : 0 < 1-z := sub_pos.mpr hz'
    simpa only [Real.zero_rpow hp.ne'] using
      (t_lim δ hz hz').rpow_const (p := 1-z) (Or.inr hp.le)
  have hlim' := (((tendsto_const_nhds (x := δ^(1-z))).sub hlim).const_mul z).const_mul
    (Real.exp (-(1-z) * eulerCost))
  have hlim'' := (hlim'.sub (tendsto_const_nhds (x := (1-z)*δ))).const_mul (Real.exp (-δ*h))
  simpa only [sub_zero] using le_of_tendsto hlim''
    (Eventually.of_forall (estimate hh hδ hz hz' hM))

theorem exp_le_of_ceiling (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : LayerCeiling h M) :
    Real.exp (-δ*h) ≤ M := by
  have hi : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hl := ((hs.neg.mul_const eulerCost).rexp.mul
    (hi.mul ((tendsto_const_nhds (x := δ)).rpow hs (Or.inl hδ.ne')))).sub (hs.mul_const δ)
  have he := hl.const_mul (Real.exp (-δ*h))
  have hlim := hi.const_mul M
  have hle := le_of_tendsto_of_tendsto he hlim (by
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz'
    exact geometric_bound_of_ceiling hh hδ hz hz' hM)
  simpa using hle

theorem geometric_bound (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * δ^(1-z)) - (1-z) * δ) ≤ M * z :=
  geometric_bound_of_ceiling hh hδ hz hz' (layer_ceiling_of_primitive hM)

theorem exp_le (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Real.exp (-δ*h) ≤ M :=
  exp_le_of_ceiling hh hδ (layer_ceiling_of_primitive hM)

end Grid

/-- The sharp universal lower bound, independent of the prime crossing and
of any transport construction. -/
theorem lower_one_of_ceiling {h M : ℝ} (hh : 0 ≤ h)
    (hM : LayerCeiling h M) :
    1 ≤ M := by
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hle := le_of_tendsto ((hi.neg.mul_const h).rexp) (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Grid.exp_le_of_ceiling hh hδ hM)
  simpa using hle

theorem lower_one {h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    1 ≤ M :=
  lower_one_of_ceiling hh (layer_ceiling_of_primitive hM)

end Farhi
