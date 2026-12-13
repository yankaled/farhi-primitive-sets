import Farhi.FlowCalculus
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Euler product for the odd zeta factor

Split the ordinary Dirichlet series into its even and odd parts, and
remove the Euler factor at two. The remaining product identifies the
normalization in the integral kernel.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi

def oddTerm (t : ℝ) (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 1) ^ (1 + t))

def oddZ (t : ℝ) : ℝ := ∑' k : ℕ, oddTerm t k

variable {t : ℝ}

private def plainChar (ht : 0 < t) : ℕ →*₀ ℝ where
  toFun := fun n => (n : ℝ) ^ (-(1 + t))
  map_zero' := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
  map_one' := by simp
  map_mul' := by
    intro m n
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

private theorem plain_summable (ht : 0 < t) : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + t))) :=
  Real.summable_nat_rpow.mpr (by linarith)

private theorem plain_product (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ (-(1 + t)))) := by
  apply EulerProduct.eulerProduct_completely_multiplicative (f := plainChar ht)
  apply (plain_summable ht).congr
  intro n
  exact (Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-(1 + t)))).symm

theorem oddTerm_eq (t : ℝ) (k : ℕ) :
    oddTerm t k = ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + t)) := by
  rw [Real.rpow_neg (by positivity)]
  simp [oddTerm, one_div]

theorem oddTerm_summable (ht : 0 < t) : Summable (oddTerm t) := by
  have h : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro k l h
    dsimp only at h
    omega
  exact ((plain_summable ht).comp_injective h).congr (fun k => (oddTerm_eq t k).symm)

theorem oddZ_ge_one (ht : 0 < t) : 1 ≤ oddZ t := by
  have h := (oddTerm_summable ht).le_tsum 0 (fun k _ => by unfold oddTerm; positivity)
  simpa [oddTerm, oddZ] using h

theorem oddZ_pos (ht : 0 < t) : 0 < oddZ t := zero_lt_one.trans_le (oddZ_ge_one ht)

private theorem oddZ_split (ht : 0 < t) :
    oddZ t = (∑' n : ℕ, (n : ℝ) ^ (-(1 + t))) * (1 - (2 : ℝ) ^ (-(1 + t))) := by
  let f := fun n : ℕ => (n : ℝ) ^ (-(1 + t))
  have h : Function.Injective (fun k : ℕ => 2 * k) := by
    intro k l h
    dsimp only at h
    omega
  have he : Summable (fun k : ℕ => f (2 * k)) := (plain_summable ht).comp_injective h
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    (oddTerm_summable ht).congr (oddTerm_eq t)
  have hev : (∑' k : ℕ, f (2 * k)) = (2 : ℝ) ^ (-(1 + t)) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp [f, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (k : ℝ))]
  have hs := tsum_even_add_odd (f := f) he ho
  rw [hev] at hs
  have hodd : oddZ t = ∑' k : ℕ, f (2 * k + 1) := tsum_congr (oddTerm_eq t)
  rw [← hodd] at hs
  change oddZ t = (∑' n : ℕ, f n) * _
  linarith

theorem oddZ_product (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ (N.primesBelow.erase 2), (1 - (p : ℝ)^(-(1+t)))⁻¹)
      atTop (𝓝 (oddZ t)) := by
  rw [oddZ_split ht]
  apply ((plain_product ht).mul_const _).congr'
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h2 : 2 ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_two⟩
  have hne : 1 - (2 : ℝ)^(-(1+t)) ≠ 0 := by
    exact (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).ne'
  rw [← prod_erase_mul _ _ h2, Nat.cast_ofNat, mul_assoc, inv_mul_cancel₀ hne, mul_one]

namespace Kernel

theorem q_two (t : ℝ) : q 2 t = Real.exp (-t) / 2 := by simp [q, rate]

theorem q_odd {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (t : ℝ) :
    q p t = (p : ℝ) ^ (-(1 + t)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show -(1+t) = -t - 1 by ring, Real.rpow_sub_one hp'.ne', Real.rpow_def_of_pos hp']
  simp [q, rate, hne]

theorem dirs_eq (N : ℕ) : dirs N = (N + 1).primesBelow := by
  ext p
  rw [mem_dirs, Nat.mem_primesBelow, Nat.lt_succ_iff, and_comm]

theorem normFactor_dirs {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    normFactor (dirs N) t = (1 - Real.exp (-t) / 2) /
      ∏ p ∈ (N+1).primesBelow.erase 2, (1 - (p : ℝ)^(-(1+t)))⁻¹ := by
  have h2 : 2 ∈ dirs N := mem_dirs.mpr ⟨Nat.prime_two, hN⟩
  unfold normFactor
  rw [← mul_prod_erase _ _ h2, q_two, dirs_eq, prod_inv_distrib, div_inv_eq_mul]
  congr 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨hne, h⟩ := mem_erase.mp hp
  rw [q_odd (Nat.prime_of_mem_primesBelow h) hne]

/-- The Euler normalizer used in the flux is the reciprocal odd zeta
factor, multiplied by the modified factor at two. -/
theorem Z_eq (ht : 0 < t) : Z t = (1 - Real.exp (-t) / 2) / oddZ t := by
  have h := (oddZ_product ht).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (normFactor_limit ht.le)
  apply (tendsto_const_nhds.div h (oddZ_pos ht).ne').congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (normFactor_dirs hN t).symm

end Kernel
end Farhi
