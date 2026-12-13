import Farhi.RootFlow
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Arbitrarily high homogeneous challengers

Each fixed layer sum tends to zero as the shift increases. Applying the
Dirichlet-series lower bound at a larger shift then forces a high layer to
beat any assigned threshold below one.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi

def layer (k : ℕ) : Set ℕ := {n | Ω n = k}

theorem layer_primitive {k : ℕ} (hk : 0 < k) : Primitive (layer k) :=
  primitive_layer hk (fun _ hn => hn)

theorem layer_disjoint {k : ℕ} (hk : 1 < k) : Disjoint primes (layer k) := by
  refine Set.disjoint_left.mpr fun n hp hn => ?_
  exact hk.ne ((ArithmeticFunction.cardFactors_apply_prime hp).symm.trans hn)

variable {t h c : ℝ} {A B : Set ℕ}

theorem F_tendsto_zero (ht : Root t) (ha : Primitive A) :
    Tendsto (fun H : ℝ => F H A) atTop (𝓝 0) := by
  have hdom : ∀ᶠ H in atTop, ∀ n : A, ‖w H n.val‖ ≤ w 0 n.val := by
    filter_upwards [eventually_ge_atTop 0] with H hH n
    have hn := ha.1 _ n.property
    rw [Real.norm_of_nonneg (w_pos hH hn).le]
    exact w_anti le_rfl hH hn
  have hlim : ∀ n : A, Tendsto (fun H => w H n.val) atTop (𝓝 0) := by
    intro n
    have hn := ha.1 _ n.property
    have hp : 0 < (n.val : ℝ) := by exact_mod_cast (show 0 < n.val by omega)
    have h : Tendsto (fun H : ℝ => (n.val : ℝ) * (Real.log n.val + H)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop hp
    exact tendsto_const_nhds.div_atTop h
  simpa only [F, tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := fun H (n : A) => w H n.val)
      (g := fun _ => (0 : ℝ)) ((ht.sharp le_rfl).1 A ha) hlim hdom)

theorem F_subset_le (ht : Root t) (hh : 0 ≤ h) (hb : Primitive B) (hs : A ⊆ B) :
    F h A ≤ F h B := by
  let e : A → B := fun n => ⟨n.val, hs n.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun a : B => a.val) h)
  exact Summable.tsum_le_tsum_of_inj e he
    (fun n _ => (w_pos hh (hb.1 _ n.property)).le) (fun _ => le_rfl)
    ((ht.sharp hh).1 _ (primitive_subset hb hs)) ((ht.sharp hh).1 _ hb)

theorem high_layer (ht : Root t) (hh : 0 ≤ h) (hc : c < 1) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ c < F h (layer k) := by
  by_contra hn
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt zero_lt_one hc)
  obtain ⟨hd₀, hcd⟩ := max_lt_iff.mp hd
  have hlow : ∀ᶠ H : ℝ in atTop, ∀ k ∈ Icc 1 K, F H (layer k) < d := by
    rw [eventually_all_finset]
    intro k hk
    exact (F_tendsto_zero ht (layer_primitive (mem_Icc.mp hk).1)).eventually (gt_mem_nhds hd₀)
  obtain ⟨H, hH, hlow'⟩ := ((eventually_ge_atTop h).and hlow).exists
  have hH₀ := hh.trans hH
  refine hd'.not_ge (lower_one_of_ceiling hH₀ ?_)
  intro k hk S hs
  have hp := layer_primitive hk
  have hsub : (S : Set ℕ) ⊆ layer k := fun _ h => hs _ h
  have hb := F_subset_le ht hH₀ hp hsub
  unfold F at hb
  rw [Finset.tsum_subtype'] at hb
  apply le_trans hb
  rcases le_or_gt k K with hK | hK
  · exact (hlow' k (mem_Icc.mpr ⟨hk, hK⟩)).le
  have htop : F h (layer k) ≤ c := le_of_not_gt (fun h => hn ⟨k,hK,h⟩)
  apply le_trans _ (htop.trans hcd.le)
  exact Summable.tsum_le_tsum (fun n => w_anti hh hH (hp.1 _ n.property))
    ((ht.sharp hH₀).1 _ hp) ((ht.sharp hh).1 _ hp)

/-- Above the crossing, arbitrarily high layers strictly beat the primes. -/
theorem high_layer_beats (ht : Root t) (hh : t < h) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ piSum h < F h (layer k) := by
  have hh₀ := ht.nonneg.trans hh.le
  exact high_layer ht hh₀ ((prime_strict ht.nonneg hh₀ hh).trans_eq ht.eq) K

end Farhi
