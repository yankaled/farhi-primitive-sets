import StabilityArgument
import LayerConsequences
import Paper.RealFlux

/- AvoidEarly -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open scoped ArithmeticFunction.Omega

theorem avoid_early (hh : 0.78 ≤ h) (j : ℕ) (hj : 2 ≤ j) :
    (∀ A : Set ℕ, Primitive A → (∀ n ∈ A, j ≤ Ω n) → F h A < 1) ∧
      IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ (∀ n ∈ A, j ≤ Ω n) ∧ F h A = y} 1 := by
  have hn : 0 ≤ h := by linarith
  have hu (A : Set ℕ) (ha : Primitive A) (hc : ∀ n ∈ A, j ≤ Ω n) : F h A < 1 := by
    rcases A.eq_empty_or_nonempty with rfl|⟨n,hn'⟩
    · simp [F]
    have hv (m : A) : w h m.val < prob.real (hits reordered m.val) := by
      have hm := ha.1 _ m.property
      refine (w_anti (by norm_num) hh hm).trans_lt (proposition4.2.2.2.1 _ hm ?_)
      intro hp
      have he := hc _ m.property
      rw [ArithmeticFunction.cardFactors_apply_prime hp] at he
      omega
    have hs := visit_sum ha
    apply lt_of_lt_of_le (((Paper.ViaLayers.theorem1 hn).1 _ ha).tsum_lt_tsum
      (fun m => (hv m).le) (hv ⟨n,hn'⟩) hs.summable)
    rw [hs.tsum_eq]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top prob _)).trans_eq probReal_univ
  refine ⟨hu,⟨?_,?_⟩⟩
  · rintro _ ⟨A,ha,hc,rfl⟩
    exact (hu A ha hc).le
  intro c hc
  apply le_of_tendsto (Paper.ViaLayers.shifted_limit hn)
  filter_upwards [eventually_ge_atTop j] with k hk
  exact hc ⟨layer k,layer_primitive (by omega),
    fun _ he => hk.trans_eq (show Ω _ = k from he).symm,rfl⟩
end Farhi.Jumps.Stable
end

/- FullFlux -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace Farhi.Paper

/-- Lemma 9 with separate limits for the finite product and the sum of rates. -/
theorem full_lemma9 {T : Law} {δ : ℝ} (h : Laws T δ) {Q R : ℕ → ℝ → ℝ}
    (lim : ∀ n : ℕ, 2 ≤ n → ∀ᵐ t : ℝ, t ∈ Ioo 0 δ →
      Tendsto (fun N => ∏ p ∈ Kernel.dirs N, cell T p (n.factorization p) t) atTop (𝓝 (Q n t)) ∧
      Tendsto (fun N => ∑ p ∈ Kernel.dirs N,
        rate T p (n.factorization p) t / cell T p (n.factorization p) t) atTop (𝓝 (R n t)))
    {A : Set ℕ} (ha : Primitive A) :
    (∀ n ∈ A, IntegrableOn (fun t => Q n t * R n t) (Ioo 0 δ)) ∧
    Summable (fun n : A => ∫ t in Ioo 0 δ, Q n t * R n t) ∧
    (∑' n : A, ∫ t in Ioo 0 δ, Q n t * R n t) ≤ 1 :=
  lemma9 h (flux_of_product lim) ha
end Farhi.Paper
end

/- SameCut -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler

/-- Both claims for the same cutoff, for every sufficiently small cutoff. -/
theorem full_lemma13 (β : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∀ z : ℂ, ‖z‖ < 2 → HasSum (fun k : ℕ => (Disk.co r β k:ℂ)*z^k) (Disk.continued r β z)) ∧
    Tendsto (fun z : ℝ => (2-z)^2*abelSum (sequence (test r β 0 0)) z)
      (𝓝[<] 2) (𝓝 (2*P2*(β-betaStar))) := by
  have h := Disk.continuation β
  have hb := B_pos
  have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), Formula β r ∧ 0 < r ∧ r < exp (-1) ∧ r < 1/B := by
    filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-1))),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < 1/B))] with r hf hr h1 h2
    exact ⟨hf,hr,h1,h2⟩
  filter_upwards [hg,Disk.eventually_admissible] with r hr had
  obtain ⟨hf,hr0,hr1,hr2⟩ := hr
  refine ⟨fun _ hz => Disk.disk_series β had hz,?_⟩
  have hr : 0 < r := hr0
  have hlog : log r ≤ -1 := (log_le_iff_le_exp hr).mpr (show r < exp (-1) from hr1).le
  have hs : B*r ≤ 1 := by linarith [(le_div_iff₀ hb).mp (show r < 1/B from hr2).le]
  have h1 := ((log_neg_iff hr).mp (by linarith : log r < 0)).le
  have hv := cap_pos
  have hu := budget_pos β hr
  have hm : ∀ᶠ z in 𝓝[<] (2:ℝ),
      |abelSum (sequence (test r β 0 0)) z - P z * extended β (2-z)| ≤
        (cap*budget β r+2*(cap/r+1)) * bill r (2-z) ((2-z)/2) := by
    filter_upwards [hf,cap_near,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (3/2:ℝ) < 2)),mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by linarith : 2-2*r < 2))] with z hz hp h2 h3 h4
    have hz2 : z < 2 := h2
    have hz1 : 3/2 < z := h3
    have hz0 : 2-2*r < z := h4
    have hl : 0 < 2-z := by linarith
    have hδ : (2-z)/2 ≤ r := by linarith
    obtain ⟨hi,hd⟩ := normalize_integral β ⟨by linarith,hz2.le⟩ h1 hz.1
    have he := remainder β hl (by linarith) hδ hlog hs hi
    have hc := correction_bound ⟨hz1.le,hz2⟩ hp hr h1
    rw [hz.2,hd,add_sub_right_comm,← mul_sub,add_mul (cap*budget β r) _ (bill _ _ _)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,mul_assoc cap]
    exact add_le_add (mul_le_mul hp he (abs_nonneg _) hv.le) hc
  have ht : Tendsto (fun z => (2-z)^2*(abelSum (sequence (test r β 0 0)) z -
      P z * extended β (2-z))) (𝓝[<] 2) (𝓝 0) := by
    have hl := ((bill_small hr h1).comp shift_left).const_mul (cap*budget β r+2*(cap/r+1))
    rw [mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hm] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg (2-z))).trans_eq
      (by simp only [Function.comp_apply]; ring)
  have hx := ht.add (extended_limit β)
  simp only [zero_add,mul_sub,sub_add_cancel] at hx
  rwa [← mul_sub] at hx

end Farhi.Paper.Continued
end

#print axioms Farhi.Jumps.Stable.avoid_early
#print axioms Farhi.Paper.full_lemma9
#print axioms Farhi.Paper.Continued.full_lemma13
