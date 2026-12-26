import Paper.Integrate
import Farhi.TailCut

/-! The product exit inequality in §4. A common countable exhaustion lets
Fatou's lemma handle both limits at once. The nonnegative extended integral
avoids obtaining a false bound from Lean's default value on divergent sums. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Paper
variable {T : Law} {J : ℕ → ℝ → ℝ} {δ : ℝ}

def weight (J : ℕ → ℝ → ℝ) (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo 0 δ, ENNReal.ofReal (J n t)

theorem flux_fin (h : Laws T δ) (lim : FluxLimit T δ J)
    (S : Finset ℕ) (ha : Primitive (S : Set ℕ)) :
    ∑ n ∈ S, weight J δ n ≤ 1 := by
  let D := Tails.closure S
  have bd : Boundary S D :=
    ⟨fun _ hn => Tails.closure_pos hn, Tails.subset_closure ha,
      fun _ hn _ hp => Tails.parent_mem ha hn hp⟩
  let ε := fun N : ℕ => min δ (1 / ((N:ℝ)+1))
  have hε (N : ℕ) : ε N ∈ Set.Ioc 0 δ :=
    ⟨lt_min h.pos (by positivity), min_le_left _ _⟩
  let U := fun N => upper T (Kernel.dirs N) D (ε N) δ
  have hu : ∀ᵐ t : ℝ, ∀ N, t ∈ Set.Ioo (ε N) δ →
      ∑ n ∈ S, ENNReal.ofReal (approx T N n t) ≤ U N t :=
    ae_all_iff.mpr fun N => (ae_cut h (hε N) (Kernel.dirs_prime N) bd).mono
      (fun t ht hm => (ht hm).1)
  have hv : ∀ᵐ t : ℝ, ∀ n : S, t ∈ Set.Ioo 0 δ →
      Tendsto (fun N => approx T N n t) atTop (𝓝 (J n t)) :=
    ae_all_iff.mpr fun n => lim n (ha.1 n n.property)
  let f := fun n : ℕ => fun t => ENNReal.ofReal (J n t)
  have aux (s : Finset ℕ) : ∑ n ∈ s, weight J δ n ≤
      ∫⁻ t in Set.Ioo 0 δ, ∑ n ∈ s, f n t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      simp only [sum_insert hn]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add (f n) (fun t => ∑ i ∈ s, f i t))
  apply (aux S).trans
  rw [← lintegral_indicator measurableSet_Ioo]
  refine le_trans (b := ∫⁻ t, liminf (fun N => U N t) atTop) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hu,hv] with t ht hv'
    by_cases hm : t ∈ Set.Ioo 0 δ
    · rw [Set.indicator_of_mem hm]
      have conv : Tendsto (fun N => ∑ n ∈ S, ENNReal.ofReal (approx T N n t)) atTop
          (𝓝 (∑ n ∈ S, f n t)) :=
        tendsto_finset_sum S fun n hn => (ENNReal.continuous_ofReal.tendsto _).comp
          (hv' ⟨n,hn⟩ hm)
      rw [← conv.liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hm.1)]
        with N hN
      exact ht N ⟨lt_of_le_of_lt (min_le_right _ _) hN,hm.2⟩
    · rw [Set.indicator_of_notMem hm]
      exact bot_le
  · have meas (N : ℕ) : AEMeasurable (U N) volume :=
      ((measurable_deriv _).ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable
    apply (lintegral_liminf_le' meas).trans
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (D.sup id)] with N hN
    refine integrate_cut h (hε N) (Kernel.dirs_prime N) bd ?_
    intro n hn p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Kernel.mem_dirs.mpr ⟨pp,(Nat.le_of_dvd (bd.pos n hn) hd).trans
      ((Finset.le_sup (f := id) hn).trans hN)⟩

/-- Lemma (flux) for arbitrary, possibly infinite, primitive sets. -/
theorem product_exit (h : Laws T δ) (lim : FluxLimit T δ J)
    {A : Set ℕ} (ha : Primitive A) :
    ∑' n : A, (∫⁻ t in Set.Ioo 0 δ, ENNReal.ofReal (J n t)) ≤ 1 := by
  change ∑' n : A, weight J δ n ≤ 1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  rw [← sum_image (f := weight J δ) (g := fun n : A => n.val) Subtype.val_injective.injOn]
  apply flux_fin h lim
  have hsub : (↑(S.image Subtype.val) : Set ℕ) ⊆ A := by
    intro n hn
    obtain ⟨m,_,rfl⟩ := mem_image.mp hn
    exact m.property
  exact ⟨fun n hn => ha.1 _ (hsub hn), fun m hm n hn => ha.2 _ (hsub hm) _ (hsub hn)⟩
end Farhi.Paper
