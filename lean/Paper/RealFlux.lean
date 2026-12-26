import Paper.BinaryLaw

/-! Restate Lemma 9 with ordinary real integrals and explicit integrability.
For the distributions in the paper we also verify positivity of the
infinite product, independently of its use in the exit bound. -/
noncomputable section
open Real Filter Topology MeasureTheory Set Finset
open scoped ENNReal
namespace Farhi.Paper
variable {T : Law} {δ : ℝ} {J : ℕ → ℝ → ℝ}

theorem cell_measurable (h : Laws T δ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    AEMeasurable (cell T p j) (volume.restrict (Ioo 0 δ)) := by
  have ht (k : ℕ) : ContinuousOn (T p k) (Ioo 0 δ) := by
    intro t ht
    have h1 := half_pos ht.1
    have h2 := half_lt_self ht.1
    have h3 := h2.trans ht.2
    have hc := (h.ac _ hp k _ ⟨h1,h3.le⟩).continuousOn
    rw [uIcc_of_le h3.le] at hc
    exact (hc.continuousAt (Icc_mem_nhds h2 ht.2)).continuousWithinAt
  exact ((ht j).sub (ht (j+1))).aemeasurable measurableSet_Ioo

theorem real_exit (h : Laws T δ) (lim : FluxLimit T δ J) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (J n) (Ioo 0 δ) ∧ (∫ t in Ioo 0 δ, J n t) = integralMass J δ n := by
  let μ := volume.restrict (Ioo 0 δ)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun N => approx T N n t) atTop (𝓝 (J n t)) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (lim n hn)
  have hnn : 0 ≤ᵐ[μ] J n := by
    filter_upwards [hlim,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    apply ge_of_tendsto' ht
    intro N
    rw [approx,edge_sum h ⟨ht'.1,ht'.2.le⟩ (Kernel.dirs_prime N)]
    exact sum_nonneg fun p hp => edge_nn h ht' (Kernel.dirs_prime N) n p hp
  have hm : AEMeasurable (J n) μ := by
    refine aemeasurable_of_tendsto_metrizable_ae (f := fun N t => approx T N n t)
      atTop (fun N => ?_) hlim
    unfold approx exit mass
    apply AEMeasurable.mul
    · exact Finset.aemeasurable_fun_prod _ fun p hp => cell_measurable h (Kernel.dirs_prime N _ hp) _
    · apply Finset.aemeasurable_fun_sum
      intro p hp
      exact (measurable_deriv _).neg.aemeasurable.div (cell_measurable h (Kernel.dirs_prime N _ hp) _)
  have hs : Primitive (↑({n} : Finset ℕ) : Set ℕ) := by simp [Primitive,hn]
  have hw : weight J δ n ≤ 1 := by simpa using flux_fin h lim {n} hs
  exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr
    (hw.trans_lt ENNReal.one_lt_top)⟩,integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable⟩

theorem lemma9 (h : Laws T δ) (lim : FluxLimit T δ J) {A : Set ℕ} (ha : Primitive A) :
    (∀ n ∈ A, IntegrableOn (J n) (Ioo 0 δ)) ∧
    Summable (fun n : A => ∫ t in Ioo 0 δ, J n t) ∧
    (∑' n : A, ∫ t in Ioo 0 δ, J n t) ≤ 1 := by
  refine ⟨fun n hn => (real_exit h lim (ha.1 n hn)).1,?_⟩
  have he : (fun n : A => ∫ t in Ioo 0 δ, J n t) = fun n : A => integralMass J δ n :=
    funext fun n => (real_exit h lim (ha.1 n n.property)).2
  rw [he]
  exact integral_bound h lim ha

theorem positive_product {B : ℕ → ℝ → ℝ} (hl : Laws (combine B) δ)
    (hd : δ ≤ exp (-1000)) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioc 0 δ) :
    0 < ∏' p, prob (combine B) n t p := by
  have h0 := ht.1
  have hp (p : ℕ) : 0 < prob (combine B) n t p := by
    unfold prob
    split
    · next h => exact hl.strict p h _ t ht
    · norm_num
  have hm : Summable (fun p => prob (combine B) n t p - 1) := by
    have hs : Summable (fun p : ℕ => (p:ℝ)^(-(1+t))) := summable_nat_rpow.mpr (by linarith)
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop n] with p hpn
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hv : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hpn.not_ge (Nat.le_of_dvd (by omega) h))
    by_cases hpr : p.Prime
    · simp only [prob,if_pos hpr,hv,cell,combine,if_neg (show p ≠ 2 by omega),zero_add]
      exact (Odd.zero_bounds h3 h0 (ht.2.trans hd)).1.trans_eq (Odd.majorants h3 h0).1
    · simp only [prob,if_neg hpr,sub_self,norm_zero]
      positivity
  have hs : Summable (fun p => log (prob (combine B) n t p)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hm
  rw [← Real.rexp_tsum_eq_tprod hp hs]
  exact exp_pos _

theorem actual_exit {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (h0 : 0 < δ)
    (hd : δ ≤ exp (-10000)) {A : Set ℕ} (hA : Primitive A) :
    (∑' n : A, ∫ t in Ioo 0 δ, Jlaw (combine (Binary.B α)) n t) ≤ 1 := by
  have hd' := hd.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  exact (lemma9 (realize h0 hd' (Binary.binary_law ha ha' hd)) (law_limit _ hd') hA).2.2
end Farhi.Paper
