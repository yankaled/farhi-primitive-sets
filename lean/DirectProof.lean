import ManuscriptResults

/- StrictPath -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.Paper.Direct

variable {T : Law} {δ : ℝ} {J : ℕ → ℝ → ℝ}

/-- Keep strictness separate from the layer lower bound in Corollary 3. -/
theorem strict_local {C D : ℝ} (h : Laws T δ) (lim : FluxLimit T δ J)
    (hl : ∀ᶠ n in atTop, W C D n < integralMass J δ n) :
    ∀ᶠ X in atTop, strictTail (W C D) X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  filter_upwards [eventually_ge_atTop N] with X hX
  intro A ha hx
  have hs := weighted_sum C D ha
  refine ⟨hs,?_⟩
  obtain ⟨hv,hb⟩ := integral_bound h lim ha
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
  · simp [value]
  have hw (n : A) := hN n (hX.trans (hx n n.property))
  exact (Summable.tsum_lt_tsum (i := (⟨a,ha'⟩ : A)) (fun n => (hw n).le) (hw _) hs hv).trans_le hb
theorem strict_bound {α C D : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (hi : UpperInput α)
    (hc : C ≤ Cstar) (hd : D ≤ 2*b*α) : ∀ᶠ X in atTop, strictTail (W C D) X := by
  obtain ⟨K,σ,δ,_,_,hδ,hs,he,hl⟩ := hi
  have hs' := hs.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  refine strict_local (realize hδ hs' (Binary.binary_law ha ha' hs)) (law_limit _ hs') ?_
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
end Farhi.Paper.Direct
end

/- AbelPath -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.Paper.Direct
theorem transfer {C D : ℝ} {u : ℕ → ℝ}
    (le : ∀ᶠ n in atTop, u n ≤ W C D n)
    (hu : Tendsto (abelSum (sequence u)) (𝓝[<] 2) atTop) : Violations (W C D) := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 le
  obtain ⟨K,hK⟩ := eventually_atTop.1 (layers_above X)
  intro N
  obtain ⟨k,hk,hval⟩ := abel_obstruction hu (max (max K N) 1)
  have ha := layer_primitive (show 0 < k by omega)
  have hs : converges u (layer k) := by
    by_contra ht
    change 1 < ∑' n : layer k, u n.val at hval
    rw [tsum_eq_zero_of_not_summable ht] at hval
    norm_num at hval
  refine ⟨k,by omega,hval.trans_le ?_⟩
  exact Summable.tsum_le_tsum (fun n => hX n (hK k (by omega) n n.property))
    hs (weighted_sum C D ha)

/-- The main Laplace expansion is needed only up to o(1) in the bracket
for the obstruction at C>C*. -/
theorem supercritical_layers {C β r P : ℝ} (hP : 0 < P) (hb : betaStar < β) (hc : β < C + shift)
    (lap : Tendsto (fun n => normalized (test r β 0 0) n -
      2*b*(Y n-log (Y n))) atTop (𝓝 (β-shift)))
    (pole : Tendsto (fun z : ℝ => (2-z)^2 * abelSum (sequence (test r β 0 0)) z)
      (𝓝[<] 2) (𝓝 (2*P*(β-betaStar)))) : Violations (W C 0) := by
  refine transfer ?_ (pole_diverges (by have := sub_pos.mpr hb; positivity) pole)
  filter_upwards [lap.eventually (gt_mem_nhds (by linarith : β-shift < C)),eventually_ge_atTop 2]
    with n hn h2
  apply le_of_lt
  apply norm_lt h2
  rw [norm_W _ _ _ h2]
  simp only [coeff,zero_mul,add_zero]
  exact (sub_lt_iff_lt_add'.mp hn)

/-- In §10 the leading terms cancel at equality. The sign after multiplying
by Y is fixed by K > 2b(1-γ). Larger D follow by eventual monotonicity. -/
theorem next_failure {D K r : ℝ} (hD : 4*b ≤ D) (hK : shift < K)
    (lap : Tendsto (fun n => Y n * (normalized (test r betaStar (4*b) K) n -
       coeff Cstar (4*b) n)) atTop (𝓝 (shift-K)))
    (pole : Tendsto (abelSum (sequence (test r betaStar (4*b) K))) (𝓝[<] 2) atTop) :
    Violations (W Cstar D) := by
  refine transfer ?_ pole
  filter_upwards [lap.eventually (gt_mem_nhds (sub_neg.mpr hK)),eventually_ge_atTop 2,
    Y_top.eventually (eventually_ge_atTop 1)] with n hn h2 hy
  apply le_of_lt
  apply norm_lt h2
  rw [norm_W _ _ _ h2]
  have hneg : normalized (test r betaStar (4*b) K) n - coeff Cstar (4*b) n < 0 :=
    neg_of_mul_neg_right hn (by linarith : 0 ≤ Y n)
  apply (sub_neg.mp hneg).trans_le
  unfold coeff
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hD
    (div_nonneg (Real.log_nonneg hy) (by linarith)))

end Farhi.Paper.Direct
end

/- Matched -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Farhi.Paper.Direct

theorem theorem2 : Theorem2 := by
  refine ⟨strict_bound le_rfl (by norm_num) (Laplace.upper le_rfl OddProof.exit_zero)
    le_rfl (by simp),?_⟩
  intro C hc
  obtain ⟨β,hb,ht⟩ := exists_between (show betaStar < C + shift by rw [constants] at hc; linarith)
  obtain ⟨r,_,_,lap,pole⟩ := Laplace.lower (Disk.lemma13 β)
  exact supercritical_layers euler_two.2 hb ht lap pole

theorem weighted_corollary : WeightedCorollary3 := by
  intro C hc
  filter_upwards [strict_bound le_rfl (by norm_num) (Laplace.upper le_rfl OddProof.exit_zero)
    hc (by simp : (0:ℝ) ≤ 2*b*0)] with X hs
  refine ⟨hs,?_,?_⟩
  · rintro _ ⟨A,ha,he,rfl⟩
    exact (hs _ ha he).2.le
  intro c h
  exact ViaLayers.lower_from_layers _ X (fun A ha he => (hs A ha he).1)
    ((W_bounds C 0).mono fun _ hn => hn.1) (fun A ha he => h ⟨A,ha,he,rfl⟩)

theorem excluded {D : ℝ} (hd : 4*b ≤ D) : Violations (W Cstar D) := by
  have hb := RegularEuler.B_pos
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), Disk.admissible r ∧ RegularEuler.B*r ≤ 1 := by
    filter_upwards [Disk.eventually_admissible,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : 0 < 1/RegularEuler.B))] with r hr hh
    exact ⟨hr,by linarith [(le_div_iff₀ hb).mp (show r < 1/RegularEuler.B from hh).le]⟩
  obtain ⟨r,hr,hs⟩ := he.exists
  have hi := Laplace.boundary ⟨r,shift+1,hr.1,hr.2.1,by linarith,
    AtEquality.remainders hr.2.1 AtEquality.regular (Finer.base hr hs) (Finer.added _ hr)⟩
  obtain ⟨r,K,_,_,hk,lap,pole⟩ := hi
  exact next_failure hd hk lap (last_cancellation pole)

theorem theorem15 : Theorem15 := by
  intro D
  have hb := b_pos
  constructor
  · intro ha
    by_contra! hd
    exact rules_out _ (excluded hd) ha
  · intro hd
    have hx : max 0 (D/(2*b)) < 2 := max_lt (by norm_num)
      ((div_lt_iff₀ (by positivity : 0 < 2*b)).mpr (by linarith))
    obtain ⟨α,ha,ha'⟩ := exists_between hx
    obtain ⟨h0,h1⟩ := max_lt_iff.mp ha
    have he : D ≤ 2*b*α := by linarith [(div_lt_iff₀ (by positivity : 0 < 2*b)).mp h1]
    exact (strict_bound h0.le ha'.le (Laplace.upper h0.le (OddProof.exit_modified h0 ha')) le_rfl he).exists

/-- The combined result follows the chain and layer route for the lower bound.
For Theorem 2 the converse still uses the independent Abel argument. -/
theorem manuscript :
    (∀ h : ℝ, 0 ≤ h → Sharp threshold h) ∧
    Theorem2 ∧ WeightedCorollary3 ∧ Theorem14 ∧ Theorem15 :=
  ⟨fun _ => ViaLayers.theorem1,theorem2,weighted_corollary,Final.theorem14,theorem15⟩
end Farhi.Paper.Direct
end

#print axioms Farhi.Paper.Direct.strict_local
#print axioms Farhi.Paper.Direct.strict_bound
#print axioms Farhi.Paper.Direct.transfer
#print axioms Farhi.Paper.Direct.supercritical_layers
#print axioms Farhi.Paper.Direct.next_failure
#print axioms Farhi.Paper.Direct.theorem2
#print axioms Farhi.Paper.Direct.weighted_corollary
#print axioms Farhi.Paper.Direct.excluded
#print axioms Farhi.Paper.Direct.theorem15
#print axioms Farhi.Paper.Direct.manuscript
