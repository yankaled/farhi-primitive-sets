import Paper.Euler
import Paper.Lower

/-! §10. Carry the two O(R) remainders through the last cancellation.
The two analytic expansions are hypotheses. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper

def R (z : ℝ) := log (1/(2-z))
def baseSeries (r : ℝ) := abelSum (sequence (test r betaStar 0 0))
def finalSeries (r K : ℝ) := abelSum (sequence (test r betaStar (4*b) K))

def Remainders (r K : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝[<] (2:ℝ),
    |(2-z)*baseSeries r z - P2*(-4*b*R z^2+4*b*R z*log (R z))| ≤ M * R z ∧
    |(2-z)*(finalSeries r K z-baseSeries r z) - P2*(4*b*R z^2)| ≤ M * R z

theorem R_top : Tendsto R (𝓝[<] 2) atTop := by
  have ht : Tendsto (fun z : ℝ => 2-z) (𝓝[<] 2) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((show Tendsto (fun z : ℝ => z) (𝓝[<] 2) (𝓝 2) from
        tendsto_id.mono_right nhdsWithin_le_nhds).const_sub (2:ℝ))
    · filter_upwards [show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin] with z hz
      exact sub_pos.mpr hz
  unfold R
  simpa only [one_div,Function.comp_def] using tendsto_log_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp ht)

theorem last_cancellation {r K : ℝ} (hs : Remainders r K) :
    Tendsto (finalSeries r K) (𝓝[<] 2) atTop := by
  obtain ⟨M,_,hm⟩ := hs
  have hp := euler_two.2
  have hb := b_pos
  have hc : 0 < 4*b*P2 := by positivity
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [hm, R_top.eventually (eventually_ge_atTop (max m 1)),
    (tendsto_log_atTop.comp R_top).eventually (eventually_ge_atTop ((2*M+1)/(4*b*P2))),
    show ∀ᶠ z : ℝ in 𝓝[<] 2, z < 2 from self_mem_nhdsWithin,
    show ∀ᶠ z : ℝ in 𝓝[<] 2, 1 < z from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))]
      with z hz hR hlog hu hl
  obtain ⟨h1,h2⟩ := max_le_iff.mp hR
  have h0 : 0 ≤ R z := by linarith
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlog) h0
  simp only [Function.comp_apply] at hh
  have he : R z ≤ (2-z)*finalSeries r K z := by
    linarith only [hh,(abs_le.mp hz.1).1,(abs_le.mp hz.2).1]
  apply h1.trans
  exact le_of_mul_le_mul_left ((mul_le_of_le_one_left h0 (by linarith : 2-z ≤ 1)).trans he)
    (sub_pos.mpr hu)
end Farhi.Paper
