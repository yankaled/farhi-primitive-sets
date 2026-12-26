import Paper.Cut
import Farhi.Kernel

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Paper
variable {T : Law} {P D S : Finset ℕ} {a δ : ℝ}

def upper (T : Law) (P D : Finset ℕ) (a δ : ℝ) : ℝ → ℝ≥0∞ :=
  (Set.Ioo a δ).indicator (fun t => ENNReal.ofReal (deriv (total T P D) t))

theorem ae_cut (h : Laws T δ) (ha : a ∈ Set.Ioc 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (b : Boundary S D) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo a δ →
      (∑ n ∈ S, ENNReal.ofReal (exit T P n t)) ≤ upper T P D a δ t ∧
      0 ≤ deriv (total T P D) t := by
  have hd : ∀ᵐ t : ℝ, ∀ p : P, ∀ j : ℕ, t ∈ Set.uIcc a δ → DifferentiableAt ℝ (T p j) t :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun j => (h.ac _ (hp p p.property) j _ ha).ae_differentiableAt
  filter_upwards [hd] with t hdt ht
  have ht' : t ∈ Set.Ioo 0 δ := ⟨ha.1.trans ht.1,ht.2⟩
  have ht'' : t ∈ Set.uIcc a δ := by
    rw [Set.uIcc_of_le ha.2]
    exact ⟨ht.1.le,ht.2.le⟩
  have hc := exit_cut h ht' hp b (fun p hm j => hdt ⟨p,hm⟩ j ht'')
  have hn (n : ℕ) (_ : n ∈ S) : 0 ≤ exit T P n t := by
    rw [edge_sum h ⟨ht'.1,ht'.2.le⟩ hp]
    exact sum_nonneg fun p hP => edge_nn h ht' hp n p hP
  refine ⟨?_, (sum_nonneg hn).trans hc⟩
  rw [upper, Set.indicator_of_mem ht, ← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal hc

theorem integrate_cut (h : Laws T δ) (ha : a ∈ Set.Ioc 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (b : Boundary S D)
    (hfull : ∀ n ∈ D, n.primeFactors ⊆ P) :
    ∫⁻ t, upper T P D a δ t ≤ 1 := by
  have htot := total_ac h ha hp D
  have hd : 0 ≤ᶠ[ae (volume.restrict (Set.Ioo a δ))] deriv (total T P D) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [ae_cut h ha hp b] with t ht hm
    exact (ht hm).2
  rw [restrict_Ioo_eq_restrict_Ioc] at hd
  have hi := htot.intervalIntegrable_deriv.1
  have ht := htot.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ha.2] at ht
  have hnn : 0 ≤ total T P D a := sum_nonneg fun n _ =>
    prod_nonneg fun p hP => (h.strict _ (hp _ hP) _ a ha).le
  rw [upper, lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi hd, ht, ENNReal.ofReal_le_one]
  exact (sub_le_self _ hnn).trans (total_le h ⟨h.pos,le_rfl⟩ hp b.pos hfull)

def approx (T : Law) (N n : ℕ) (t : ℝ) := exit T (Kernel.dirs N) n t

/-- The ordered product and rate sum in (flux). This is their product
limit, so it also covers cases where only the combined limit is known. -/
def FluxLimit (T : Law) (δ : ℝ) (J : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 δ →
    Tendsto (fun N => approx T N n t) atTop (𝓝 (J n t))

theorem flux_of_product {Q R : ℕ → ℝ → ℝ}
    (lim : ∀ n : ℕ, 2 ≤ n → ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 δ →
      Tendsto (fun N => ∏ p ∈ Kernel.dirs N, cell T p (n.factorization p) t) atTop (𝓝 (Q n t)) ∧
      Tendsto (fun N => ∑ p ∈ Kernel.dirs N,
        rate T p (n.factorization p) t / cell T p (n.factorization p) t) atTop (𝓝 (R n t))) :
    FluxLimit T δ (fun n t => Q n t * R n t) := by
  intro n hn
  filter_upwards [lim n hn] with t ht hmem
  exact (ht hmem).1.mul (ht hmem).2
end Farhi.Paper
