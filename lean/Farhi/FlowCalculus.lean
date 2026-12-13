import Farhi.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From flux densities to a conservation inequality

Integrate the finite identity on the positive half-line. At infinity
the unit vertex has mass one and every other vertex has mass zero.
At the other endpoint the mass is nonnegative, giving the correct
inequality. Dominated convergence applies separately to each edge.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Kernel

variable {n p : ℕ} {D : Finset ℕ} {t : ℝ}

theorem tends_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

theorem normFactor_tendsto (hD : ∀ p ∈ D, Nat.Prime p) :
    Tendsto (normFactor D) atTop (𝓝 1) := by
  have h : ∀ p ∈ D, Tendsto (fun x => 1 - q p x) atTop (𝓝 1) := by
    intro p hp
    simpa [q] using ((tends_zero (rate_pos (hD p hp))).div_const (p : ℝ)).const_sub 1
  simpa [normFactor] using
    (tendsto_finset_prod (f := fun p x => 1 - q p x) (a := fun _ => 1) D h)

theorem mass_tendsto (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) :
    Tendsto (mass (normFactor D) n) atTop (𝓝 (if n = 1 then 1 else 0)) := by
  unfold mass
  by_cases he : n = 1
  · subst n
    simpa using normFactor_tendsto hD
  have hs := score_pos (show 1 < n by omega)
  simpa [he] using (normFactor_tendsto hD).mul ((tends_zero hs).div_const (n : ℝ))

/-- An integrable upper envelope independent of the prime cutoff. -/
def bound (n p : ℕ) (t : ℝ) : ℝ :=
  (((n.factorization p : ℝ) + 1) * rate p * q p t) * 2

theorem bound_integrable (n : ℕ) (hp : p.Prime) :
    IntegrableOn (bound n p) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos hp)) 0
  exact (((h.div_const (p : ℝ)).const_mul (((n.factorization p : ℝ) + 1) * rate p)).mul_const 2)

theorem finite_density_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime)
    (ht : 0 ≤ t) : 0 ≤ density (normFactor D) n p t := by
  have hq := q_pos hp t
  have hd := one_sub_q_pos hp ht
  have ha := rate_pos hp
  exact mul_nonneg (mass_nonneg hD _ ht) (by positivity)

theorem finite_density_bound (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hp : p.Prime)
    (ht : 0 ≤ t) : ‖density (normFactor D) n p t‖ ≤ bound n p t := by
  rw [Real.norm_of_nonneg (finite_density_nonneg hD n hp ht)]
  have hq := q_pos hp t
  have hd := one_sub_q_pos hp ht
  have ha := rate_pos hp
  have hnum : 0 ≤ ((n.factorization p : ℝ) + 1) * rate p * q p t := by positivity
  unfold density bound
  refine (mul_le_of_le_one_left (by positivity) (mass_le_one hD hn ht)).trans ?_
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hnum (sub_nonneg.mpr (q_half hp ht))]

theorem finite_density_measurable (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime) :
    AEStronglyMeasurable (density (normFactor D) n p)
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  have hm := (mass_deriv hD n ht').continuousAt
  have hq := (q_deriv p t).continuousAt
  have hd := (one_sub_q_pos hp ht').ne'
  apply ContinuousAt.continuousWithinAt
  exact hm.mul (((continuousAt_const.mul hq).div (continuousAt_const.sub hq) hd))

theorem finite_density_integrable (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n)
    (hp : p.Prime) : IntegrableOn (density (normFactor D) n p) (Set.Ioi 0) := by
  refine (bound_integrable n hp).mono' (finite_density_measurable hD n hp) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_bound hD hn hp (Set.mem_Ioi.mp ht).le

theorem finite_cost_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime) :
    0 ≤ cost (normFactor D) n p := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_nonneg hD _ hp (Set.mem_Ioi.mp ht).le

theorem finite_balance (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D) :
    (∑ p ∈ D, cost (normFactor D) n p) -
      (∑ p ∈ n.primeFactors, cost (normFactor D) (n / p) p) =
      (if n = 1 then 1 else 0) - mass (normFactor D) n 0 := by
  have ho : ∀ p ∈ D, IntegrableOn (density (normFactor D) n p) (Set.Ioi 0) :=
    fun p hp => finite_density_integrable hD hn (hD p hp)
  have hi : ∀ p ∈ n.primeFactors,
      IntegrableOn (density (normFactor D) (n / p) p) (Set.Ioi 0) := by
    intro p hp
    exact finite_density_integrable hD (cofactor hn (Nat.mem_primeFactors.mp hp).2.1).1
      (hD p (hs hp))
  have hout := integrable_finset_sum D ho
  have hin := integrable_finset_sum n.primeFactors hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun t => (∑ p ∈ D, density (normFactor D) n p t) -
      ∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t)
    (fun _ ht => balance hD hn hs (Set.mem_Ici.mp ht))
    (hout.sub hin) (mass_tendsto hD hn)
  rw [integral_sub hout hin, integral_finset_sum D ho, integral_finset_sum _ hi] at he
  exact he

/-- Only finitely many outgoing edges are retained. -/
theorem finite_bound (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D)
    {S : Finset ℕ} (hS : S ⊆ D) :
    ∑ p ∈ S, cost (normFactor D) n p ≤
      (if n = 1 then 1 else 0) + ∑ p ∈ n.primeFactors, cost (normFactor D) (n / p) p := by
  have h := sum_le_sum_of_subset_of_nonneg hS
    (fun p hp _ => finite_cost_nonneg hD n (hD p hp))
  linarith [finite_balance hD hn hs, mass_nonneg hD n (le_refl 0)]

theorem normFactor_limit (ht : 0 ≤ t) :
    Tendsto (fun N => normFactor (dirs N) t) atTop (𝓝 (Z t)) := by
  apply tendsto_atTop_ciInf
  · intro N M hNM
    have hsub : dirs N ⊆ dirs M := by
      intro p hp
      obtain ⟨hp', hN⟩ := mem_dirs.mp hp
      exact mem_dirs.mpr ⟨hp', hN.trans hNM⟩
    apply prod_le_prod_of_subset_of_le_one hsub
    · exact fun p hp => (one_sub_q_pos (dirs_prime M p hp) ht).le
    exact fun p hp _ => sub_le_self _ (q_pos (dirs_prime M p hp) _).le
  · refine ⟨0, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact normFactor_nonneg (dirs_prime N) ht

theorem Z_nonneg (ht : 0 ≤ t) : 0 ≤ Z t :=
  ge_of_tendsto (normFactor_limit ht) (Eventually.of_forall fun N =>
    normFactor_nonneg (dirs_prime N) ht)

theorem Z_le_one (ht : 0 ≤ t) : Z t ≤ 1 :=
  le_of_tendsto (normFactor_limit ht) (Eventually.of_forall fun N =>
    normFactor_le_one (dirs_prime N) ht)

theorem density_limit (n p : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun N => density (normFactor (dirs N)) n p t) atTop (𝓝 (density Z n p t)) :=
  ((normFactor_limit ht).mul_const _).mul_const _

theorem density_limit_ae (n p : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun N => density (normFactor (dirs N)) n p t) atTop (𝓝 (density Z n p t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact density_limit n p (Set.mem_Ioi.mp ht).le

theorem density_integrable (hn : 0 < n) (hp : p.Prime) :
    IntegrableOn (density Z n p) (Set.Ioi 0) := by
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => finite_density_measurable (dirs_prime N) n hp) (density_limit_ae n p)
  refine (bound_integrable n hp).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  exact le_of_tendsto (density_limit n p ht').norm (Eventually.of_forall fun N =>
    finite_density_bound (dirs_prime N) hn hp ht')

theorem cost_limit (hn : 0 < n) (hp : p.Prime) :
    Tendsto (fun N => cost (normFactor (dirs N)) n p) atTop (𝓝 (cost Z n p)) := by
  refine tendsto_integral_of_dominated_convergence (bound n p)
    (fun N => finite_density_measurable (dirs_prime N) n hp) (bound_integrable n hp)
    ?_ (density_limit_ae n p)
  intro N
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_bound (dirs_prime N) hn hp (Set.mem_Ioi.mp ht).le

theorem cost_nonneg (hn : 0 < n) (hp : p.Prime) : 0 ≤ cost Z n p :=
  ge_of_tendsto (cost_limit hn hp) (Eventually.of_forall fun N =>
    finite_cost_nonneg (dirs_prime N) n hp)

end Farhi.Kernel
