import LayerLimits
import StabilityTail

/- Hit -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

def visit (A : Set ℕ) : Set Space := ⋃ n : A, hits reordered n.val
def J (A : Set ℕ) := prob.real (visit (A \ primes))
def start (p q : ℕ) := reordered 1 ⁻¹' {p} ∩ reordered 2 ⁻¹' {p*q}

theorem disjoint_hits (ha : Primitive A) :
    Pairwise (Function.onFun Disjoint fun n : A => hits reordered n.val) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro x ⟨k,hk⟩ ⟨l,hl⟩
  apply hne
  apply Subtype.ext
  rcases le_total k l with hkl|hlk
  · exact ha.2 i i.property j j.property (by rw [← hk,← hl]; exact divisibility from_jumps x k l hkl)
  · exact (ha.2 j j.property i i.property (by rw [← hl,← hk]; exact divisibility from_jumps x l k hlk)).symm

theorem measurable_hits (n : ℕ) : MeasurableSet (hits reordered n) := by
  rw [show hits reordered n = ⋃ k, reordered k ⁻¹' {n} by ext; simp [hits]]
  exact MeasurableSet.iUnion fun k => meas_reordered k (measurableSet_singleton _)

theorem visit_sum (ha : Primitive A) :
    HasSum (fun n : A => prob.real (hits reordered n.val)) (prob.real (visit A)) := by
  unfold visit
  simp only [Measure.real,measure_iUnion (disjoint_hits ha) (fun n => measurable_hits n.val)]
  rw [ENNReal.tsum_toReal_eq (fun n => measure_ne_top _ _)]
  apply ENNReal.hasSum_toReal
  rw [← measure_iUnion (disjoint_hits ha) (fun n => measurable_hits n.val)]
  exact measure_ne_top _ _

theorem visit_bound (ha : Primitive A) (hh : 0.78 ≤ h) : F h (A \ primes) ≤ J A := by
  have hu := visit_sum (comps_prim ha)
  unfold J
  rw [← hu.tsum_eq]
  refine ((Paper.ViaLayers.theorem1 (show 0 ≤ h by linarith)).1 _ (comps_prim ha)).tsum_le_tsum ?_ hu.summable
  intro n
  have hn := ha.1 _ n.property.1
  exact (w_anti (by norm_num) hh hn).trans (proposition4.2.2.2.1 _ hn n.property.2).le

theorem second_divides (hn : 2 ≤ n) (hc : ¬n.Prime) (he : x ∈ hits reordered n) :
    reordered 2 x ∣ n := by
  obtain ⟨k,rfl⟩ := he
  apply divisibility from_jumps
  rcases k with _|(_|k)
  · rw [(saturated x).1] at hn
    omega
  · exact (hc (root_prime from_jumps x)).elim
  · omega
end Farhi.Jumps.Stable
end

/- TwoSteps -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Finset

theorem finite_steps (ha : Primitive A) (S : Finset ↥(A \ primes)) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, Nat.Prime p)
    (hdiv : ∀ n ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ n.val → p ∈ Q) :
    ∑ n ∈ S, prob.real (hits reordered n.val) ≤ ∑ p ∈ Q, ∑ q ∈ Q, E p (p*q) := by
  let B (p q : ℕ) := pair p q ×ˢ (Set.univ : Set ℝ)
  have hu : (⋃ n ∈ S, hits reordered n.val) ⊆ ⋃ p ∈ Q, ⋃ q ∈ Q, B p q := by
    intro x hx
    obtain ⟨n,hn,he⟩ := Set.mem_iUnion₂.mp hx
    have hd := second_divides (ha.1 _ n.property.1) n.property.2 he
    change chain 1 x.1 * second x.1 ∣ n.val at hd
    exact Set.mem_iUnion₂.mpr ⟨_, hdiv _ hn _ (first_old x.1) (dvd_trans (dvd_mul_right _ _) hd),
      Set.mem_iUnion₂.mpr ⟨_,hdiv _ hn _ (second_old x.1) (dvd_trans (dvd_mul_left _ _) hd),
        pair_event.mpr ⟨rfl,rfl⟩, Set.mem_univ _⟩⟩
  have hd : (S : Set ↥(A \ primes)).PairwiseDisjoint (fun n => hits reordered n.val) :=
    fun _ _ _ _ h => disjoint_hits (comps_prim ha) h
  rw [← measureReal_biUnion_finset hd (fun _ _ => measurable_hits _)]
  apply (measureReal_mono hu (measure_ne_top prob _)).trans
  apply (measureReal_biUnion_finset_le Q _).trans
  refine sum_le_sum fun p hp => ?_
  apply (measureReal_biUnion_finset_le Q _).trans
  refine sum_le_sum fun q hq' => ?_
  unfold B
  rw [measureReal_prod_prod,probReal_univ,mul_one,pair_law (hq p hp) (hq q hq'),
    E_mul (hq p hp).two_le (hq q hq')]

theorem rough_J : ∃ Y : ℕ, ∀ A : Set ℕ, Primitive A → (∀ p ∈ primes \ A, Y ≤ p) →
    J A ≤ 0.8 * F threshold (primes \ A) := by
  obtain ⟨Y,hy⟩ := Tail.pairs
  refine ⟨Y,?_⟩
  intro A ha hl
  apply le_of_tendsto (visit_sum (comps_prim ha))
  refine Eventually.of_forall fun S => ?_
  let Q := S.biUnion fun n => n.val.primeFactors
  have hq : (Q : Set ℕ) ⊆ primes \ A := by
    intro p hp
    obtain ⟨n,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hpr,fun hpa => n.property.2 (ha.2 p hpa n n.property.1 hd ▸ hpr)⟩
  have hp : ∀ p ∈ Q, Nat.Prime p := fun _ h => (hq h).1
  have hf := finite_steps ha S Q hp (by
    intro n hn p hpr hd
    have h2 := ha.1 _ n.property.1
    exact mem_biUnion.mpr ⟨n,hn,Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩⟩)
  have hqle := finite_weight_le threshold_spec.nonneg (below_primes A)
    ((Paper.ViaLayers.theorem1 threshold_spec.nonneg).1 _ (below_primes A)) hq
  apply hf.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hqle (by norm_num : (0:ℝ) ≤ 0.8))
  rw [sort_pairs Q (fun p q => E p (p*q)),mul_sum]
  refine sum_le_sum fun p h => ?_
  exact hy p (hl p (hq h)) (hp p h) _ (fun q hq' =>
    ⟨hp q (mem_filter.mp hq').1,(mem_filter.mp hq').2⟩) _
    threshold_spec.nonneg threshold_spec.high.le
end Farhi.Jumps.Stable
end

/- RoughBound -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

theorem rough : ∃ Y : ℕ, ∀ A : Set ℕ, Primitive A → (∀ p ∈ primes \ A, Y ≤ p) →
    J A ≤ 0.8 * F threshold (primes \ A) ∧
    ∀ h : ℝ, 0 ≤ h → h ≤ threshold → F h (A \ primes) ≤ 0.9 * F h (primes \ A) := by
  obtain ⟨Y,hy⟩ := rough_J
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp 10)
  refine ⟨max Y N,?_⟩
  intro A ha hl
  have he := hy A ha fun p hp => (le_max_left _ _).trans (hl p hp)
  refine ⟨he,?_⟩
  intro h hh ht
  have hu : F h (A \ primes) ≤ 1.1 * F 0.78 (A \ primes) := by
    have hb := comps_prim ha
    unfold F
    rw [← tsum_mul_left]
    refine ((Paper.ViaLayers.theorem1 hh).1 _ hb).tsum_le_tsum ?_
      (((Paper.ViaLayers.theorem1 (by norm_num : (0:ℝ) ≤ 0.78)).1 _ hb).mul_left _)
    intro n
    have hn := hb.1 n n.property
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n.val ≠ 1 by omega)
    have hp' : p ∈ primes \ A := ⟨hp,fun hpa => n.property.2
      (ha.2 p hpa n n.property.1 hd ▸ hp)⟩
    have hge := (le_max_right Y N).trans ((hl p hp').trans (Nat.le_of_dvd (by omega) hd))
    have hn' : (0:ℝ) < n.val := by exact_mod_cast (show 0 < n.val by omega)
    have hx := (Real.lt_log_iff_exp_lt hn').mpr (hN.trans_le (by exact_mod_cast hge))
    have hp0 := Farhi.log_pos hn
    change w h n.val ≤ 1.1 * w 0.78 n.val
    unfold w
    field_simp
    linarith
  have hle := weights_decrease threshold_spec hh ht (below_primes A)
  linarith only [hu,visit_bound ha le_rfl,he,hle,weight_nonneg hh (below_primes A)]
end Farhi.Jumps.Stable
end

/- StartTwo -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Set

theorem from_two (hp : p.Prime) (ht : 2 < p) :
    prob.real (start 2 p) = r p + cost Z 2 p - w threshold p ∧
    0.01 * w threshold p ≤ prob.real (start 2 p) := by
  have he : start 2 p = (pair p 2 ∪ pair 2 p) ×ˢ (Iio (frac p))ᶜ := by
    ext ⟨ω,u⟩
    change (outcome (chain 1 ω) (second ω) u = 2 ∧ chain 1 ω * second ω = 2*p) ↔
      (((ω ∈ pair p 2) ∨ (ω ∈ pair 2 p)) ∧ ¬u < frac p)
    rw [pair_event,pair_event]
    constructor
    · rintro ⟨h,hprod⟩
      rcases possibilities (chain 1 ω) (second ω) u with h1|h2
      · have ha := h1.symm.trans h
        rw [ha] at hprod
        have hb := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hprod
        refine ⟨Or.inr ⟨ha,hb⟩,?_⟩
        intro hu
        simp [outcome,ha,hb,hu,ht.ne'] at h
      · have hb := h2.symm.trans h
        rw [hb,mul_comm] at hprod
        have ha := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hprod
        refine ⟨Or.inl ⟨ha,hb⟩,?_⟩
        intro hu
        simp [outcome,ha,hb,hu,ht.ne'] at h
    · rintro ⟨(⟨ha,hb⟩|⟨ha,hb⟩),hu⟩ <;> simp [outcome,ha,hb,ht.ne',hu,Nat.mul_comm]
  have hne : cost Z p 2 + cost Z 2 p ≠ 0 := by
    obtain ⟨a,b⟩ := bracket hp ht
    linarith
  rw [he,measureReal_prod_prod,pair_sum hp ht,measureReal_compl measurableSet_Iio,probReal_univ,
    toss hp ht,mul_sub,mul_one,frac,mul_div_cancel₀ _ hne]
  have hu := threshold_spec.routed_from_two hp ht
  rw [Root.routed, Transfer.move_two, Transfer.delta_eq _ hp ht, E_mul le_rfl hp] at hu
  constructor <;> linarith
end Farhi.Jumps.Stable
end

/- Excluded -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Set
def kept (A : Set ℕ) := ⋃ p : ↥(primes ∩ A), reordered 1 ⁻¹' {p.val}

theorem kept_prob (A : Set ℕ) :
    prob.real (kept A) = F threshold (primes ∩ A) := by
  have hd : Pairwise (Function.onFun Disjoint
      (fun p : ↥(primes ∩ A) => reordered 1 ⁻¹' {p.val})) := by
    intro p q hne
    exact disjoint_left.mpr fun x hx hy => hne
      (Subtype.ext ((show reordered 1 x = p.val from hx).symm.trans hy))
  rw [kept, Measure.real,measure_iUnion hd (fun _ => meas_reordered 1 (measurableSet_singleton _)),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact tsum_congr fun p => first_law _ p.property.1

theorem absent (ha : Primitive A) (hx : x ∈ visit (A \ primes))
    (hp : p.Prime) (hd : p ∣ reordered 2 x) : p ∉ A := by
  obtain ⟨n,he⟩ := mem_iUnion.mp hx
  have hv := second_divides (ha.1 _ n.property.1) n.property.2 he
  exact fun h => n.property.2 (ha.2 p h n n.property.1 (hd.trans hv) ▸ hp)

theorem mixed (ha : Primitive A) (hprime : q.Prime) (hq : q ∉ A) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A) :
    J A + F threshold (primes ∩ A) + ∑ p ∈ P, prob.real (start q p) ≤ 1 := by
  have hz := hprime.ne_zero
  have hb : Disjoint (visit (A \ primes)) (kept A) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,he⟩ := mem_iUnion.mp hy
    exact absent ha hx (show p.val.Prime from p.property.1)
      (by rw [← (show reordered 1 x = p.val from he)]; exact divisibility from_jumps x 1 2 (by decide))
      p.property.2
  have hc : Disjoint (visit (A \ primes) ∪ kept A) (⋃ p ∈ P, start q p) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp',h1,h2⟩ := mem_iUnion₂.mp hy
    rcases hx with hx|hx
    · exact absent ha hx (hp p hp').1
        (by rw [show reordered 2 x = q*p from h2]; exact dvd_mul_left _ _) (hp p hp').2
    · obtain ⟨u,hu⟩ := mem_iUnion.mp hx
      exact hq (((show reordered 1 x = u.val from hu).symm.trans (show reordered 1 x = q from h1))
        ▸ u.property.2)
  have hd : (P : Set ℕ).PairwiseDisjoint (start q) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun x hx hy => hne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz)
      ((show reordered 2 x = q*a from hx.2).symm.trans hy.2))
  have hm (p : ℕ) : MeasurableSet (start q p) :=
    (meas_reordered 1 (measurableSet_singleton _)).inter (meas_reordered 2 (measurableSet_singleton _))
  rw [J,← kept_prob,← measureReal_union hb
    (MeasurableSet.iUnion fun _ => meas_reordered 1 (measurableSet_singleton _)),
    ← measureReal_biUnion_finset hd (fun _ _ => hm _),
    ← measureReal_union hc (MeasurableSet.biUnion P.countable_toSet (fun _ _ => hm _))
      (measure_ne_top prob _) (measure_ne_top prob _)]
  exact (measureReal_mono (subset_univ _) (measure_ne_top prob _)).trans_eq probReal_univ
end Farhi.Jumps.Stable
end

/- JCases -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Farhi.Jumps.Stable
open Farhi.Kernel Argument
variable {p q n : ℕ} {A : Set ℕ} {h : ℝ} {x : Space}

open Finset

theorem two_out (ha : Primitive A) (h2 : 2 ∉ A) :
    J A + 1.01 * F threshold (primes ∩ A) ≤ 1 := by
  let T := primes ∩ A
  have hs : Tendsto (fun S : Finset T => ∑ p ∈ S, w threshold p.val) atTop (𝓝 (F threshold T)) :=
    ((Paper.ViaLayers.theorem1 threshold_spec.nonneg).1 T (present_prim A)).hasSum
  have hb : J A + F threshold T + 0.01 * F threshold T ≤ 1 := by
    apply le_of_tendsto ((hs.const_mul 0.01).const_add _)
    refine Eventually.of_forall fun S => ?_
    let P := S.image (fun p => p.val)
    have hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A := by
      intro p h
      obtain ⟨q, _, rfl⟩ := mem_image.mp h
      exact q.property
    apply le_trans _ (mixed ha Nat.prime_two h2 P hp)
    refine add_le_add_right ?_ _
    rw [← sum_image (f := w threshold) (g := fun p : T => p.val) Subtype.val_injective.injOn,
      Finset.mul_sum]
    refine sum_le_sum fun p hp' => ?_
    obtain ⟨hprime,hpa⟩ := hp p hp'
    have hne : p ≠ 2 := fun e => h2 (e ▸ hpa)
    exact (from_two hprime (lt_of_le_of_ne hprime.two_le (Ne.symm hne))).2
  change J A + 1.01 * F threshold T ≤ 1
  linarith only [hb]

theorem cases_J :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.005 ∧ ∀ A : Set ℕ, Primitive A →
      (2 ∈ A → J A ≤ (1-η) * F threshold (primes \ A)) ∧
      (2 ∉ A → J A + (1+η) * F threshold (primes ∩ A) ≤ 1) := by
  obtain ⟨Y,hY⟩ := rough_J
  obtain ⟨δ,hδ,hd⟩ := positive_on_initial (P := Nat.Prime)
    (f := fun p => prob.real (start p 2)) (fun p hp => positive_pairs p 2 hp Nat.prime_two) Y
  let η := min δ 0.005
  have he : 0 < η := lt_min hδ (by norm_num)
  have he' : η ≤ 0.005 := min_le_right _ _
  refine ⟨η,he,he',fun A ha => ⟨fun h2 => ?_,fun h2 => ?_⟩⟩
  · have hq := weight_nonneg threshold_spec.nonneg (below_primes A)
    by_cases hbig : ∀ p ∈ primes \ A, Y ≤ p
    · exact (hY A ha hbig).trans
        (mul_le_mul_of_nonneg_right (by linarith only [he']) hq)
    push Not at hbig
    obtain ⟨p,hpm,hpY⟩ := hbig
    have hp : p.Prime := hpm.1
    have hm := mixed ha hp hpm.2 {2}
      (fun r hr => (mem_singleton.mp hr).symm ▸ And.intro Nat.prime_two h2)
    rw [sum_singleton] at hm
    have hη : η ≤ prob.real (start p 2) := (min_le_left _ _).trans (hd _ hpY hp)
    have hsp := prime_split threshold_spec threshold_spec.nonneg ha
    rw [threshold_spec.eq] at hsp
    have hu : F threshold (primes \ A) ≤ 1 := by
      linarith only [hsp,weight_nonneg threshold_spec.nonneg (present_prim A)]
    linarith only [hsp,hm,hη,mul_le_of_le_one_right he.le hu]
  · exact le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (show 1+η ≤ 1.01 by linarith) (weight_nonneg threshold_spec.nonneg
        (present_prim A))) _) (two_out ha h2)
end Farhi.Jumps.Stable
end

#print axioms Farhi.Jumps.Stable.disjoint_hits
#print axioms Farhi.Jumps.Stable.measurable_hits
#print axioms Farhi.Jumps.Stable.visit_sum
#print axioms Farhi.Jumps.Stable.visit_bound
#print axioms Farhi.Jumps.Stable.second_divides
#print axioms Farhi.Jumps.Stable.finite_steps
#print axioms Farhi.Jumps.Stable.rough_J
#print axioms Farhi.Jumps.Stable.rough
#print axioms Farhi.Jumps.Stable.from_two
#print axioms Farhi.Jumps.Stable.kept_prob
#print axioms Farhi.Jumps.Stable.absent
#print axioms Farhi.Jumps.Stable.mixed
#print axioms Farhi.Jumps.Stable.two_out
#print axioms Farhi.Jumps.Stable.cases_J
