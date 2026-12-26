import Mathlib.Analysis.Convex.Jensen
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Farhi.Main
import Farhi.HighLayers

/- Uniform -/
/-! Section 2. Product probability space for the independent uniforms.
Nonprime coordinates are unused. Resampling one coordinate gives a
Fubini formula that will be used at the random time of a prime jump. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Farhi.Jumps

abbrev Sample := ℕ → ℝ
def unif : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure unif where
  measure_univ := by simp [unif,Real.volume_Ioo]
instance : NoAtoms unif := by unfold unif; infer_instance
def law : Measure Sample := Measure.infinitePi (fun _ : ℕ => unif)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem independent : iIndepFun (fun i (ω : Sample) => ω i) law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ => id) (fun _ => measurable_id)

theorem coordinate (i : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    law {ω | ω i ∈ s} = unif s := by
  change law ((fun ω : Sample => ω i) ⁻¹' s) = _
  rw [← Measure.map_apply (show Measurable (fun ω : Sample => ω i) by fun_prop) hs, law,Measure.infinitePi_map_eval]

theorem inside : ∀ᵐ ω ∂law, ∀ i, ω i ∈ Ioo (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  change law {ω | ω i ∈ (Ioo (0:ℝ) 1)ᶜ} = 0
  rw [coordinate _ _ measurableSet_Ioo.compl,unif,Measure.restrict_apply measurableSet_Ioo.compl]
  simp

def put (p : ℕ) (z : ℝ × Sample) : Sample := fun i => if i = p then z.1 else z.2 i
theorem meas_put (p : ℕ) : Measurable (put p) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = p
  · simp only [put,if_pos hi]; exact measurable_fst
  · simp only [put,if_neg hi]
    fun_prop

theorem resample (p : ℕ) : (unif.prod law).map (put p) = law := by
  refine Measure.eq_infinitePi (fun _ : ℕ => unif) ?_
  intro s f hf
  rw [Measure.map_apply (meas_put p) (MeasurableSet.pi s.countable_toSet (fun i _ => hf i))]
  by_cases hp : p ∈ s
  · have h : put p ⁻¹' ((s : Set ℕ).pi f) = f p ×ˢ ((s.erase p : Finset ℕ) : Set ℕ).pi f := by
      ext z
      constructor
      · intro hz
        change ∀ i ∈ s, put p z i ∈ f i at hz
        refine ⟨by simpa [put] using hz p hp,?_⟩
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        simpa [put,hne] using hz i hm
      · rintro ⟨hz,hw⟩ i hi
        by_cases he : i = p
        · subst i; simpa [put] using hz
        · simpa [put,he] using hw i (Finset.mem_erase.mpr ⟨he,hi⟩)
    rw [h,Measure.prod_prod,law,Measure.infinitePi_pi _ (fun i _ => hf i)]
    exact Finset.mul_prod_erase s (fun i => unif (f i)) hp
  · have h : put p ⁻¹' ((s : Set ℕ).pi f) = univ ×ˢ (s : Set ℕ).pi f := by
      ext z
      simp only [mem_preimage,mem_prod,mem_univ,true_and,Set.mem_pi,Finset.mem_coe]
      exact forall_congr' fun i => forall_congr' fun hi => by
        simp [put,show i ≠ p from fun h => hp (h ▸ hi)]
    rw [h,Measure.prod_prod,measure_univ,one_mul,law,Measure.infinitePi_pi _ (fun i _ => hf i)]

theorem split (p : ℕ) {A : Set Sample} (ha : MeasurableSet A) :
    law A = ∫⁻ u, law {ω | put p (u,ω) ∈ A} ∂unif := by
  have he := congrArg (fun μ : Measure Sample => μ A) (resample p)
  dsimp only at he
  rw [Measure.map_apply (meas_put p) ha,Measure.prod_apply (ha.preimage (meas_put p))] at he
  exact he.symm
end Farhi.Jumps
end

/- Clock -/
/-! The jump to exponent j+1 occurs at time τ given by U = q(τ)^(j+1). -/
noncomputable section
open Real Filter Topology Set
namespace Farhi.Jumps
open Farhi.Kernel
variable {p : ℕ} {s t u : ℝ}

def cutoff (p j : ℕ) (t : ℝ) := q p t ^ (j+1)
def clock (p j : ℕ) (u : ℝ) := -(log u / ((j:ℝ)+1) + log p) / rate p

theorem decays (hp : p.Prime) : StrictAnti (q p) := by
  intro s t h
  have h0 := rate_pos hp
  exact div_lt_div_of_pos_right (exp_lt_exp.mpr (by nlinarith : -rate p*t < -rate p*s))
    (by exact_mod_cast hp.pos)

theorem decays_j (hp : p.Prime) (j : ℕ) : StrictAnti (cutoff p j) :=
  fun s t h => pow_lt_pow_left₀ (decays hp h) (q_pos hp t).le (by omega)

theorem clock_eq (hp : p.Prime) (j : ℕ) (t : ℝ) : clock p j (cutoff p j t) = t := by
  have hr := rate_pos hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [clock,cutoff,log_pow,q,log_div (exp_pos _).ne' hp'.ne',log_exp,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem cutoff_eq (hp : p.Prime) (j : ℕ) (hu : 0 < u) : cutoff p j (clock p j u) = u := by
  have hr := rate_pos hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  apply (Real.log_injOn_pos (show cutoff p j (clock p j u) ∈ Ioi 0 from
    pow_pos (q_pos hp _) _) hu)
  rw [cutoff,log_pow,q,log_div (exp_pos _).ne' hp'.ne',log_exp,clock,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem clock_pos (hp : p.Prime) (j : ℕ) (hu : 0 < u) :
    0 < clock p j u ↔ u < cutoff p j 0 := by
  rw [← (decays_j hp j).lt_iff_gt,cutoff_eq hp j hu]

theorem cutoff_range (hp : p.Prime) (j : ℕ) :
    cutoff p j '' Ioi 0 = Ioo 0 (cutoff p j 0) := by
  ext v
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨pow_pos (q_pos hp _) _,decays_j hp j ht⟩
  · intro hv
    exact ⟨clock p j v,(clock_pos hp j hv.1).mpr hv.2,cutoff_eq hp j hv.1⟩

theorem cutoff_deriv (p j : ℕ) (t : ℝ) :
    HasDerivAt (cutoff p j) (-(((j:ℝ)+1)*rate p*cutoff p j t)) t := by
  convert (q_deriv p t).fun_pow (j+1) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,cutoff,pow_succ]
  ring

theorem band (hp : p.Prime) (ht : 0 ≤ t) (j : ℕ) :
    0 < cutoff p j t ∧ cutoff p j t < q p t ^ j ∧ q p t ^ j ≤ 1 := by
  have hq := q_pos hp t
  have h1 : q p t < 1 := by linarith [q_half hp ht]
  refine ⟨pow_pos hq _,?_,pow_le_one₀ hq.le h1.le⟩
  rw [cutoff,pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) h1

end Farhi.Jumps
end

/- Events -/
/-! §2. First and second Borel–Cantelli estimates, and absence of
coincident jumps between two different primes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel

def early (t : ℝ) (p : ℕ) : Set Sample := {ω | p.Prime ∧ ω p ∈ Ioo 0 (q p t)}

theorem early_measure {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    law (early t p) = ENNReal.ofReal (if p.Prime then q p t else 0) := by
  by_cases hp : p.Prime
  · have hs : Ioo 0 (q p t) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl (by linarith [q_half hp ht])
    rw [show early t p = {ω : Sample | ω p ∈ Ioo 0 (q p t)} by ext; simp [early,hp],
      coordinate _ _ measurableSet_Ioo,unif,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left hs,Real.volume_Ioo,sub_zero,if_pos hp]
  · simp [early,hp]

theorem finite_early {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂law, {p | ω ∈ early t p}.Finite := by
  apply ae_finite_setOf_mem
  simp_rw [early_measure ht.le]
  apply Summable.tsum_ofReal_ne_top
  have hs : Summable (fun p : ℕ => (p:ℝ) ^ (-(1+t))) := Real.summable_nat_rpow.mpr (by linarith)
  apply hs.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 2] with p hp
  by_cases h : p.Prime
  · rw [if_pos h, q_odd h hp.ne',Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · rw [if_neg h,norm_zero]; positivity

theorem locally_finite :
    ∀ᵐ ω ∂law, ∀ t : ℝ, 0 < t → {p | ω ∈ early t p}.Finite := by
  have he : ∀ᵐ ω ∂law, ∀ n : ℕ, {p | ω ∈ early (1/((n:ℝ)+1)) p}.Finite :=
    ae_all_iff.mpr fun _ => finite_early (by positivity)
  filter_upwards [he] with ω h t ht
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht)).exists
  exact (h n).subset fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans (decays hp.1 hn)⟩

theorem infinitely_many : ∀ᵐ ω ∂law, ∀ N, ∃ p ≥ N, ω ∈ early 0 p := by
  let S (p : ℕ) := if p.Prime then Ioo 0 (q p 0) else ∅
  have hm (p : ℕ) : MeasurableSet (S p) := by unfold S; split <;> simp
  have he (p : ℕ) : early 0 p = {ω : Sample | ω p ∈ S p} := by
    ext ω; by_cases hp : p.Prime <;> simp [early,S,hp]
  have ha (p : ℕ) : MeasurableSet (early 0 p) := by
    rw [he]; exact (hm p).preimage (show Measurable (fun ω : Sample => ω p) by fun_prop)
  have hi : iIndepSet (early 0) law := by
    apply (iIndepSet_iff_meas_biInter ha).mpr
    intro s
    have he' : (⋂ i ∈ s, early 0 i) = (s : Set ℕ).pi S := by
      ext ω; simp only [mem_iInter,he,mem_setOf_eq,Set.mem_pi,Finset.mem_coe]
    rw [he',law,Measure.infinitePi_pi _ (fun i _ => hm i)]
    exact Finset.prod_congr rfl fun p _ => by rw [he]; exact (coordinate p _ (hm _)).symm
  have hd : ∑' p, law (early 0 p) = ∞ := by
    by_contra h
    apply not_summable_one_div_on_primes
    refine (ENNReal.summable_toReal h).congr fun p => ?_
    rw [early_measure le_rfl]
    by_cases hp : p.Prime
    · rw [if_pos hp,ENNReal.toReal_ofReal (q_pos hp _).le]
      simp [Set.indicator,hp,q]
    · simp [Set.indicator,hp]
  have hb := measure_limsup_eq_one ha hi hd
  have h : ∀ᵐ ω ∂law, ω ∈ limsup (early 0) atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup ha)).mpr hb
  exact h.mono fun _ hω => frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hω)

theorem no_tie {p i : ℕ} (hne : p ≠ i) (j k : ℕ) :
    ∀ᵐ ω ∂law, ω p ≠ cutoff p j (clock i k (ω i)) := by
  let A := {ω : Sample | ω p = cutoff p j (clock i k (ω i))}
  have ha : MeasurableSet A := by
    unfold A cutoff q clock
    apply measurableSet_eq_fun <;> fun_prop
  rw [ae_iff]
  simp only [not_not]
  change law A = 0
  have h := Measure.map_apply (μ := unif.prod law) (meas_put p) ha
  rw [resample,Measure.prod_apply_symm (ha.preimage (meas_put p))] at h
  rw [h]
  have hz (ω : Sample) :
      (fun u => (u,ω)) ⁻¹' (put p ⁻¹' A) = {cutoff p j (clock i k (ω i))} := by
    ext u; simp [A,put,hne.symm]
  simp [hz]
end Farhi.Jumps
end

/- State -/
/-! The simultaneous exponent vector. At fixed time we may use open
intervals on either side, since the endpoints have zero mass. At a jump
we keep both conventions separate. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n : ℕ} {t : ℝ}

def box (n : ℕ) (t : ℝ) (p : ℕ) :=
  Ico (cutoff p (n.factorization p) t) (q p t ^ n.factorization p)
def before (n : ℕ) (t : ℝ) : Set Sample := Set.pi primes (box n t)
def after (n : ℕ) (t : ℝ) : Set Sample :=
  Set.pi primes (fun p => Ioc (cutoff p (n.factorization p) t) (q p t ^ n.factorization p))

theorem box_measure (hp : p.Prime) (ht : 0 ≤ t) (n : ℕ) :
    unif (box n t p) = ENNReal.ofReal ((1-q p t)*q p t ^ n.factorization p) := by
  have h := band hp ht (n.factorization p)
  have hs : box n t p ⊆ Ioo (0:ℝ) 1 := fun _ hu => ⟨h.1.trans_le hu.1,hu.2.trans_le h.2.2⟩
  rw [unif,Measure.restrict_apply (show MeasurableSet (box n t p) from measurableSet_Ico),inter_eq_self_of_subset_left hs,
      box,Real.volume_Ico,cutoff,pow_succ]
  congr 1
  ring

theorem geom_product {s : Finset ℕ} (hn : 0 < n) (hs : n.primeFactors ⊆ s) (t : ℝ) :
    (∏ p ∈ s, q p t ^ n.factorization p) = exp (-score n * t) / (n:ℝ) := by
  have hprod : ∏ p ∈ s, (p:ℝ)^n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at h
    have h' : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = n := by exact_mod_cast h
    rw [← h']
    symm
    apply Finset.prod_subset hs
    intro p _ hp
    have he : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
    rw [he,pow_zero]
  simp only [q,div_pow,Finset.prod_div_distrib,hprod,← Real.exp_nat_mul,← Real.exp_sum,
    score_on hs]
  congr 2
  rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

theorem finite_box {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hn : 0 < n)
    (hsub : n.primeFactors ⊆ s) (ht : 0 ≤ t) :
    law ((s : Set ℕ).pi (box n t)) = ENNReal.ofReal (mass (normFactor s) n t) := by
  rw [law,Measure.infinitePi_pi (t := box n t) _ (fun _ _ => measurableSet_Ico)]
  rw [Finset.prod_congr rfl (fun p hp => box_measure (hs p hp) ht n)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p hp => mul_nonneg
    (one_sub_q_pos (hs p hp) ht).le (pow_nonneg (q_pos (hs p hp) _).le _)),
    Finset.prod_mul_distrib,geom_product hn hsub]
  rfl

theorem meas_before (n : ℕ) (t : ℝ) : MeasurableSet (before n t) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

theorem state_mass (hn : 0 < n) (ht : 0 ≤ t) :
    law (before n t) = ENNReal.ofReal (mass Z n t) := by
  let A (N : ℕ) := ((dirs N : Finset ℕ) : Set ℕ).pi (box n t)
  have hm : Antitone A := by
    intro N M h ω hω p hp
    have ⟨h1,h2⟩ := mem_dirs.mp hp
    exact hω p (mem_dirs.mpr ⟨h1,h2.trans h⟩)
  have he : before n t = ⋂ N, A N := by
    ext ω
    rw [mem_iInter]
    exact ⟨fun h N p hp => h p (dirs_prime N p hp),fun h p hp => h p p
      (mem_dirs.mpr ⟨hp,le_rfl⟩)⟩
  have hl := tendsto_measure_iInter_atTop (μ := law) (s := A)
    (fun N => (show MeasurableSet (A N) from MeasurableSet.pi (dirs N).countable_toSet
      (fun _ _ => measurableSet_Ico)).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he]
  apply tendsto_nhds_unique hl
  refine ((ENNReal.continuous_ofReal.tendsto _).comp ((normFactor_limit ht).mul_const
    (exp (-score n*t)/n))).congr' ?_
  filter_upwards [eventually_dirs (S := n.primeFactors) (fun p hp =>
    (Nat.mem_primeFactors.mp hp).1)] with N hN
  exact (finite_box (dirs_prime N) hn hN ht).symm

theorem state_mass_after (hn : 0 < n) (ht : 0 ≤ t) :
    law (after n t) = ENNReal.ofReal (mass Z n t) := by
  rw [← state_mass hn ht]
  apply measure_congr
  have ha (f : ℕ → ℝ) : ∀ᵐ ω ∂law, ∀ p : ℕ, ω p ≠ f p := by
    apply ae_all_iff.mpr
    intro p
    rw [ae_iff]
    simp only [not_not]
    exact (coordinate p {f p} (measurableSet_singleton _)).trans (measure_singleton _)
  filter_upwards [ha (fun p => cutoff p (n.factorization p) t),
    ha (fun p => q p t ^ n.factorization p)] with ω hu hv
  apply propext
  exact ⟨fun h p hp => ⟨(h p hp).1.le,lt_of_le_of_ne (h p hp).2 (hv p)⟩,
    fun h p hp => ⟨lt_of_le_of_ne (h p hp).1 (hu p).symm,(h p hp).2.le⟩⟩
end Farhi.Jumps
end

/- Entrance -/
/-! §2. An edge is defined by the actual jump of the chosen prime,
with every other exponent read at that jump time. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n : ℕ} {t u : ℝ}

def rest (n p : ℕ) (t : ℝ) : Set Sample :=
  Set.pi (primes \ {p}) (box n t)

def edge (n p : ℕ) : Set Sample := {ω |
    ω p ∈ Ioo 0 (cutoff p (n.factorization p) 0) ∧
    ω ∈ rest n p (clock p (n.factorization p) (ω p))}

theorem meas_edge (n p : ℕ) : MeasurableSet (edge n p) := by
  let c := fun ω : Sample => clock p (n.factorization p) (ω p)
  have hc : Measurable c := by unfold c clock; fun_prop
  have hr : MeasurableSet {ω | ω ∈ rest n p (c ω)} := by
    rw [show {ω | ω ∈ rest n p (c ω)} =
        ⋂ i ∈ primes \ {p}, {ω | ω i ∈ box n (c ω) i} by ext ω; simp [rest,Set.mem_pi]]
    apply MeasurableSet.biInter (Set.to_countable _)
    intro i _
    have hl : Measurable (fun ω : Sample => cutoff i (n.factorization i) (c ω)) := by
      unfold cutoff q; fun_prop
    have hu : Measurable (fun ω : Sample => q i (c ω) ^ n.factorization i) := by
      unfold q; fun_prop
    have hm : Measurable (fun ω : Sample => ω i) := by fun_prop
    exact (measurableSet_le hl hm).inter (measurableSet_lt hm hu)
  exact (measurableSet_Ioo.preimage (show Measurable (fun ω : Sample => ω p) by fun_prop)).inter hr

theorem rest_independent (p n : ℕ) (t : ℝ) (ω : Sample) (u : ℝ) :
    put p (u,ω) ∈ rest n p t ↔ ω ∈ rest n p t := by
  simp only [rest,Set.mem_pi]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp [put,show i ≠ p from hi.2]

theorem rest_mass (hp : p.Prime) (hn : 0 < n) (ht : 0 ≤ t) :
    ((1-q p t)*q p t ^ n.factorization p) * law.real (rest n p t) = mass Z n t := by
  have hs : put p ⁻¹' before n t = box n t p ×ˢ rest n p t := by
    ext z
    rcases z with ⟨u,ω⟩
    constructor
    · intro h
      change ∀ i ∈ primes, put p (u,ω) i ∈ box n t i at h
      refine ⟨by simpa [put] using h p hp, (rest_independent p n t ω u).mp ?_⟩
      exact fun i hi => h i hi.1
    · rintro ⟨hu,hω⟩ i hi
      by_cases he : i = p
      · subst i; simpa [put] using hu
      · exact (rest_independent p n t ω u).mpr hω i ⟨hi,he⟩
  have h := Measure.map_apply (μ := unif.prod law) (meas_put p) (meas_before n t)
  rw [resample,hs,Measure.prod_prod,box_measure hp ht,state_mass hn ht] at h
  have he := congrArg ENNReal.toReal h.symm
  have hq := q_pos hp t
  have hb := one_sub_q_pos hp ht
  have hz : 0 ≤ mass Z n t := mul_nonneg (Z_nonneg ht) (by positivity)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hz] at he
  exact he

theorem edge_clock (n p : ℕ) (hp : p.Prime) (ω : Sample) (hu : 0 < ω p) :
    ω ∈ edge n p ↔ 0 < clock p (n.factorization p) (ω p) ∧
      ω ∈ rest n p (clock p (n.factorization p) (ω p)) := by
  simp only [edge,mem_setOf_eq,mem_Ioo,hu,true_and,clock_pos hp _ hu]
end Farhi.Jumps
end

/- Density -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}

theorem jump_density (hp : p.Prime) (hn : 0 < n) :
    law (edge n p) = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (density Z n p t) := by
  let j := n.factorization p
  let S := Ioo 0 (cutoff p j 0)
  let g := fun u => law (rest n p (clock p j u))
  have hfun : (fun u => law {ω | put p (u,ω) ∈ edge n p}) = S.indicator g := by
    funext u
    by_cases h : u ∈ S
    · rw [indicator_of_mem h]
      have : (fun ω => put p (u,ω)) ⁻¹' edge n p = rest n p (clock p j u) := by
        ext ω
        change put p (u,ω) ∈ edge n p ↔ _
        unfold edge
        simp only [mem_setOf_eq, show put p (u,ω) p = u by simp [put],rest_independent]
        exact and_iff_right h
      exact congrArg law this
    · rw [indicator_of_notMem h]
      change u ∉ Ioo 0 (cutoff p (n.factorization p) 0) at h
      simp only [edge,mem_setOf_eq,show ∀ ω, put p (u,ω) p = u by simp [put], h,false_and]
      simp
  have hsub : S ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ((band hp le_rfl j).2.1.le.trans
    (band hp le_rfl j).2.2)
  rw [split p (meas_edge n p),hfun,lintegral_indicator measurableSet_Ioo,unif,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hsub,
    show S = cutoff p j '' Ioi 0 from (cutoff_range hp j).symm,
    lintegral_image_eq_lintegral_abs_deriv_mul (f := cutoff p j)
      (f' := fun t => -(((j:ℝ)+1)*rate p*cutoff p j t)) measurableSet_Ioi
      (fun t _ => (cutoff_deriv p j t).hasDerivWithinAt) (decays_j hp j).injective.injOn g]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have hr := rate_pos hp
  have hu := (band hp ht' j).1
  have hs := one_sub_q_pos hp ht'
  have hd : density Z n p t = (((j:ℝ)+1)*rate p*cutoff p j t)*law.real (rest n p t) := by
    rw [density,← rest_mass hp hn ht',cutoff,pow_succ]
    unfold j
    field_simp
  dsimp only [g]
  rw [clock_eq hp,abs_neg,abs_of_pos (by positivity),hd]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity),Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem edge_cost (hn : 0 < n) (hp : p.Prime) :
    law.real (edge n p) = cost Z n p := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi 0)] density Z n p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hz := Z_nonneg (le_of_lt ht)
    have hq := q_pos hp t
    have hr := rate_pos hp
    have hs := one_sub_q_pos hp (le_of_lt ht)
    unfold density mass
    positivity
  rw [Measure.real,jump_density hp hn,cost,
    integral_eq_lintegral_of_nonneg_ae h (density_integrable hn hp).aestronglyMeasurable]
end Farhi.Jumps
end

/- Next -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}

structure Good (ω : Sample) : Prop where
  unit : ∀ i, ω i ∈ Ioo (0:ℝ) 1
  finite : ∀ t : ℝ, 0 < t → {p | ω ∈ early t p}.Finite
  infinite : ∀ N, ∃ p ≥ N, ω ∈ early 0 p
  distinct : ∀ p i j k, p ≠ i → ω p ≠ cutoff p j (clock i k (ω i))

theorem good_ae : ∀ᵐ ω ∂law, Good ω := by
  have hd : ∀ᵐ ω ∂law, ∀ p i j k, p ≠ i → ω p ≠ cutoff p j (clock i k (ω i)) := by
    simp only [ae_all_iff]
    intro p i j k h
    exact no_tie h j k
  filter_upwards [inside,locally_finite,infinitely_many,hd] with ω a b c d
  exact ⟨a,b,c,d⟩

def time (n : ℕ) (ω : Sample) (p : ℕ) := clock p (n.factorization p) (ω p)

theorem attained (h : Good ω) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 0 < time n ω p ∧ ∀ i : ℕ, i.Prime → time n ω i ≤ time n ω p := by
  obtain ⟨a,ha,ha',hu,hq⟩ := h.infinite (n+1)
  have ht : 0 < time n ω a := by
    rw [time,clock_pos ha' _ hu,Nat.factorization_eq_zero_of_lt ha]
    simpa [cutoff] using hq
  let t := time n ω a / 2
  have ht' : 0 < t := half_pos ht
  have hm (i : ℕ) (hi : i.Prime) (he : t < time n ω i) : ω ∈ early t i := by
    refine ⟨hi,(h.unit i).1,?_⟩
    have hiq := q_pos hi (time n ω i)
    have hib := q_half hi (ht'.trans he).le
    have hi1 : q i (time n ω i) ≤ 1 := by linarith
    calc
      ω i = cutoff i (n.factorization i) (time n ω i) := (cutoff_eq hi _ (h.unit i).1).symm
      _ ≤ q i (time n ω i) := by
        simpa only [pow_one] using pow_le_pow_of_le_one hiq.le hi1 (Nat.succ_le_succ
          (Nat.zero_le (n.factorization i)))
      _ < _ := decays hi he
  have f := h.finite t ht'
  have hfa : a ∈ f.toFinset := f.mem_toFinset.mpr (hm a ha' (half_lt_self ht))
  obtain ⟨p,hp,hmx⟩ := f.toFinset.exists_max_image (time n ω) ⟨a,hfa⟩
  have hp' : Nat.Prime p := (f.mem_toFinset.mp hp).1
  refine ⟨p,hp',ht.trans_le (hmx a hfa),fun i hi => ?_⟩
  rcases le_or_gt (time n ω i) t with hi'|hi'
  · exact hi'.trans ((half_lt_self ht).le.trans (hmx a hfa))
  · exact hmx i (f.mem_toFinset.mpr (hm i hi hi'))

def reached (n : ℕ) (ω : Sample) : Prop := n = 1 ∨ ∃ t : ℝ, 0 < t ∧ ω ∈ after n t

theorem next_exists (h : Good ω) (hv : reached n ω) :
    ∃ p : ℕ, p.Prime ∧ ω ∈ edge n p := by
  obtain ⟨p,hp,ht,hmax⟩ := attained h n
  refine ⟨p,hp,(edge_clock n p hp ω (h.unit p).1).mpr ⟨ht,?_⟩⟩
  intro i hi
  have hi' : Nat.Prime i := hi.1
  change ω i ∈ box n (time n ω p) i
  refine ⟨(le_trans ((decays_j hi' _).antitone (hmax i hi'))
    (cutoff_eq hi' _ (h.unit i).1).le),?_⟩
  by_cases hz : n.factorization i = 0
  · simpa [hz] using (h.unit i).2
  rcases hv with rfl|⟨s,_,hs⟩
  · simp at hz
  have hlt : time n ω p < s := (decays_j hp _).lt_iff_gt.mp
    ((hs p hp).1.trans_eq (cutoff_eq hp _ (h.unit p).1).symm)
  exact (hs i hi').2.trans_lt (pow_lt_pow_left₀ (decays hi' hlt) (q_pos hi' _).le hz)
end Farhi.Jumps
end

/- Step -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}

theorem edge_before (h : Good ω) (hp : p.Prime) (he : ω ∈ edge n p) :
    0 < time n ω p ∧ ω ∈ before n (time n ω p) := by
  obtain ⟨ht,hr⟩ := (edge_clock n p hp ω (h.unit p).1).mp he
  refine ⟨ht,fun i hi => ?_⟩
  by_cases hi' : i = p
  · subst i
    have hx := cutoff_eq hp (n.factorization p) (h.unit p).1
    exact ⟨hx.le,hx.symm.trans_lt (band hp ht.le _).2.1⟩
  · exact hr i ⟨hi,hi'⟩

theorem edge_after (h : Good ω) (hn : 0 < n) (hp : p.Prime) (he : ω ∈ edge n p) :
    ω ∈ after (n*p) (time n ω p) := by
  obtain ⟨ht,hr⟩ := edge_before h hp he
  intro i hi
  simp only [Nat.factorization_mul hn.ne' hp.ne_zero,Finsupp.add_apply,hp.factorization]
  by_cases hpi : p = i
  · subst i
    rw [Finsupp.single_eq_same]
    have hx := cutoff_eq hp (n.factorization p) (h.unit p).1
    exact ⟨(band hp ht.le _).2.1.trans_eq hx,hx.ge⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hpi),add_zero]
    exact ⟨lt_of_le_of_ne (hr i hi).1 (Ne.symm (h.distinct i p _ _ (Ne.symm hpi))),(hr i hi).2.le⟩

theorem unique_edge (h : Good ω) (hp : p.Prime) (he : ω ∈ edge n p)
    (hi : i.Prime) (hf : ω ∈ edge n i) : p = i := by
  have cmp (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hb' : ω ∈ edge n b) :
      time n ω a ≤ time n ω b := (decays_j ha (n.factorization a)).le_iff_ge.mp
        (((edge_before h hb hb').2 a ha).1.trans_eq (cutoff_eq ha _ (h.unit a).1).symm)
  by_contra hne
  apply h.distinct p i (n.factorization p) (n.factorization i) hne
  change ω p = cutoff p (n.factorization p) (time n ω i)
  rw [← le_antisymm (cmp p i hp hi hf) (cmp i p hi hp he)]
  exact (cutoff_eq hp _ (h.unit p).1).symm

theorem ordered {s : ℝ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (hle : t ≤ s) (ha : ω ∈ before m s) (hb : ω ∈ before n t) : m ∣ n := by
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' hn.ne').mp
  intro i hi
  by_contra! h
  have hq := q_pos hi t
  have h1 : q i t ≤ 1 := by linarith [q_half hi ht.le]
  apply (ha i hi).2.not_ge
  exact (pow_le_pow_left₀ (q_pos hi s).le ((decays hi).antitone hle) _).trans
    ((pow_le_pow_of_le_one hq.le h1 (show n.factorization i + 1 ≤ m.factorization i from h)).trans
      (hb i hi).1)
end Farhi.Jumps
end

/- Chain -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

def candidates (n : ℕ) (ω : Sample) (p : ℕ) : Prop :=
  p.Prime ∧ (ω ∈ edge n p ∨ ω ∉ ⋃ i ∈ primes, edge n i)

theorem available (n : ℕ) (ω : Sample) : ∃ p, candidates n ω p := by
  by_cases h : ω ∈ ⋃ i ∈ primes, edge n i
  · obtain ⟨p,hp,hp'⟩ := mem_iUnion₂.mp h
    exact ⟨p,hp,Or.inl hp'⟩
  · exact ⟨2,Nat.prime_two,Or.inr h⟩

def pick (n : ℕ) (ω : Sample) := Nat.find (available n ω)

theorem selected (n : ℕ) (ω : Sample) : candidates n ω (pick n ω) :=
  Nat.find_spec (available n ω)

theorem meas_pick (n : ℕ) : Measurable (pick n) := by
  apply measurable_find (available n)
  intro k
  exact (MeasurableSet.const k.Prime).inter ((meas_edge n k).union
    (MeasurableSet.biUnion (Set.to_countable primes) (fun i _ => meas_edge n i)).compl)

def chain : ℕ → Sample → ℕ
  | 0, _ => 1
  | k+1, ω => chain k ω * pick (chain k ω) ω

theorem meas_dependent {f : ℕ → Sample → ℕ} {g : Sample → ℕ}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) : Measurable (fun ω => f (g ω) ω) := by
  have h : Measurable (fun x : ℕ × Sample => f x.1 x.2) :=
    measurable_from_prod_countable_right hf
  have hj : Measurable (fun ω => (g ω,ω)) := hg.prodMk measurable_id
  exact h.comp hj

theorem meas_chain (k : ℕ) : Measurable (chain k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hj := meas_dependent meas_pick ih
    change Measurable (fun ω => chain k ω * pick (chain k ω) ω)
    exact ih.mul hj

theorem chain_pos (k : ℕ) (ω : Sample) : 0 < chain k ω := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos ih (selected _ ω).1.pos

theorem rank (k : ℕ) (ω : Sample) : Ω (chain k ω) = k := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    have hp := (selected (chain k ω) ω).1
    rw [chain,cardFactors_mul (chain_pos k ω).ne' hp.ne_zero,cardFactors_apply_prime hp,ih]

theorem active (h : Good ω) (k : ℕ) :
    ω ∈ edge (chain k ω) (pick (chain k ω) ω) := by
  suffices reached (chain k ω) ω by
    obtain ⟨i,hi,he⟩ := next_exists h this
    exact (selected _ ω).2.resolve_right (not_not.mpr (mem_iUnion₂.mpr ⟨i,hi,he⟩))
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    obtain ⟨i,hi,he⟩ := next_exists h ih
    have hsel := selected (chain k ω) ω
    have he' := hsel.2.resolve_right (not_not.mpr (mem_iUnion₂.mpr ⟨i,hi,he⟩))
    exact Or.inr ⟨_,(edge_before h hsel.1 he').1,edge_after h (chain_pos k ω) hsel.1 he'⟩

theorem same_rank (ha : 0 < m) (hb : 0 < n) (he : Ω m = Ω n) (hd : m ∣ n) : m = n := by
  obtain ⟨d,rfl⟩ := hd
  have hd : d ≠ 0 := by intro h; simp [h] at hb
  rw [cardFactors_mul ha.ne' hd] at he
  have h1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega : Ω d = 0)).resolve_left hd
  simp [h1]

theorem occurs (h : Good ω) (hn : 0 < n) (hp : p.Prime) :
    ω ∈ edge n p ↔ chain (Ω n) ω = n ∧ chain (Ω n+1) ω = n*p := by
  have hs := selected (chain (Ω n) ω) ω
  have hv := active h (Ω n)
  have hc := chain_pos (Ω n) ω
  change ω ∈ edge n p ↔ chain (Ω n) ω = n ∧ chain (Ω n) ω * pick (chain (Ω n) ω) ω = n*p
  constructor
  · intro he
    obtain ⟨ht,ha⟩ := edge_before h hp he
    obtain ⟨hu,hb⟩ := edge_before h hs.1 hv
    have hx : chain (Ω n) ω = n := by
      rcases le_total (time n ω p) (time (chain (Ω n) ω) ω (pick (chain (Ω n) ω) ω)) with hle|hle
      · exact same_rank hc hn (rank _ _) (ordered hc hn ht hle hb ha)
      · exact (same_rank hn hc (rank _ _).symm (ordered hn hc hu hle ha hb)).symm
    rw [hx] at hv ⊢
    exact ⟨rfl,congrArg (n*·) (unique_edge h (selected n ω).1 hv hp he)⟩
  · rintro ⟨hx,he⟩
    rw [hx] at he hv
    rwa [← Nat.eq_of_mul_eq_mul_left hn he]
end Farhi.Jumps
end

/- MultiJensen -/
noncomputable section
namespace Farhi.Jumps.Jensen
open Farhi.Kernel Finset Real Transform MeasureTheory
open scoped ArithmeticFunction.Omega
variable {n p : ℕ} {t : ℝ}

theorem multiplicity (n : ℕ) : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) = Ω n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    Nat.cast_sum]

theorem average (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) (ht : 0 < t) :
    score n / (exp ((1+t)*score n / (Ω n : ℝ))-1) ≤ bonus n t := by
  have hk : (0:ℝ) < Ω n := by
    exact_mod_cast ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
  have hj := phi_convex.map_sum_le (t:=n.primeFactors)
    (w:=fun p => (n.factorization p:ℝ)/Ω n) (p:=fun p => (1+t)*rate p)
    (fun p _ => by positivity)
    (by rw [← sum_div, multiplicity, div_self hk.ne'])
    (fun p hp => mul_pos (by positivity) (rate_pos (Nat.mem_primeFactors.mp hp).1))
  simp only [smul_eq_mul] at hj
  have hs : ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)/Ω n * ((1+t)*rate p) =
      (1+t)*score n / (Ω n:ℝ) := by
    rw [score,mul_sum,sum_div]
    apply sum_congr rfl
    intro p _
    ring
  have he : ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)/Ω n * phi ((1+t)*rate p) =
      (1+t)*bonus n t / (Ω n:ℝ) := by
    rw [bonus,mul_sum,sum_div]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by rintro rfl; contradiction
    have hr := rate_pos hpp
    have hq : q p t = 1 / exp ((1+t)*rate p) := by
      rw [one_div, ← Real.exp_neg, q, rate, if_neg hne]
      conv_lhs => rhs; rw [← Real.exp_log (by exact_mod_cast hpp.pos : (0:ℝ) < p)]
      rw [← Real.exp_sub]
      congr 1
      ring
    have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < (1+t)*rate p))
    have he' := one_sub_q_pos hpp ht.le
    rw [hq] at he'
    rw [hq,phi]
    field_simp
  rw [hs,he,phi] at hj
  apply le_of_mul_le_mul_left _ (show 0 < (1+t)/(Ω n:ℝ) by positivity)
  convert hj using 1 <;> ring

theorem bonus_all (hn : 2 ≤ n) (hc : ¬n.Prime) (ho : ¬2 ∣ n) (ht : 0 < t) :
    score n * exp (-(1+t)*(score n/2)) ≤ bonus n t := by
  have hk : (2:ℝ) ≤ Ω n := by
    have hpos : 0 < Ω n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
    have hne := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc
    exact_mod_cast (show 2 ≤ Ω n by omega)
  have hs : 0 < score n := by linarith [score_ge_one hn]
  have hk' : (0:ℝ) < Ω n := by linarith
  have hv := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < (1+t)*score n / (Ω n:ℝ)))
  apply le_trans _ (average hn ho ht)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left hs.le hv
  apply le_trans (sub_le_self _ zero_le_one)
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc]
  gcongr
end Farhi.Jumps.Jensen
end

/- AllComposite -/
noncomputable section
namespace Farhi.Jumps.Jensen
open Farhi.Kernel Finset Transform MeasureTheory
open scoped ArithmeticFunction.Omega
variable {n p : ℕ} {t : ℝ}
theorem odd_arrivals_all (hn : 2 ≤ n) (hc : ¬ n.Prime) (ho : ¬ 2 ∣ n) (ht : 0 < t) :
    decay (score n) t * V (x t) * (1 - x t / 2) *
      (score n + score n * Real.exp (-(1+t)*(score n/2))) ≤ (n : ℝ) * arrivals n t := by
  rw [arrivals_eq (by omega : 0 < n) ht, mul_assoc _ (1 - x t / 2)]
  have hdcy : 0 < decay (score n) t := Real.exp_pos _
  have hf : 0 < 1-x t/2 := by unfold x; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hz := oddZ_pos ht
  have hs := score_nonneg n
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le_inv ht) hdcy.le)
    (mul_le_mul_of_nonneg_left (add_le_add_right (bonus_all hn hc ho ht) _) hf.le)
    (by positivity) (by positivity)

/-- The composite estimate holds at 0.78, strictly below the crossing. -/
theorem composite_all (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    w 0.78 n < incoming E n := by
  have hs := score_ge_two hn hc
  have hs' : 0 < score n := by linarith
  have hn' : 0 < n := by omega
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have hi := (arrivals_integral hn hc).scale (n : ℝ)
  have he : (n : ℝ) * w 0.78 n = 1 / (Real.log n + 0.78) := by
    unfold w
    field_simp
  apply lt_of_mul_lt_mul_left _ hn''.le
  rw [he]
  by_cases hd : 2 ∣ n
  · have hr : (1:ℝ) ≤ n.factorization 2 := by
      exact_mod_cast Nat.prime_two.factorization_pos_of_dvd hn'.ne' hd
    have hrs : (n.factorization 2 : ℝ) ≤ score n := by
      have h₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn'.ne'⟩
      have h := single_le_sum (f := fun p => (n.factorization p : ℝ) * rate p)
        (s := n.primeFactors) (fun p hp => mul_nonneg (by positivity)
          (rate_pos (Nat.mem_primeFactors.mp hp).1).le) h₂
      simpa [score, rate] using h
    have hden : score n - 0.31 * (n.factorization 2 : ℝ) + 0.78 ≤ Real.log n + 0.78 := by
      rw [score_formula hn'.ne']
      nlinarith only [mul_nonneg (show 0 ≤ (n.factorization 2 : ℝ) by positivity)
        (show 0 ≤ Real.log 2 - 0.69 by linarith [Real.log_two_gt_d9])]
    exact (one_div_le_one_div_of_le (by linarith) hden).trans_lt
      ((Transform.even hs hr hrs).trans_le
        ((even_integral hs' _).le hi (fun _ ht => even_arrivals hn' hd ht)))
  · rw [← score_odd hn'.ne' hd]
    exact (Transform.odd hs).trans_le
      ((odd_integral hs').le hi (fun _ ht => odd_arrivals_all hn hc hd ht))

end Farhi.Jumps.Jensen
end

/- Visits -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

def pair (p i : ℕ) := chain 1 ⁻¹' {p} ∩ chain 2 ⁻¹' {p*i}

theorem meas_pair (p i : ℕ) : MeasurableSet (pair p i) :=
  ((meas_chain 1) (measurableSet_singleton _)).inter ((meas_chain 2) (measurableSet_singleton _))

theorem prime_law (hp : p.Prime) : law.real (chain 1 ⁻¹' {p}) = r p := by
  rw [r,← edge_cost Nat.one_pos hp]
  apply measureReal_congr
  filter_upwards [good_ae] with ω h
  apply propext
  change chain 1 ω = p ↔ ω ∈ edge 1 p
  rw [occurs h Nat.one_pos hp]
  simp [chain]

theorem pair_law (hp : p.Prime) (hi : i.Prime) : law.real (pair p i) = cost Z p i := by
  rw [← edge_cost hp.pos hi]
  apply measureReal_congr
  filter_upwards [good_ae] with ω h
  apply propext
  change ω ∈ pair p i ↔ ω ∈ edge p i
  rw [occurs h hp.pos hi,cardFactors_apply_prime hp]
  rfl

theorem entrance (hn : 2 ≤ n) :
    law.real (chain (Ω n) ⁻¹' {n}) = ∑ p ∈ n.primeFactors, cost Z (n/p) p := by
  have hn' : 0 < n := by omega
  have hk : 0 < Ω n := cardFactors_pos_iff_one_lt.mpr hn
  let A := fun p => chain (Ω n-1) ⁻¹' {n/p} ∩ chain (Ω n) ⁻¹' {n}
  have ha (p : ℕ) (_ : p ∈ n.primeFactors) : MeasurableSet (A p) :=
    ((meas_chain _) (measurableSet_singleton _)).inter ((meas_chain _) (measurableSet_singleton _))
  have hu : chain (Ω n) ⁻¹' {n} = ⋃ p ∈ n.primeFactors, A p := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun p _ => inter_subset_right)
    intro ω hw
    change chain (Ω n) ω = n at hw
    let a := chain (Ω n-1) ω
    let b := pick a ω
    have hb : b.Prime := (selected a ω).1
    have he : a*b = n := by
      change chain (Ω n-1+1) ω = n
      rwa [Nat.sub_add_cancel hk]
    have hd : b ∣ n := he ▸ dvd_mul_left _ _
    refine mem_iUnion₂.mpr ⟨b,Nat.mem_primeFactors.mpr ⟨hb,hd,hn'.ne'⟩,?_,hw⟩
    change a = n / b
    exact Nat.eq_of_mul_eq_mul_right hb.pos (he.trans (Nat.div_mul_cancel hd).symm)
  have hd : (n.primeFactors : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hne
    obtain ⟨hi',hdi,_⟩ := Nat.mem_primeFactors.mp hi
    obtain ⟨_,hdj,_⟩ := Nat.mem_primeFactors.mp hj
    apply disjoint_left.mpr
    intro ω hx hy
    have he : n/i = n/j := (show chain (Ω n-1) ω = n/i from hx.1).symm.trans hy.1
    apply hne
    apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hn' hdi) hi'.pos)
    rw [Nat.div_mul_cancel hdi,he,Nat.div_mul_cancel hdj]
  rw [hu,measureReal_biUnion_finset hd ha]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp',hdp,_⟩ := Nat.mem_primeFactors.mp hp
  have hv := Nat.div_pos (Nat.le_of_dvd hn' hdp) hp'.pos
  have he := cardFactors_mul hv.ne' hp'.ne_zero
  rw [Nat.div_mul_cancel hdp,cardFactors_apply_prime hp'] at he
  rw [← edge_cost hv hp']
  apply measureReal_congr
  filter_upwards [good_ae] with ω h
  apply propext
  change ω ∈ A p ↔ ω ∈ edge (n/p) p
  rw [occurs h hv hp',Nat.div_mul_cancel hdp,← he,show Ω (n/p) = Ω n-1 by omega]
  rfl

theorem composite_visit (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    w 0.78 n < law.real (chain (Ω n) ⁻¹' {n}) := by
  rw [entrance hn,← incoming_eq hn hc]
  exact Jensen.composite_all n hn hc
end Farhi.Jumps
end

/- Swap -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

abbrev Space := Sample × ℝ
abbrev prob := law.prod unif
def frac (p : ℕ) :=
  (w threshold p - r p + cost Z p 2)/(cost Z p 2 + cost Z 2 p)

theorem bracket (hp : p.Prime) (h : 2 < p) :
    -cost Z p 2 < w threshold p - r p ∧ w threshold p - r p < cost Z 2 p := by
  have a := lo_strict threshold_spec.nonneg threshold_spec.high.le p hp h
  have b := hi_strict threshold_spec.low.le p hp h
  rw [Nat.mul_comm 2 p,E_mul hp.two_le Nat.prime_two] at a
  rw [E_mul le_rfl hp] at b
  exact ⟨a,b⟩

theorem frac_unit (hp : p.Prime) (h : 2 < p) : frac p ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := bracket hp h
  have hd : 0 < cost Z p 2 + cost Z 2 p := by linarith
  exact ⟨div_pos (by linarith) hd,(div_lt_one hd).mpr (by linarith)⟩

def outcome (a b : ℕ) (u : ℝ) :=
  if a = 2 then (if u < frac b then b else 2)
  else if b = 2 then (if u < frac a then a else 2)
  else a

def second (ω : Sample) := pick (chain 1 ω) ω
def first (x : Space) := outcome (chain 1 x.1) (second x.1) x.2

def reordered : ℕ → Space → ℕ
  | 0, _ => 1
  | 1, x => first x
  | k+2, x => chain (k+2) x.1

theorem first_old (ω : Sample) : Nat.Prime (chain 1 ω) := by
  simpa [chain] using (selected 1 ω).1

theorem second_old (ω : Sample) : Nat.Prime (second ω) := (selected _ ω).1

theorem possibilities (a b : ℕ) (u : ℝ) : outcome a b u = a ∨ outcome a b u = b := by
  unfold outcome
  split_ifs <;> omega

theorem first_prime (x : Space) : Nat.Prime (first x) := by
  unfold first
  rcases possibilities (chain 1 x.1) (second x.1) x.2 with h|h
  · rw [h]; exact first_old _
  · rw [h]; exact second_old _

theorem saturated (x : Space) : reordered 0 x = 1 ∧
    ∀ k, ∃ p : ℕ, p.Prime ∧ reordered (k+1) x = reordered k x * p := by
  refine ⟨rfl,?_⟩
  rintro (_|_|k)
  · exact ⟨_,first_prime x,(one_mul _).symm⟩
  · change ∃ p : ℕ, p.Prime ∧ chain 1 x.1 * second x.1 = first x * p
    unfold first
    rcases possibilities (chain 1 x.1) (second x.1) x.2 with h|h
    · rw [h]; exact ⟨_,second_old _,rfl⟩
    · rw [h]; exact ⟨_,first_old _,mul_comm _ _⟩
  · exact ⟨_,(selected _ x.1).1,rfl⟩

theorem meas_first : Measurable first := by
  have hm : Measurable (fun z : (ℕ × ℕ) × ℝ => outcome z.1.1 z.1.2 z.2) := by
    apply measurable_from_prod_countable_right
    intro z
    change Measurable (outcome z.1 z.2)
    unfold outcome
    by_cases ha : z.1 = 2
    · simp only [if_pos ha]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · simp only [if_neg ha]
      by_cases hb : z.2 = 2
      · simp only [if_pos hb]
        exact Measurable.ite measurableSet_Iio measurable_const measurable_const
      · simp only [if_neg hb]; exact measurable_const
  have hs : Measurable second := meas_dependent meas_pick (meas_chain 1)
  have hh : Measurable (fun x : Space => ((chain 1 x.1,second x.1), x.2)) :=
    (((meas_chain 1).prodMk hs).comp measurable_fst).prodMk measurable_snd
  exact hm.comp hh

theorem meas_reordered : ∀ k, Measurable (reordered k)
  | 0 => measurable_const
  | 1 => meas_first
  | k+2 => (meas_chain (k+2)).comp measurable_fst
end Farhi.Jumps
end

/- OddPrime -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

theorem pair_event : ω ∈ pair p i ↔ chain 1 ω = p ∧ second ω = i := by
  change chain 1 ω = p ∧ chain 1 ω * second ω = p*i ↔ _
  by_cases h : chain 1 ω = p
  · have hp := (first_old ω).pos
    rw [h] at hp
    simp [h,hp.ne']
  · simp [h]

theorem pair_sum (hp : p.Prime) (ht : 2 < p) :
    law.real (pair p 2 ∪ pair 2 p) = cost Z p 2 + cost Z 2 p := by
  have hd : Disjoint (pair p 2) (pair 2 p) := by
    apply disjoint_left.mpr
    intro ω hx hy
    exact ht.ne ((pair_event.mp hy).1.symm.trans (pair_event.mp hx).1)
  rw [measureReal_union hd (meas_pair _ _),pair_law hp Nat.prime_two,pair_law Nat.prime_two hp]

theorem toss (hp : p.Prime) (ht : 2 < p) :
    unif.real (Iio (frac p)) = frac p := by
  obtain ⟨ha,hb⟩ := frac_unit hp ht
  have h : Iio (frac p) ∩ Ioo (0:ℝ) 1 = Ioo 0 (frac p) := by
    ext x; simp [mem_Iio,mem_Ioo]; grind
  rw [Measure.real,unif,Measure.restrict_apply measurableSet_Iio,h,volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal ha.le]

theorem choose_odd (ht : 2 < p) (a b : ℕ) (u : ℝ) :
    outcome a b u = p ↔ (a = p ∧ ¬ (a = p ∧ b = 2)) ∨
      (((a = p ∧ b = 2) ∨ (a = 2 ∧ b = p)) ∧ u < frac p) := by
  unfold outcome
  split_ifs <;> grind

theorem first_odd (hp : p.Prime) (ht : 2 < p) :
    prob.real (first ⁻¹' {p}) = w threshold p := by
  let A := chain 1 ⁻¹' {p} \ pair p 2
  let B := pair p 2 ∪ pair 2 p
  have hh : first ⁻¹' {p} = (A ×ˢ (univ : Set ℝ)) ∪ (B ×ˢ Iio (frac p)) := by
    ext ⟨ω,u⟩
    simp only [A,B,mem_preimage,mem_singleton_iff,first,choose_odd ht,mem_union,mem_prod,
      mem_diff,pair_event,mem_univ,and_true,mem_Iio]
  have hd : Disjoint (A ×ˢ (univ : Set ℝ)) (B ×ˢ Iio (frac p)) := by
    apply disjoint_left.mpr
    rintro ⟨ω,u⟩ ⟨⟨ha,hb⟩,_⟩ ⟨hc,_⟩
    rcases hc with hc|hc
    · exact hb hc
    · exact ht.ne ((pair_event.mp hc).1.symm.trans ha)
  have hm : MeasurableSet (B ×ˢ Iio (frac p)) :=
    ((meas_pair _ _).union (meas_pair _ _)).prod measurableSet_Iio
  have hsub : pair p 2 ⊆ chain 1 ⁻¹' {p} := inter_subset_left
  have hne : cost Z p 2 + cost Z 2 p ≠ 0 := by
    obtain ⟨a,b⟩ := bracket hp ht
    linarith
  unfold prob
  rw [hh,measureReal_union hd hm,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,
    mul_one,measureReal_diff hsub (meas_pair _ _),prime_law hp,pair_law hp Nat.prime_two,
    pair_sum hp ht,toss hp ht,frac,mul_div_cancel₀ _ hne]
  ring
end Farhi.Jumps
end

/- Normalize -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

theorem first_law (p : ℕ) (hp : p.Prime) :
    prob.real (reordered 1 ⁻¹' {p}) = w threshold p := by
  rcases hp.two_le.eq_or_lt with e|e
  · subst p
    let A := fun q : primes => first ⁻¹' {q.val}
    have hdis : Pairwise (Function.onFun Disjoint A) := by
      intro i j hne
      exact disjoint_left.mpr fun x hx hy => hne (Subtype.ext ((show first x = i.val from hx).symm.trans hy))
    have hu : (⋃ p, A p) = univ := eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨⟨first x,first_prime x⟩,rfl⟩
    have hs : ∑' p, prob (A p) = 1 := by
      rw [← measure_iUnion hdis (fun p => meas_first (measurableSet_singleton _)),hu,measure_univ]
    have hh := ENNReal.hasSum_toReal (hs ▸ (by simp : (1:ℝ≥0∞) ≠ ∞) :
      ∑' p, prob (A p) ≠ ∞)
    let two : primes := ⟨2,Nat.prime_two⟩
    have hl := ENNReal.tsum_toReal_eq (fun q => measure_ne_top prob (A q))
    rw [hs,ENNReal.toReal_one,hh.summable.tsum_eq_add_tsum_ite two] at hl
    have hr := threshold_spec.eq
    unfold piSum F at hr
    rw [(prime_summable threshold_spec.nonneg).tsum_eq_add_tsum_ite two] at hr
    have he : (∑' q : primes, if q = two then (0:ℝ) else (prob (A q)).toReal) =
        ∑' q : primes, if q = two then (0:ℝ) else w threshold q.val := by
      apply tsum_congr
      intro q
      split
      · rfl
      next h =>
        have hq : q.val.Prime := q.property
        exact first_odd hq (lt_of_le_of_ne hq.two_le fun he => h (Subtype.ext he.symm))
    rw [he] at hl
    exact add_right_cancel (hl.symm.trans hr.symm)
  · exact first_odd hp e

theorem unchanged (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    prob.real {x | ∃ k, reordered k x = n} = law.real (chain (Ω n) ⁻¹' {n}) := by
  have hk : 2 ≤ Ω n := by
    have ha : 0 < Ω n := cardFactors_pos_iff_one_lt.mpr hn
    have hb : Ω n ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hc
    omega
  have he : {x | ∃ k, reordered k x = n} = (chain (Ω n) ⁻¹' {n}) ×ˢ (univ : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨(_|_|k),h⟩
      · change 1 = n at h; omega
      · exact (hc ((show first x = n from h) ▸ first_prime x)).elim
      · change chain (k+2) x.1 = n at h
        have ha := rank (k+2) x.1
        rw [h] at ha
        rw [ha]
        exact ⟨h,mem_univ _⟩
    · rintro ⟨ha,_⟩
      refine ⟨Ω n,?_⟩
      obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm] at hk'
      rw [hk'] at ha ⊢
      exact ha
  rw [he,measureReal_prod_prod,probReal_univ,mul_one]
end Farhi.Jumps
end

/- Proposition -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

theorem cost_pos {m p : ℕ} (hm : 0 < m) (hp : p.Prime) : 0 < cost Z m p := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < density Z m p t := by
    have hz : 0 < Z t := by
      rw [Z_eq ht]
      apply div_pos _ (oddZ_pos ht)
      have hx := one_sub_q_pos Nat.prime_two ht.le
      rwa [q_two] at hx
    have hr := rate_pos hp
    have hq := q_pos hp t
    have hd := one_sub_q_pos hp ht.le
    unfold Kernel.density Kernel.mass
    positivity
  have he : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi 0))] density Z m p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae he (density_integrable hm hp)).mpr
  have hi : Set.Ioi (0:ℝ) ⊆ Function.support (density Z m p) ∩ Set.Ioi 0 :=
    fun t ht => ⟨(hpos t ht).ne',ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hi)

theorem positive_pairs (p i : ℕ) (hp : p.Prime) (hi : i.Prime) :
    0 < prob.real (reordered 1 ⁻¹' {p} ∩ reordered 2 ⁻¹' {p*i}) := by
  suffices ∃ S : Set ℝ, 0 < unif.real S ∧ ∀ u ∈ S, outcome p i u = p by
    obtain ⟨S,hs,hs'⟩ := this
    have hsub : pair p i ×ˢ S ⊆ reordered 1 ⁻¹' {p} ∩ reordered 2 ⁻¹' {p*i} := by
      rintro ⟨ω,u⟩ ⟨hω,hu⟩
      refine ⟨?_,hω.2⟩
      change outcome (chain 1 ω) (second ω) u = p
      rw [(pair_event.mp hω).1,(pair_event.mp hω).2]
      exact hs' u hu
    apply lt_of_lt_of_le _ (measureReal_mono hsub)
    rw [measureReal_prod_prod,pair_law hp hi]
    exact mul_pos (cost_pos hp.pos hi) hs
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    rcases hi.two_le.eq_or_lt with e|e
    · subst i; exact ⟨univ,by simp,fun _ _ => by simp [outcome]⟩
    · refine ⟨(Iio (frac i))ᶜ,?_,fun u hu => ?_⟩
      · rw [measureReal_compl measurableSet_Iio,probReal_univ,toss hi e]
        exact sub_pos.mpr (frac_unit hi e).2
      · simp [outcome,show ¬ u < frac i from hu]
  · refine ⟨Iio (frac p),by rw [toss hp h]; exact (frac_unit hp h).1,fun u hu => ?_⟩
    simp [outcome,h.ne',show u < frac p from hu]

/-- Proposition 4 for the process read from independent uniforms and the extra toss. -/
theorem proposition4 :
    (∀ k, Measurable (reordered k)) ∧
    (∀ x, reordered 0 x = 1 ∧ ∀ k, ∃ p : ℕ, p.Prime ∧ reordered (k+1) x = reordered k x * p) ∧
    (∀ p : ℕ, p.Prime → prob.real (reordered 1 ⁻¹' {p}) = w threshold p) ∧
    (∀ n : ℕ, 2 ≤ n → ¬n.Prime → w 0.78 n < prob.real {x | ∃ k, reordered k x = n}) ∧
    (∀ p i : ℕ, p.Prime → i.Prime → 0 < prob.real (reordered 1 ⁻¹' {p} ∩ reordered 2 ⁻¹' {p*i})) := by
  refine ⟨meas_reordered,saturated,first_law,fun n hn hc => ?_,positive_pairs⟩
  rw [unchanged hn hc]
  exact composite_visit hn hc
end Farhi.Jumps
end

/- Count -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}

theorem exponent_max (hp : p.Prime) (ht : 0 < t) (he : ω ∈ after n t) :
    IsGreatest {j : ℕ | ω p ≤ q p t ^ j} (n.factorization p) := by
  refine ⟨(he p hp).2,?_⟩
  intro j hj
  by_contra! h
  have hq : q p t ≤ 1 := by linarith [q_half hp ht.le]
  exact (he p hp).1.not_ge (le_trans hj (pow_le_pow_of_le_one (q_pos hp t).le hq h))

def atLeast (t : ℝ) (p j : ℕ) := {ω : Sample | ω p ∈ Ioc 0 (cutoff p j t)}

theorem atLeast_meas (t : ℝ) (p j : ℕ) : MeasurableSet (atLeast t p j) :=
  measurableSet_Ioc.preimage (measurable_pi_apply p)

theorem atLeast_mass (hp : p.Prime) (ht : 0 ≤ t) (j : ℕ) :
    law (atLeast t p j) = ENNReal.ofReal (cutoff p j t) := by
  have hs : Ioc 0 (cutoff p j t) ⊆ Ioo (0:ℝ) 1 :=
    fun _ hx => ⟨hx.1,hx.2.trans_lt ((band hp ht j).2.1.trans_le (band hp ht j).2.2)⟩
  rw [atLeast,coordinate _ _ measurableSet_Ioc,unif,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hs,Real.volume_Ioc,sub_zero]

theorem total_jump_mass (hp : p.Prime) (j : ℕ) :
    law (atLeast 0 p j) = ENNReal.ofReal ((1 / (p:ℝ))^(j+1)) := by
  rw [atLeast_mass hp le_rfl]
  simp [cutoff,q]

theorem one_prime (hp : p.Prime) (ht : 0 < t) :
    (∫⁻ ω, ∑' j, (atLeast t p j).indicator (1 : Sample → ℝ≥0∞) ω ∂law) =
      ENNReal.ofReal (q p t / (1-q p t)) := by
  have hq := q_pos hp t
  have h1 : q p t < 1 := by linarith [q_half hp ht.le]
  have hg := (hasSum_geometric_of_lt_one hq.le h1).mul_right (q p t)
  rw [lintegral_tsum (f := fun j => (atLeast t p j).indicator (1 : Sample → ℝ≥0∞)) (fun j => (measurable_const.indicator (atLeast_meas t p j)).aemeasurable)]
  simp_rw [lintegral_indicator_one (atLeast_meas _ _ _),atLeast_mass hp ht.le,cutoff,pow_succ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg.summable,
    hg.tsum_eq,mul_comm,div_eq_mul_inv]

theorem finite_expectation (ht : 0 < t) :
    Summable (fun p : primes => q p t / (1-q p t)) := by
  have hs : Summable (fun p : ℕ => (p:ℝ)^(-(1+t))) := Real.summable_nat_rpow.mpr (by linarith)
  have htop : Tendsto (fun p : primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  apply ((hs.mul_left 2).subtype primes).of_norm_bounded_eventually
  filter_upwards [htop.eventually (eventually_gt_atTop 2)] with p h
  have hp : p.val.Prime := p.property
  have hq := q_pos hp t
  have hs' := one_sub_q_pos hp ht.le
  change ‖q p t / (1-q p t)‖ ≤ 2 * (p.val:ℝ)^(-(1+t))
  rw [Real.norm_eq_abs,abs_of_pos (div_pos hq hs'),← q_odd hp h.ne',div_le_iff₀ hs']
  nlinarith [q_half hp ht.le]

def count (t : ℝ) (ω : Sample) :=
  ∑' p : primes, ∑' j, (atLeast t p j).indicator (1 : Sample → ℝ≥0∞) ω

theorem expected_count (ht : 0 < t) :
    (∫⁻ ω, count t ω ∂law) = ENNReal.ofReal (∑' p : primes, q p t / (1-q p t)) := by
  have hm (p : primes) : Measurable (fun ω => ∑' j,
      (atLeast t p j).indicator (1 : Sample → ℝ≥0∞) ω) :=
    Measurable.ennreal_tsum fun j => measurable_const.indicator (atLeast_meas _ _ _)
  unfold count
  rw [lintegral_tsum (fun p => (hm p).aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg (fun p => div_nonneg (q_pos p.property _).le
      (one_sub_q_pos p.property ht.le).le) (finite_expectation ht)]
  exact tsum_congr fun p => one_prime p.property ht
end Farhi.Jumps
end

/- Trajectory -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

def jump (ω : Sample) (k : ℕ) := time (chain k ω) ω (pick (chain k ω) ω)

theorem prior (h : Good ω) (k : ℕ) :
    0 < jump ω k ∧ ω ∈ before (chain k ω) (jump ω k) :=
  edge_before h (selected _ ω).1 (active h k)

theorem post (h : Good ω) (k : ℕ) : ω ∈ after (chain (k+1) ω) (jump ω k) :=
  edge_after h (chain_pos k ω) (selected _ ω).1 (active h k)

theorem ordered_jumps (h : Good ω) : StrictAnti (jump ω) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  let p := pick (chain (k+1) ω) ω
  have hp := (selected (chain (k+1) ω) ω).1
  apply (decays_j hp ((chain (k+1) ω).factorization p)).lt_iff_gt.mp
  exact ((post h k) p hp).1.trans_eq (cutoff_eq hp _ (h.unit p).1).symm

theorem times_finite (h : Good ω) (ht : 0 < t) (hp : p.Prime) :
    {s : ℝ | t ≤ s ∧ ∃ j, s = clock p j (ω p)}.Finite := by
  have hu := (h.unit p).1
  have hq : q p t < 1 := by linarith [q_half hp ht.le]
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos hp t).le hq
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hu))
  refine ((finite_Iio M).image (fun j => clock p j (ω p))).subset ?_
  rintro _ ⟨hs,j,rfl⟩
  refine ⟨j,?_,rfl⟩
  change j < M
  by_contra! hj
  have he := ((decays_j hp j).antitone hs)
  rw [cutoff_eq hp _ hu] at he
  exact he.not_gt (hM (j+1) (by omega))

theorem tends_zero (h : Good ω) (ht : 0 < t) : ∃ k, jump ω k < t := by
  by_contra! hn
  let S := fun p => {s : ℝ | t ≤ s ∧ ∃ j, s = clock p j (ω p)}
  have hf : (⋃ p ∈ {i | ω ∈ early (t/2) i}, S p).Finite :=
    (h.finite _ (half_pos ht)).biUnion (fun p hp => times_finite h ht hp.1)
  apply (Set.infinite_univ (α := ℕ))
  apply Set.Finite.of_finite_image _ (ordered_jumps h).injective.injOn
  apply hf.subset
  rintro _ ⟨k,_,rfl⟩
  let p := pick (chain k ω) ω
  have hp : p.Prime := (selected _ ω).1
  have hx := cutoff_eq hp ((chain k ω).factorization p) (h.unit p).1
  have hl := (prior h k).1
  have hb : q p (jump ω k) ≤ 1 := by linarith [q_half hp hl.le]
  have he : ω p < q p (t/2) := by
    refine lt_of_le_of_lt ?_ (decays hp ((half_lt_self ht).trans_le (hn k)))
    refine hx.ge.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one (q_pos hp (jump ω k)).le hb
      (Nat.succ_le_succ (Nat.zero_le ((chain k ω).factorization p)))
  exact mem_iUnion₂.mpr ⟨p,⟨hp,(h.unit p).1,he⟩,hn k,(chain k ω).factorization p,rfl⟩

theorem state_at (h : Good ω) (ht : 0 < t) :
    ∃ k, ω ∈ after (chain k ω) t := by
  have he := tends_zero h ht
  let k := Nat.find he
  have hl : jump ω k < t := Nat.find_spec he
  refine ⟨k,?_⟩
  intro p hp
  have hp' : Nat.Prime p := hp
  refine ⟨((decays_j hp' _) hl).trans_le ((prior h k).2 p hp).1,?_⟩
  cases hk : k with
  | zero => simpa [chain] using (h.unit p).2.le
  | succ i =>
    have hi : i < Nat.find he := by change i < k; omega
    have hle : t ≤ jump ω i := le_of_not_gt (Nat.find_min he hi)
    exact ((post h i) p hp).2.trans
      (pow_le_pow_left₀ (q_pos hp' _).le ((decays hp').antitone hle) _)
end Farhi.Jumps
end

/- Product -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Farhi.Jumps
open Farhi.Kernel
variable {p n i m : ℕ} {t u : ℝ} {ω : Sample}
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open Classical

def exponent (ω : Sample) (t : ℝ) (p : ℕ) :=
  sSup {j : ℕ | ω p ≤ q p t ^ j}

def supportAt (ω : Sample) (t : ℝ) := {p : ℕ | p.Prime ∧ exponent ω t p ≠ 0}

/-- The product N(t) of §2. The value on samples of infinite support is immaterial. -/
def N (ω : Sample) (t : ℝ) :=
  if h : (supportAt ω t).Finite then ∏ p ∈ h.toFinset, p ^ exponent ω t p else 0

theorem exponents (ht : 0 < t) (he : ω ∈ after n t) (hp : p.Prime) :
    exponent ω t p = n.factorization p := (exponent_max hp ht he).csSup_eq

theorem support_eq (ht : 0 < t) (he : ω ∈ after n t) :
    supportAt ω t = (n.primeFactors : Set ℕ) := by
  ext p
  by_cases hp : p.Prime
  · simp [supportAt,hp,exponents ht he hp,← Nat.support_factorization]
  · simp [supportAt,hp,Nat.mem_primeFactors]

theorem product_eq (ht : 0 < t) (hn : 0 < n) (he : ω ∈ after n t) : N ω t = n := by
  have h : (supportAt ω t).Finite := by rw [support_eq ht he]; exact Finset.finite_toSet _
  have hs : h.toFinset = n.primeFactors := by ext; simp [support_eq ht he]
  have heq := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod,Nat.support_factorization] at heq
  rw [N,dif_pos h,hs,← heq]
  conv_lhs => rw [heq]
  exact Finset.prod_congr rfl fun p hp => by rw [exponents ht he (Nat.mem_primeFactors.mp hp).1]

theorem process (h : Good ω) :
    (∀ t : ℝ, 0 < t → (supportAt ω t).Finite ∧ ω ∈ after (N ω t) t ∧
      ∃ k, N ω t = chain k ω) ∧
    (∀ k, N ω (jump ω k) = chain (k+1) ω) ∧
    (∀ t, jump ω 0 < t → N ω t = 1) := by
  refine ⟨fun t ht => ?_,fun k => product_eq (prior h k).1 (chain_pos _ _) (post h k),?_⟩
  · obtain ⟨k,hk⟩ := state_at h ht
    rw [support_eq ht hk,product_eq ht (chain_pos _ _) hk]
    exact ⟨Finset.finite_toSet _,hk,k,rfl⟩
  · intro t ht
    apply product_eq ((prior h 0).1.trans ht) Nat.one_pos
    intro i hi
    refine ⟨((decays_j (show Nat.Prime i from hi) _) ht).trans_le
      ((prior h 0).2 i hi).1,?_⟩
    simpa using (h.unit i).2.le

theorem product_law (ht : 0 < t) (hn : 0 < n) :
    law {ω | N ω t = n} = ENNReal.ofReal (mass Z n t) := by
  rw [← state_mass_after hn ht.le]
  apply measure_congr
  filter_upwards [good_ae] with ω h
  apply propext
  change N ω t = n ↔ ω ∈ after n t
  exact ⟨fun e => e ▸ ((process h).1 t ht).2.1,product_eq ht hn⟩
end Farhi.Jumps
end

/- Argument -/
noncomputable section
open MeasureTheory Finset
namespace Farhi.Jumps.Argument
open Filter Topology

def legal (m n : ℕ) := ∃ p : ℕ, p.Prime ∧ n = m*p
open Farhi.Interval

def hits (C : ℕ → Space → ℕ) (n : ℕ) := {x | ∃ k, C k x = n}
structure Model (C : ℕ → Space → ℕ) (t : ℝ) : Prop where
  meas : ∀ k, Measurable (C k)
  sat : ∀ x, C 0 x = 1 ∧ ∀ k, legal (C k x) (C (k+1) x)
  prime : ∀ p : ℕ, p.Prime → prob.real (C 1 ⁻¹' {p}) = w t p
  comp : ∀ n, 2 ≤ n → ¬Nat.Prime n → w t n < prob.real (hits C n)

variable {C : ℕ → Space → ℕ} {t h : ℝ}
theorem divisibility (m : Model C t) (x : Space) (i j : ℕ) (hij : i ≤ j) : C i x ∣ C j x := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    obtain ⟨p,_,he⟩ := (m.sat x).2 j
    exact ih.trans ⟨p,he⟩

theorem root_prime (m : Model C t) (x : Space) : Nat.Prime (C 1 x) := by
  obtain ⟨p,hp,he⟩ := (m.sat x).2 0
  change Nat.Prime (C (0+1) x)
  rw [he,(m.sat x).1,one_mul]
  exact hp

theorem root_divides (m : Model C t) (n : ℕ) (hn : 2 ≤ n) (x : Space) (hx : x ∈ hits C n) :
    C 1 x ∣ n := by
  obtain ⟨k,rfl⟩ := hx
  refine divisibility m x 1 k ?_
  by_contra! hlt
  rw [show k = 0 by omega,(m.sat x).1] at hn
  omega

theorem cut (m : Model C t) (hh : 0 ≤ h) (ht : h ≤ t)
    (S : Finset ℕ) (ha : Primitive ↑S) :
    ∑ n ∈ S, ratio t h n * prob.real (hits C n) ≤ piSum h := by
  let Q := (down S).filter Nat.Prime
  have hq : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  let E := fun n p => hits C n ∩ (C 1 ⁻¹' {p})
  have hme (n p : ℕ) : MeasurableSet (E n p) := by
    have he : hits C n = ⋃ k, C k ⁻¹' {n} := by ext; simp [hits]
    unfold E
    rw [he]
    exact (MeasurableSet.iUnion fun k => m.meas k (measurableSet_singleton _)).inter
      (m.meas 1 (measurableSet_singleton _))
  have hpart (n : ℕ) (hn : n ∈ S) :
      prob.real (hits C n) = ∑ p ∈ Q, prob.real (E n p) := by
    have hd : (Q : Set ℕ).PairwiseDisjoint (E n) := by
      intro p _ q _ hne
      exact Set.disjoint_left.mpr fun x hx hy => hne ((show C 1 x = p from hx.2).symm.trans hy.2)
    have hu : hits C n = ⋃ p ∈ Q, E n p := by
      refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
      intro x hx
      have hp := root_prime m x
      have hv := root_divides m n (ha.1 n hn) x hx
      have hle := Nat.le_of_dvd (by have := ha.1 n hn; omega : 0 < n) hv
      have hmem : C 1 x ∈ Q := mem_filter.mpr
        ⟨mem_down.mpr ⟨hp.two_le,n,hn,hle,hv⟩,hp⟩
      exact Set.mem_iUnion₂.mpr ⟨_,hmem,hx,rfl⟩
    rw [hu]
    exact measureReal_biUnion_finset hd (fun p _ => hme n p)
  have hcol (p : ℕ) (hp : p ∈ Q) : ∑ n ∈ S, prob.real (E n p) ≤ w t p := by
    have hd : (S : Set ℕ).PairwiseDisjoint (fun n => E n p) := by
      intro i hi j hj hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨k,hk⟩ := hx.1
      obtain ⟨l,hl⟩ := hy.1
      rcases le_total k l with hkl|hlk
      · exact hne (ha.2 i hi j hj (by rw [← hk,← hl]; exact divisibility m x k l hkl))
      · exact hne (ha.2 j hj i hi (by rw [← hl,← hk]; exact divisibility m x l k hlk)).symm
    rw [← m.prime p (hq p hp), ← measureReal_biUnion_finset hd (fun n _ => hme n p)]
    exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ Q, ratio t h p * prob.real (E n p) := by
      refine sum_le_sum fun n hn => ?_
      rw [hpart n hn,mul_sum]
      refine sum_le_sum fun p hp => ?_
      rcases (E n p).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have hd := root_divides m n (ha.1 n hn) x hx.1
      rw [show C 1 x = p from hx.2] at hd
      have hpos := ha.1 n hn
      exact mul_le_mul_of_nonneg_right (ratio_decreases hh ht p n (hq p hp).two_le
        (Nat.le_of_dvd (by omega : 0 < n) hd)) measureReal_nonneg
    _ ≤ ∑ p ∈ Q, w h p := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum, ← rescale hh (hh.trans ht) (hq p hp).two_le]
      exact mul_le_mul_of_nonneg_left (hcol p hp) (ratio_positive hh (hh.trans ht) (hq p hp).two_le).le
    _ ≤ _ := prime_finite_le hh hq

theorem upper_at_or_below (m : Model C t)
    (hh : 0 ≤ h) (ht : h ≤ t) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A ≤ piSum h ∧
    (F h A = piSum h ↔ A = primes) := by
  have ht0 := hh.trans ht
  let V := fun n => ratio t h n * prob.real (hits C n)
  have hvlt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w h n < V n := by
    intro n hn hp
    rw [← rescale hh ht0 hn]
    exact mul_lt_mul_of_pos_left (m.comp n hn hp) (ratio_positive hh ht0 hn)
  have hv : ∀ n, 2 ≤ n → w h n ≤ V n := by
    intro n hn
    by_cases hp : n.Prime
    · have hx : C 1 ⁻¹' {n} ⊆ hits C n := fun x hx => ⟨1,hx⟩
      have hy := (m.prime n hp).symm.trans_le (measureReal_mono hx)
      rw [← rescale hh ht0 hn]
      exact mul_le_mul_of_nonneg_left hy (ratio_positive hh ht0 hn).le
    exact (hvlt n hn hp).le
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ piSum h :=
    fun S hS => cut m hh ht S (primitive_subset ha hS)
  obtain ⟨hs, hm⟩ := finite_to_infinite ha
    (fun n hn => (w_pos hh hn).le.trans (hv n hn)) hb
  have hle : (fun n : A => w h n.val) ≤ (fun n => V n.val) :=
    fun n => hv n (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le (fun n : A => (w_pos hh (ha.1 _ n.property)).le) hle
  refine ⟨hw, (hw.tsum_le_tsum hle hs).trans hm, ?_, fun h => by rw [h]; rfl⟩
  intro heq
  have hsub : A ⊆ primes := by
    intro n hn
    by_contra hp
    have hlt := hw.tsum_lt_tsum (i := ⟨n, hn⟩) hle (hvlt n (ha.1 n hn) hp) hs
    exact (hlt.trans_le hm).ne heq
  exact by_contra fun hne => (proper_primes hsub hne hh).ne heq

theorem upper_above (m : Model C t)
    (ht : 0 ≤ t) (hr : piSum t = 1) (hh : t < h) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A < 1 := by
  obtain ⟨hs, hu, _⟩ := upper_at_or_below m ht le_rfl ha
  rw [hr] at hu
  have he : (fun n : A => w h n.val) ≤ (fun n => w t n.val) :=
    fun n => w_anti ht hh.le (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le
    (fun n : A => (w_pos (ht.trans hh.le) (ha.1 _ n.property)).le) he
  refine ⟨hw, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha'⟩
  · simp [F]
  exact (hw.tsum_lt_tsum (i := ⟨a, ha'⟩) he (w_strictAnti ht hh (ha.1 a ha')) hs).trans_le hu

theorem sharp_of_chain (m : Model C t) (ht : 0 ≤ t) (hc : piSum t = 1) (hh : 0 ≤ h)
    (lower : ∀ M : ℝ, (∀ A, Primitive A → (Summable (fun n : A => w h n.val)) ∧ F h A ≤ M) → 1 ≤ M) :
    Sharp t h := by
  unfold Sharp
  rcases le_or_gt h t with hle | hgt
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_at_or_below m hh hle ha
    have hp := prime_strict.antitoneOn hh ht hle
    rw [hc] at hp
    rw [max_eq_left hp]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.1
    · exact fun _ hub => hub (show piSum h ∈ values h from ⟨primes, primes_primitive, rfl⟩)
    · intro A ha
      simp only [hle, true_and, (hu A ha).2.2]
    · constructor
      · rintro ⟨A, ha, hlt⟩
        exact False.elim ((hu A ha).2.1.not_gt hlt)
      · exact fun hlt => False.elim (hle.not_gt hlt)
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_above m ht hc hgt ha
    have hp := prime_strict ht hh hgt
    rw [hc] at hp
    rw [max_eq_right hp.le]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.le
    · intro M hub
      exact lower M (fun A ha => ⟨(hu A ha).1, hub ⟨A, ha, rfl⟩⟩)
    · intro A ha
      simp only [(hu A ha).2.ne, not_le.mpr hgt, false_and]
    · refine ⟨fun _ => hgt, fun _ => ?_⟩
      by_contra hn
      exact hp.not_ge (lower (piSum h) (fun A ha =>
        ⟨(hu A ha).1, le_of_not_gt fun hlt => hn ⟨A, ha, hlt⟩⟩))


theorem from_jumps : Model reordered threshold := by
  obtain ⟨hm,hs,hp,hc,_⟩ := proposition4
  exact ⟨hm,hs,hp,fun n hn hnp =>
    (w_anti (by norm_num) threshold_spec.low.le hn).trans_lt (hc n hn hnp)⟩

theorem theorem1 (hh : 0 ≤ h) : Sharp threshold h :=
  sharp_of_chain from_jumps threshold_spec.nonneg threshold_spec.eq hh (fun _ => lower_one hh)

/-- The paper invokes convergence of the shifted layers for the reverse inequality. -/
theorem theorem1_via_layer_limit (hh : 0 ≤ h)
    (hl : Tendsto (fun k => F h (layer k)) atTop (𝓝 1)) : Sharp threshold h := by
  apply sharp_of_chain from_jumps threshold_spec.nonneg threshold_spec.eq hh
  intro M hM
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (hM _ (layer_primitive hk)).2
end Farhi.Jumps.Argument
end

#print axioms Farhi.Jumps.independent
#print axioms Farhi.Jumps.coordinate
#print axioms Farhi.Jumps.inside
#print axioms Farhi.Jumps.meas_put
#print axioms Farhi.Jumps.resample
#print axioms Farhi.Jumps.split
#print axioms Farhi.Jumps.decays
#print axioms Farhi.Jumps.decays_j
#print axioms Farhi.Jumps.clock_eq
#print axioms Farhi.Jumps.cutoff_eq
#print axioms Farhi.Jumps.clock_pos
#print axioms Farhi.Jumps.cutoff_range
#print axioms Farhi.Jumps.cutoff_deriv
#print axioms Farhi.Jumps.band
#print axioms Farhi.Jumps.early_measure
#print axioms Farhi.Jumps.finite_early
#print axioms Farhi.Jumps.locally_finite
#print axioms Farhi.Jumps.infinitely_many
#print axioms Farhi.Jumps.no_tie
#print axioms Farhi.Jumps.box_measure
#print axioms Farhi.Jumps.geom_product
#print axioms Farhi.Jumps.finite_box
#print axioms Farhi.Jumps.meas_before
#print axioms Farhi.Jumps.state_mass
#print axioms Farhi.Jumps.state_mass_after
#print axioms Farhi.Jumps.meas_edge
#print axioms Farhi.Jumps.rest_independent
#print axioms Farhi.Jumps.rest_mass
#print axioms Farhi.Jumps.edge_clock
#print axioms Farhi.Jumps.jump_density
#print axioms Farhi.Jumps.edge_cost
#print axioms Farhi.Jumps.good_ae
#print axioms Farhi.Jumps.attained
#print axioms Farhi.Jumps.next_exists
#print axioms Farhi.Jumps.edge_before
#print axioms Farhi.Jumps.edge_after
#print axioms Farhi.Jumps.unique_edge
#print axioms Farhi.Jumps.ordered
#print axioms Farhi.Jumps.available
#print axioms Farhi.Jumps.selected
#print axioms Farhi.Jumps.meas_pick
#print axioms Farhi.Jumps.meas_dependent
#print axioms Farhi.Jumps.meas_chain
#print axioms Farhi.Jumps.chain_pos
#print axioms Farhi.Jumps.rank
#print axioms Farhi.Jumps.active
#print axioms Farhi.Jumps.same_rank
#print axioms Farhi.Jumps.occurs
#print axioms Farhi.Jumps.Jensen.multiplicity
#print axioms Farhi.Jumps.Jensen.average
#print axioms Farhi.Jumps.Jensen.bonus_all
#print axioms Farhi.Jumps.Jensen.odd_arrivals_all
#print axioms Farhi.Jumps.Jensen.composite_all
#print axioms Farhi.Jumps.meas_pair
#print axioms Farhi.Jumps.prime_law
#print axioms Farhi.Jumps.pair_law
#print axioms Farhi.Jumps.entrance
#print axioms Farhi.Jumps.composite_visit
#print axioms Farhi.Jumps.bracket
#print axioms Farhi.Jumps.frac_unit
#print axioms Farhi.Jumps.first_old
#print axioms Farhi.Jumps.second_old
#print axioms Farhi.Jumps.possibilities
#print axioms Farhi.Jumps.first_prime
#print axioms Farhi.Jumps.saturated
#print axioms Farhi.Jumps.meas_first
#print axioms Farhi.Jumps.meas_reordered
#print axioms Farhi.Jumps.pair_event
#print axioms Farhi.Jumps.pair_sum
#print axioms Farhi.Jumps.toss
#print axioms Farhi.Jumps.choose_odd
#print axioms Farhi.Jumps.first_odd
#print axioms Farhi.Jumps.first_law
#print axioms Farhi.Jumps.unchanged
#print axioms Farhi.Jumps.cost_pos
#print axioms Farhi.Jumps.positive_pairs
#print axioms Farhi.Jumps.proposition4
#print axioms Farhi.Jumps.exponent_max
#print axioms Farhi.Jumps.atLeast_meas
#print axioms Farhi.Jumps.atLeast_mass
#print axioms Farhi.Jumps.total_jump_mass
#print axioms Farhi.Jumps.one_prime
#print axioms Farhi.Jumps.finite_expectation
#print axioms Farhi.Jumps.expected_count
#print axioms Farhi.Jumps.prior
#print axioms Farhi.Jumps.post
#print axioms Farhi.Jumps.ordered_jumps
#print axioms Farhi.Jumps.times_finite
#print axioms Farhi.Jumps.tends_zero
#print axioms Farhi.Jumps.state_at
#print axioms Farhi.Jumps.exponents
#print axioms Farhi.Jumps.support_eq
#print axioms Farhi.Jumps.product_eq
#print axioms Farhi.Jumps.process
#print axioms Farhi.Jumps.product_law
#print axioms Farhi.Jumps.Argument.divisibility
#print axioms Farhi.Jumps.Argument.root_prime
#print axioms Farhi.Jumps.Argument.root_divides
#print axioms Farhi.Jumps.Argument.cut
#print axioms Farhi.Jumps.Argument.upper_at_or_below
#print axioms Farhi.Jumps.Argument.upper_above
#print axioms Farhi.Jumps.Argument.sharp_of_chain
#print axioms Farhi.Jumps.Argument.from_jumps
#print axioms Farhi.Jumps.Argument.theorem1
#print axioms Farhi.Jumps.Argument.theorem1_via_layer_limit
