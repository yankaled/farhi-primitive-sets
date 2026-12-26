import Paper.Mass

/-! §4: differentiate at points of simultaneous differentiability. Each arrival
has a distinct source outside the antichain, separately for each prime. -/
noncomputable section
open Finset MeasureTheory Filter Topology
namespace Farhi.Paper
variable {T : Law} {P D S : Finset ℕ} {t δ : ℝ}

def exit (T : Law) (P : Finset ℕ) (n : ℕ) (t : ℝ) :=
  mass T P n t * ∑ p ∈ P, rate T p (n.factorization p) t / cell T p (n.factorization p) t

theorem edge_sum (h : Laws T δ) (ht : t ∈ Set.Ioc 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    exit T P n t = ∑ p ∈ P, edge T P n p t := by
  rw [exit, mul_sum]
  refine sum_congr rfl fun p hP => ?_
  have hn := (h.strict _ (hp _ hP) (n.factorization p) _ ht).ne'
  unfold mass edge
  rw [← mul_prod_erase _ _ hP]
  field_simp

theorem edge_nn (h : Laws T δ) (ht : t ∈ Set.Ioo 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (n p : ℕ) (hP : p ∈ P) :
    0 ≤ edge T P n p t := by
  apply mul_nonneg (prod_nonneg fun i hi =>
    (h.strict _ (hp _ (mem_of_mem_erase hi)) _ _ ⟨ht.1,ht.2.le⟩).le)
  unfold rate
  rw [neg_nonneg, ← derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 ht.2)]
  exact (h.anti p (hp p hP) _).derivWithin_nonpos

def net (T : Law) (P : Finset ℕ) (n p : ℕ) (t : ℝ) :=
  edge T P n p t - if p ∈ n.primeFactors then edge T P (n / p) p t else 0

theorem mass_balance (h : Laws T δ) (ht : t ∈ Set.Ioo 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : ∀ p ∈ P, ∀ j, DifferentiableAt ℝ (T p j) t)
    (n : ℕ) (hn : 0 < n) :
    HasDerivAt (mass T P n) (∑ p ∈ P, net T P n p t) t := by
  let d := fun p => deriv (T p (n.factorization p)) t - deriv (T p (n.factorization p+1)) t
  have hc : ∀ p ∈ P, HasDerivAt (cell T p (n.factorization p)) (d p) t :=
    fun p hP => (hd p hP _).hasDerivAt.sub (hd p hP _).hasDerivAt
  convert HasDerivAt.fun_finset_prod hc using 1
  refine sum_congr rfl fun p hP => ?_
  have pp := hp p hP
  simp only [smul_eq_mul, net, edge, d, rate]
  split
  · next hpf =>
    have hdvd := (Nat.mem_primeFactors.mp hpf).2.1
    have eq1 : n.factorization p = (n / p).factorization p + 1 := by
      have hpos := Nat.div_pos (Nat.le_of_dvd hn hdvd) pp.pos
      calc
        _ = ((n / p) * p).factorization p := by rw [Nat.div_mul_cancel hdvd]
        _ = _ := by simp [Nat.factorization_mul hpos.ne' pp.ne_zero, pp.factorization_self]
    have eq2 : (∏ r ∈ P.erase p, cell T r ((n / p).factorization r) t) =
        ∏ r ∈ P.erase p, cell T r (n.factorization r) t := by
      refine prod_congr rfl fun r hr => ?_
      simp [Nat.factorization_div hdvd, pp.factorization, Finsupp.single_eq_of_ne (mem_erase.mp hr).1]
    rw [eq2, eq1]
    ring
  · next hpf =>
    have hz : n.factorization p = 0 := by
      simpa [← Nat.support_factorization] using hpf
    have he : T p 0 =ᶠ[𝓝 t] (fun _ => 1) :=
      by
        filter_upwards [Ioc_mem_nhds ht.1 ht.2] with y hy
        exact h.one p pp y hy
    rw [hz, he.deriv_eq, deriv_const]
    ring

/-- The two elementary divisor properties used by the cancellation proof. -/
structure Boundary (S D : Finset ℕ) : Prop where
  pos : ∀ n ∈ D, 0 < n
  sub : S ⊆ D
  parent : ∀ n ∈ D, ∀ p ∈ n.primeFactors, n / p ∈ D \ S

theorem direction (b : Boundary S D) (p : ℕ)
    (hn : ∀ m, 0 ≤ edge T P m p t) :
    ∑ n ∈ S, edge T P n p t ≤ ∑ n ∈ D, net T P n p t := by
  let F := D.filter (fun n => p ∈ n.primeFactors)
  have hsub : F.image (fun n => n / p) ⊆ D \ S := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact b.parent n (mem_filter.mp hn).1 p (mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n / p) F := by
    intro i hi j hj hij
    have hi' := (Nat.mem_primeFactors.mp (mem_filter.mp hi).2).2.1
    have hj' := (Nat.mem_primeFactors.mp (mem_filter.mp hj).2).2.1
    simpa only [Nat.div_mul_cancel hi', Nat.div_mul_cancel hj'] using
      congrArg (fun z => z * p) hij
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun m => edge T P m p t) hsub
    (fun m _ _ => hn m)
  rw [sum_image hinj, sum_sdiff_eq_sub b.sub] at hle
  unfold net
  rw [sum_sub_distrib, ← sum_filter]
  exact le_sub_comm.mp hle

theorem exit_cut (h : Laws T δ) (ht : t ∈ Set.Ioo 0 δ)
    (hp : ∀ p ∈ P, Nat.Prime p) (b : Boundary S D)
    (hd : ∀ p ∈ P, ∀ j, DifferentiableAt ℝ (T p j) t) :
    ∑ n ∈ S, exit T P n t ≤ deriv (total T P D) t := by
  have ht' : t ∈ Set.Ioc 0 δ := ⟨ht.1,ht.2.le⟩
  have he : HasDerivAt (total T P D) (∑ n ∈ D, ∑ p ∈ P, net T P n p t) t :=
    HasDerivAt.fun_sum (fun n hn => mass_balance h ht hp hd n (b.pos n hn))
  simp_rw [he.deriv, edge_sum h ht' hp]
  rw [sum_comm (s := S), sum_comm (s := D)]
  exact sum_le_sum fun p hP => direction b p (fun n => edge_nn h ht hp n p hP)
end Farhi.Paper
