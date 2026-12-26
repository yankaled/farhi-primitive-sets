import Mathlib.NumberTheory.Chebyshev
import Farhi.Stability

/- LogCount -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped ArithmeticFunction.vonMangoldt
namespace Farhi.Jumps.Tail
variable {p q n d : ℕ} {s x y : ℝ}

theorem count_div (hd : 0 < d) (n : ℕ) :
    ((Ioc 0 n).filter (fun m => d ∣ m)).card = n/d := by
  have he : (Ioc 0 n).filter (fun m => d ∣ m) = (Ioc 0 (n/d)).image (fun m => d*m) := by
    ext m
    simp only [mem_filter,mem_Ioc,mem_image,Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hm,hu⟩,k,rfl⟩
      exact ⟨k,⟨Nat.pos_of_mul_pos_left hm,by rwa [mul_comm]⟩,rfl⟩
    · rintro ⟨k,⟨hk,hu⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk,by rwa [mul_comm]⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Ioc,Nat.sub_zero]

theorem count_log (n : ℕ) :
    ∑ m ∈ Ioc 0 n, log m = ∑ d ∈ Ioc 0 n, (↑(n/d):ℝ) * Λ d := by
  calc
    _ = ∑ m ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ m then Λ d else 0 := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hm,hu⟩ := mem_Ioc.mp hm
      rw [← sum_filter,← ArithmeticFunction.vonMangoldt_sum]
      suffices m.divisors = (Ioc 0 n).filter (fun d => d ∣ m) by rw [this]
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans hu⟩,h.1⟩,
        fun h => ⟨h.2,hm.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter,sum_const,count_div (mem_Ioc.mp hd).1,nsmul_eq_mul]

theorem log_lower (n : ℕ) : (n:ℝ)*(log n-1) ≤ ∑ m ∈ Ioc 0 n, log m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega : 0 ≤ n)]
    rcases n.eq_zero_or_pos with h|h
    · subst n; norm_num
    have hp : (0:ℝ) < n := by exact_mod_cast h
    have hu := log_le_sub_one_of_pos (by positivity : 0 < ((↑(n+1:ℕ):ℝ)/n))
    rw [log_div (by positivity) hp.ne',div_sub_one hp.ne',le_div_iff₀ hp] at hu
    push_cast at *
    linarith
end Farhi.Jumps.Tail
end

/- LogPrime -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped ArithmeticFunction.vonMangoldt
namespace Farhi.Jumps.Tail
variable {p q n d : ℕ} {s x y : ℝ}

def mass (n : ℕ) := ∑ d ∈ Ioc 0 n, Λ d / d

theorem mass_bounds (hn : 0 < n) :
    log n - 1 ≤ mass n ∧ mass n ≤ log n + 7 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu : ∑ m ∈ Ioc 0 n, log m ≤ (n:ℝ)*log n := by
    simpa only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] using
      (sum_le_sum (s := Ioc 0 n) (g := fun _ => log n) (f := fun m : ℕ => log m)
        fun m hm => Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hm).1)
          (by exact_mod_cast (mem_Ioc.mp hm).2))
  have hm := log_lower n
  rw [count_log] at hm hu
  have hc := Chebyshev.psi_le_const_mul_self hp.le
  rw [Chebyshev.psi,Nat.floor_natCast] at hc
  have hv : log 4 + 4 ≤ 7 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    refine hm.trans ?_
    rw [mass,mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mul_div_left_comm,mul_comm (Λ d)]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_comm (n:ℝ) 7]
    refine le_trans ?_ (add_le_add hu (hc.trans (mul_le_mul_of_nonneg_right hv hp.le)))
    rw [mass,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd' : 0 < d := (mem_Ioc.mp hd).1
    have hl : (n:ℝ)/d ≤ ↑(n/d)+1 := by
      rw [div_le_iff₀ (by exact_mod_cast hd'),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n hd').le
    rw [mul_div_left_comm]
    linarith only [mul_le_mul_of_nonneg_right hl (ArithmeticFunction.vonMangoldt_nonneg (n:=d))]

theorem interval (hp : 2 ≤ p) (hx : log p ≤ x) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ p ≤ q ∧ log q < x) :
    ∑ q ∈ S, log q / q ≤ x - log p + 10 := by
  let n := ⌊exp x⌋₊
  have hp' : (0:ℝ) < p := by exact_mod_cast show 0 < p by omega
  have hn : p ≤ n := (Nat.le_floor_iff (exp_pos x).le).mpr ((log_le_iff_le_exp hp').mp hx)
  have hsub : S ⊆ Ioc (p-1) n := by
    intro q hq
    obtain ⟨hpr,hp'',hx'⟩ := hS q hq
    exact mem_Ioc.mpr ⟨by omega,(Nat.le_floor_iff (exp_pos x).le).mpr
      ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hx'.le)⟩
  have hle : log n ≤ x := (log_le_iff_le_exp (by exact_mod_cast (show 0<n by omega))).mpr
    (Nat.floor_le (exp_pos x).le)
  have hlow : log p ≤ log (↑(p-1:ℕ)) + 2 := by
    have hpos : (0:ℝ) < ↑(p-1:ℕ) := by exact_mod_cast (show 0 < p-1 by omega)
    have h : (p:ℝ) ≤ ↑(p-1:ℕ) * 2 := by exact_mod_cast (show p ≤ (p-1)*2 by omega)
    have he := Real.log_le_log hp' h
    rw [log_mul hpos.ne' (by norm_num)] at he
    linarith [log_two_lt_d9]
  have he : mass (p-1) + ∑ d ∈ Ioc (p-1) n, Λ d / d = mass n :=
    sum_Ioc_consecutive (fun d => Λ d / d) (Nat.zero_le _) (by omega)
  calc
    _ = ∑ d ∈ S, Λ d / d := sum_congr rfl fun d hd => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hS d hd).1]
    _ ≤ ∑ d ∈ Ioc (p-1) n, Λ d / d := sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [he,hle,hlow,(mass_bounds (n:=p-1) (by omega)).1,
        (mass_bounds (n:=n) (by omega)).2]
end Farhi.Jumps.Tail
end

/- Summation -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped ArithmeticFunction.vonMangoldt
namespace Farhi.Jumps.Tail
variable {p q n d : ℕ} {s x y : ℝ}

def kernel (s x : ℝ) := s / (x*(s+x))
def density (s x : ℝ) := s*(s+2*x)/(x*(s+x))^2
def antideriv (s x : ℝ) := -log (1+s/x) - (x-s+10)*kernel s x

theorem deriv_kernel (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (fun t => -kernel s t) (density s x) x := by
  have h := hasDerivAt_id' x
  unfold kernel density
  convert ((hasDerivAt_const x s).div (h.mul (h.const_add s)) (show x*(s+x) ≠ 0 by positivity)).neg using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem deriv_full (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (antideriv s) ((x-s+10)*density s x) x := by
  have h := hasDerivAt_id' x
  have hl : HasDerivAt (fun t => -log (1+s/t)) (kernel s x) x := by
    convert ((((hasDerivAt_const x s).div h hx.ne').const_add 1).log (show 1+s/x ≠ 0 by positivity)).neg using 1
    simp only [Pi.div_apply,kernel]
    field_simp
    ring
  have hd : HasDerivAt (kernel s) (-density s x) x := by
    have hneg := (deriv_kernel hs hx).neg
    change HasDerivAt (- - kernel s) _ _ at hneg
    rwa [neg_neg] at hneg
  convert hl.sub (((h.sub_const s).add_const 10).mul hd) using 1
  ring

theorem kernel_limit (s : ℝ) :
    Tendsto (fun x => -kernel s x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s+x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  simpa only [kernel,neg_zero] using
    ((tendsto_const_nhds (x:=s)).div_atTop (tendsto_id.atTop_mul_atTop₀ h)).neg

theorem anti_limit (s : ℝ) : Tendsto (antideriv s) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s+x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have ha := (((tendsto_const_nhds (x:=s)).div_atTop (tendsto_id (α:=ℝ))).const_add 1).log
    (by norm_num : (1:ℝ)+0 ≠ 0)
  have hb := (((tendsto_const_nhds (x:=10-s)).div_atTop (tendsto_id (α:=ℝ))).const_add 1).mul
    ((tendsto_const_nhds (x:=s)).div_atTop h)
  have hc := ha.neg.sub hb
  simp only [add_zero,log_one,neg_zero,mul_zero,sub_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-s)] with x hx hu
  have hs : 0 < s+x := by linarith
  simp only [id_eq,antideriv,kernel]
  field_simp
  ring

theorem integral_full (hs : 0 < s) :
    IntegrableOn (fun x => (x-s+10)*density s x) (Set.Ioi s) ∧
    (∫ x in Set.Ioi s, (x-s+10)*density s x) = log 2 + 5/s := by
  have hi : IntegrableOn (fun x => (x-s+10)*density s x) (Set.Ioi s) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => deriv_full hs (hs.trans_le hx)) _ (anti_limit s)
    intro x hx
    have hv : s < x := hx
    have hp := hs.trans hv
    exact mul_nonneg (by linarith) (by unfold density; positivity)
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hx => deriv_full hs (hs.trans_le hx))
    hi (anti_limit s), antideriv, div_self hs.ne',one_add_one_eq_two,kernel]
  field_simp
  ring
end Farhi.Jumps.Tail
end

/- Reciprocal -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped ArithmeticFunction.vonMangoldt
namespace Farhi.Jumps.Tail
variable {p q n d : ℕ} {s x y : ℝ}

def part (s : ℝ) (q : ℕ) := (Set.Ioi (log q)).indicator (fun x => log q / q * density s x)

theorem part_int (hs : 0 < s) (hq : q.Prime) (hu : s ≤ log q) :
    IntegrableOn (part s q) (Set.Ioi s) ∧
    (∫ x in Set.Ioi s, part s q x) = s / (q * (s + log q)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have ht := hs.trans_le hu
  have hi : IntegrableOn (density s) (Set.Ioi (log q)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => deriv_kernel hs (ht.trans_le hx)) _ (kernel_limit s)
    intro x hx
    have hv := ht.trans (show log q < x from hx)
    unfold density; positivity
  have hh : IntegrableOn (fun x => log q / q * density s x) (Set.Ioi (log q)) := hi.const_mul _
  refine ⟨(hh.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
  unfold part
  rw [setIntegral_indicator measurableSet_Ioi,Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu),
    integral_const_mul,integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun _ hx => deriv_kernel hs (ht.trans_le hx)) hi (kernel_limit s),kernel]
  field_simp
  ring

theorem partial_summation (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ p ≤ q) :
    ∑ q ∈ S, log p / (q * (log p + log q)) ≤ log 2 + 5/log p := by
  have hs := Farhi.log_pos hp.two_le
  have hi (q : ℕ) (hq : q ∈ S) := part_int hs (hS q hq).1
    (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (hS q hq).2))
  have hj := fun q hq => (hi q hq).1
  calc
    _ = ∫ x in Set.Ioi (log p), ∑ q ∈ S, part (log p) q x := by
      rw [integral_finset_sum S hj]
      exact sum_congr rfl fun q hq => (hi q hq).2.symm
    _ ≤ ∫ x in Set.Ioi (log p), (x-log p+10)*density (log p) x := by
      refine setIntegral_mono_on (integrable_finset_sum S hj)
        (integral_full hs).1 measurableSet_Ioi ?_
      intro x hx
      have hx' : log p < x := hx
      have hx'' := hs.trans hx'
      let T := S.filter fun q : ℕ => log q < x
      have ht : ∀ q ∈ T, q.Prime ∧ p ≤ q ∧ log q < x := by
        intro q hq
        obtain ⟨hmem,hl⟩ := mem_filter.mp hq
        exact ⟨(hS q hmem).1,(hS q hmem).2,hl⟩
      have he : ∑ q ∈ S, part (log p) q x = (∑ q ∈ T, log q/q)*density (log p) x := by
        simp only [T,part,sum_mul,sum_filter,Set.indicator,Set.mem_Ioi,ite_mul,zero_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (interval hp.two_le hx'.le T ht) (by unfold density; positivity)
    _ = _ := (integral_full hs).2
end Farhi.Jumps.Tail
end

/- RoughTail -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped ArithmeticFunction.vonMangoldt
namespace Farhi.Jumps.Tail
variable {p q n d : ℕ} {s x y : ℝ}
theorem pairs : ∃ Y : ℕ, ∀ p ≥ Y, Nat.Prime p → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ p ≤ q) → ∀ t : ℝ, 0 ≤ t → t ≤ 0.90 →
      ∑ q ∈ S, (Kernel.E p (p*q) + (if p = q then 0 else Kernel.E q (q*p))) ≤
        (0.8 : ℝ) * w t p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1000)
  refine ⟨max 3 N, ?_⟩
  intro p hp hprime S hS t ht ht'
  have hp2 : 2 < p := by omega
  have hbp : 1000 ≤ Real.log p := by
    have h := hN.trans_le (show (N : ℝ) ≤ p by exact_mod_cast (by omega : N ≤ p))
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr h).le
  have hs := partial_summation hprime S hS
  have he : 5 / log p ≤ 0.005 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hu := hs.trans (show log 2 + 5/log p ≤ 0.75 by linarith [log_two_lt_d9])
  have hw := w_pos ht hprime.two_le
  calc
    _ ≤ ∑ q ∈ S, 1.005 * w t p * (Real.log p / (q * (Real.log p + Real.log q))) :=
      sum_le_sum fun q hq =>
        pair_le_weight hprime hp2 (hS q hq).1 (hS q hq).2 hbp ht ht'
    _ ≤ 1.005 * w t p * 0.75 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by linarith

end Farhi.Jumps.Tail
end

#print axioms Farhi.Jumps.Tail.count_div
#print axioms Farhi.Jumps.Tail.count_log
#print axioms Farhi.Jumps.Tail.log_lower
#print axioms Farhi.Jumps.Tail.mass_bounds
#print axioms Farhi.Jumps.Tail.interval
#print axioms Farhi.Jumps.Tail.deriv_kernel
#print axioms Farhi.Jumps.Tail.deriv_full
#print axioms Farhi.Jumps.Tail.kernel_limit
#print axioms Farhi.Jumps.Tail.anti_limit
#print axioms Farhi.Jumps.Tail.integral_full
#print axioms Farhi.Jumps.Tail.part_int
#print axioms Farhi.Jumps.Tail.partial_summation
#print axioms Farhi.Jumps.Tail.pairs
