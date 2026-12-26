import PrimeCrossing

/- The two-sided asymptotic in §3, retaining exactly the reference used there.
   The upper estimate used in the unconditional theorem is in StabilityTail. -/
noncomputable section
open Filter Topology Real
namespace Farhi.AppendixB

def ratio (p q : primes) : ℝ :=
  if p.val ≤ q.val then w 0 (p.val*q.val) / w 0 p.val else 0

theorem ratio_sum (p : primes) :
    HasSum (ratio p) (logp p * (∑' q, rest (logp p) (logp p) q) + 1/(2*(p.val:ℝ))) := by
  classical
  have hp := primes_primitive.1 p p.property
  have hp' : (0:ℝ) < p.val := by exact_mod_cast show 0 < p.val by omega
  have hl : 0 < logp p := Farhi.log_pos hp
  have he : ratio p = fun q : primes =>
      logp p * rest (logp p) (logp p) q + if q = p then 1/(2*(p.val:ℝ)) else 0 := by
    funext q
    have hq := primes_primitive.1 q q.property
    have hq' : (0:ℝ) < q.val := by exact_mod_cast show 0 < q.val by omega
    have hh := Farhi.log_pos hq
    have hg : logp p < logp q ↔ p.val < q.val := by
      unfold logp
      rw [Real.log_lt_log_iff hp' hq', Nat.cast_lt]
    unfold ratio rest
    rcases lt_trichotomy p.val q.val with h|h|h
    · have hn : q ≠ p := fun e => h.ne (congrArg Subtype.val e.symm)
      rw [if_pos h.le, if_pos (hg.mpr h), if_neg hn, add_zero]
      unfold logp w
      unfold logp at hl
      rw [Nat.cast_mul, Real.log_mul hp'.ne' hq'.ne', add_zero, add_zero]
      field_simp
      ring
    · have he : q = p := Subtype.ext h.symm
      subst q
      rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, mul_zero, zero_add]
      unfold w
      rw [Nat.cast_mul, Real.log_mul hp'.ne' hp'.ne', add_zero, add_zero]
      field_simp
      ring
    · have hn : q ≠ p := fun e => h.ne (congrArg Subtype.val e)
      rw [if_neg h.not_ge, if_neg (mt hg.mp h.not_gt), if_neg hn, mul_zero, add_zero]
  rw [he]
  exact ((sum_rest _ hl).hasSum.mul_left _).add (hasSum_ite_eq p _)

theorem ratio_error (hr : reciprocalEstimate) (p : primes) (ht : log 286 ≤ logp p) :
    |(∑' q, ratio p q) - 1/(2*(p.val:ℝ)) - log 2| ≤ 5/(12*(logp p)^2) := by
  have hl : 0 < logp p := Farhi.log_pos (primes_primitive.1 p p.property)
  have h := after_cut hr hl ht hl
  rw [Farhi.AppendixB.split _ hl, add_sub_cancel_left, mainTerm,
    div_self hl.ne', one_add_one_eq_two] at h
  rw [(ratio_sum p).tsum_eq, add_sub_cancel_right]
  have hd := mul_le_mul_of_nonneg_left h hl.le
  rw [← abs_of_pos hl, ← abs_mul] at hd
  rw [abs_of_pos hl, mul_sub, mul_div_cancel₀ _ hl.ne'] at hd
  apply hd.trans_eq
  field_simp
  ring

theorem ratio_limit (hr : reciprocalEstimate) :
    Tendsto (fun p : primes => ∑' q, ratio p q) cofinite (𝓝 (log 2)) := by
  have hp : Tendsto (fun p : primes => (p.val:ℝ)) cofinite atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  have hl : Tendsto logp cofinite atTop := tendsto_log_atTop.comp hp
  have hd : Tendsto (fun p : primes => 1/(2*(p.val:ℝ))) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp.const_mul_atTop (by norm_num))
  have hb : Tendsto (fun p : primes => 5/(12*(logp p)^2)) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (n:=2) (by decide)).comp hl).const_mul_atTop (by norm_num))
  have he : Tendsto (fun p : primes => (∑' q, ratio p q) - 1/(2*(p.val:ℝ)) - log 2) cofinite (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hl.eventually (eventually_ge_atTop (log 286))] with p h
    rw [Real.norm_eq_abs]
    exact ratio_error hr p h
  simpa only [sub_add_cancel, zero_add, add_zero] using ((he.add_const (log 2)).add hd)
end Farhi.AppendixB
end

#check Farhi.AppendixB.ratio_limit
#print axioms Farhi.AppendixB.ratio_sum
#print axioms Farhi.AppendixB.ratio_error
#print axioms Farhi.AppendixB.ratio_limit
