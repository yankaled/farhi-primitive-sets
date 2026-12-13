import Farhi.Prime
import Farhi.Laplace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two Laplace transforms for the prime crossing

The prime sum and an elementary logarithm both have positive expansions.
Their integrals can be computed term by term, including the endpoint at zero.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Cross
open Transform

theorem integral_series {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {a : ι → ℝ}
    {g : ℝ → ℝ} {b : ℝ} (hf : ∀ i, Integral (f i) (a i))
    (hp : ∀ i t, 0 ≤ f i t) (hs : HasSum a b) (hb : 0 < b)
    (he : ∀ t, 0 < t → (∑' i, f i t) = g t) : Integral g b := by
  have ha (i : ι) : (∫ t in Set.Ioi (0 : ℝ), ‖f i t‖) = a i := by
    simp only [Real.norm_of_nonneg (hp i _), (hf i).eq]
  have hsum : Summable fun i => ∫ t in Set.Ioi (0 : ℝ), ‖f i t‖ :=
    hs.summable.congr fun i => (ha i).symm
  have hi := hasSum_integral_of_summable_integral_norm (F := f) (fun i => (hf i).ok) hsum
  have heq : (∫ t in Set.Ioi (0 : ℝ), g t) = b := by
    rw [← integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he)]
    have heq' : (fun i => ∫ t in Set.Ioi (0 : ℝ), f i t) = a := funext fun i => (hf i).eq
    rw [heq'] at hi
    exact hi.unique hs
  refine ⟨?_, heq⟩
  by_contra hn
  exact hb.ne' (heq.symm.trans (integral_undef hn))

theorem basic_int {s : ℝ} (hs : 0 < s) : Integral (decay s) (1 / s) := by
  simpa using (decay_integral hs 0)

def q (p : ℕ) (t : ℝ) := (p : ℝ) ^ (-(1+t))

theorem q_eq {p : ℕ} (hp : p.Prime) (t : ℝ) :
    q p t = (1 / (p : ℝ)) * decay (Real.log p) t := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [q, show -(1+t) = -t - 1 by ring, Real.rpow_sub_one h.ne',
    Real.rpow_def_of_pos h, decay, neg_mul, mul_neg]
  ring

theorem decay_add (a b t : ℝ) : decay (a+b) t = decay a t * decay b t := by
  rw [decay, decay, decay, ← Real.exp_add]
  congr 1
  ring

def primeSeries (t : ℝ) := ∑' p : primes, q p.val t

theorem prime_int {h : ℝ} (hh : 0 ≤ h) :
    Integral (fun t => decay h t * primeSeries t) (piSum h) := by
  have hp : 0 < piSum h :=
    (w_pos hh Nat.prime_two.two_le).trans_le
      ((prime_summable hh).le_tsum (⟨2, Nat.prime_two⟩ : primes)
        (fun p _ => (w_pos hh (Nat.Prime.two_le p.property)).le))
  refine integral_series (f := fun (p : primes) t => decay h t * q p.val t)
    ?_ ?_ (prime_summable hh).hasSum hp ?_
  · intro p
    have hp : p.val.Prime := p.property
    have hpos := add_pos_of_pos_of_nonneg (log_pos hp.two_le) hh
    refine ((basic_int hpos).scale (1 / (p.val : ℝ))).congr (fun t => ?_) ?_
    · dsimp only
      rw [q_eq hp, decay_add]
      ring
    · simp only [w, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro p t
    unfold decay q
    positivity
  · intro t _
    exact tsum_mul_left

def jTerm (h : ℝ) (k : ℕ) := 1 / (((k : ℝ)+1) * (h + 2*(k+1)))
def J (h : ℝ) := ∑' k, jTerm h k

theorem jTerm_sum {h : ℝ} (hh : 0 ≤ h) : Summable (jTerm h) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n => by unfold jTerm; positivity) ?_ hs
  intro k
  simp only [Function.comp_apply, Nat.cast_succ, jTerm]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show 0 ≤ (k : ℝ) by positivity]

theorem J_pos {h : ℝ} (hh : 0 ≤ h) : 0 < J h := by
  refine lt_of_lt_of_le ?_ ((jTerm_sum hh).le_tsum 0 fun n _ => ?_) <;>
    unfold jTerm <;> positivity

theorem x_pos (t : ℝ) : 0 < x t := Real.exp_pos _

theorem x_lt {t : ℝ} (ht : 0 < t) : x t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

theorem log_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun k : ℕ => q^(k+1) / ((k : ℝ)+1)) (-Real.log (1-q)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)

theorem J_int {h : ℝ} (hh : 0 ≤ h) :
    Integral (fun t => decay h t * -Real.log (1 - x t ^ 2)) (J h) := by
  refine integral_series (f := fun (k : ℕ) t => decay h t * ((x t ^ 2)^(k+1) / ((k : ℝ)+1)))
    ?_ ?_ (jTerm_sum hh).hasSum (J_pos hh) ?_
  · intro k
    have hk : 0 < h + 2*((k : ℝ)+1) := by positivity
    refine ((basic_int hk).scale (1 / ((k : ℝ)+1))).congr (fun t => ?_) ?_
    · rw [show h + 2*((k : ℝ)+1) = h + ((2 * (k+1) : ℕ) : ℝ) by push_cast; ring,
        decay_shift, pow_mul]
      ring
    · simp only [jTerm, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro k t
    unfold decay x
    positivity
  · intro t ht
    have hq : x t ^ 2 < 1 := pow_lt_one₀ (x_pos t).le (x_lt ht) (by decide)
    exact ((log_sum (sq_nonneg _) hq).mul_left (decay h t)).tsum_eq

end Farhi.Cross
