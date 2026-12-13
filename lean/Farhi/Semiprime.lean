import Farhi.PrimeLocal

/-!
# A uniform estimate for the two edges into a large semiprime

The normalizing factor is at most `exp t - 1`. This gives an elementary
Laplace bound with leading constant one, without an asymptotic expansion.
When the primes coincide the factorization exponent supplies the second
copy of the logarithm.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

variable {p q' : ℕ} {t s : ℝ}

theorem Z_le_exp_sub (ht : 0 < t) : Z t ≤ Real.exp t - 1 := by
  have hx : 0 < x t := Real.exp_pos _
  have hx1 : x t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxe : x t * Real.exp t = 1 := by rw [x, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : 0 ≤ 1 - x t / 2 := by linarith
  have hu : 1 / oddZ t ≤ 1 - (x t)^2 := (inv_le_U ht).trans
    (sub_le_self _ (by positivity))
  have h2 : 0 ≤ 1 - (x t)^2 := by nlinarith
  have hu' : Z t ≤ (1 - x t / 2) * (1 - (x t)^2) := by
    rw [Z_eq ht, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hu hhalf
  apply le_of_mul_le_mul_left _ hx
  rw [mul_sub, hxe, mul_one]
  calc
    _ ≤ x t * ((1 - x t / 2) * (1 - (x t)^2)) := mul_le_mul_of_nonneg_left hu' hx.le
    _ ≤ 1 / 2 * (1 - (x t)^2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 - x t)]) h2
    _ ≤ _ := by nlinarith [sq_nonneg (1 - x t)]

theorem rate_large (hp : p.Prime) (hp2 : 2 < p) (hb : 1000 ≤ Real.log p) (ht : 0 < t) :
    primeRate p t ≤ 1.001 * Real.log p := by
  have hx : x t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [(primeRate_bounds hp hp2 ht).2]

theorem scaled_density (hp : p.Prime) (hp2 : 2 < p) (hq2 : 2 < q') (t : ℝ) :
    (p : ℝ) * q' * density Z p q' t =
      decay (Real.log p + Real.log q') t * Z t *
        (((p.factorization q' : ℝ) + 1) * primeRate q' t) := by
  have hdecay : decay (Real.log p + Real.log q') t =
      decay (Real.log p) t * decay (Real.log q') t := by
    unfold decay
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass : mass Z p t = Z t * q p t := by rw [mass, score_prime hp, q]
  rw [density, hmass, hdecay, ← q_log hp2, ← q_log hq2,
    show rate q' = Real.log q' from if_neg (by omega)]
  unfold primeRate
  ring

def pairDensity (p q' : ℕ) (t : ℝ) :=
  density Z p q' t + if p = q' then 0 else density Z q' p t

def pairEdge (p q' : ℕ) := E p (p*q') + if p = q' then 0 else E q' (q'*p)

theorem pair_integral (hp : p.Prime) (hq : q'.Prime) : Integral (pairDensity p q') (pairEdge p q') := by
  have hf : Integral (density Z p q') (cost Z p q') :=
    ⟨density_integrable hp.pos hq, rfl⟩
  have hg : Integral (density Z q' p) (cost Z q' p) :=
    ⟨density_integrable hq.pos hp, rfl⟩
  rw [pairEdge, E_mul hp.two_le hq, E_mul hq.two_le hp]
  by_cases he : p = q'
  · refine hf.congr (fun t => ?_) ?_ <;> simp [pairDensity, he]
  refine (hf.add hg).congr (fun t => ?_) ?_ <;> simp [pairDensity, he]

theorem scaled_pair (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q') (t : ℝ) :
    (p : ℝ) * q' * pairDensity p q' t =
      decay (Real.log p + Real.log q') t * Z t * (primeRate p t + primeRate q' t) := by
  rw [pairDensity]
  by_cases he : p = q'
  · subst q'
    rw [if_pos rfl, add_zero, scaled_density hp hp2 hp2, hp.factorization_self, Nat.cast_one]
    ring
  have hval : p.factorization q' = 0 := by simp [hp.factorization, he]
  have hval' : q'.factorization p = 0 := by simp [hq.factorization, Ne.symm he]
  rw [if_neg he, mul_add, scaled_density hp hp2 hq2, mul_comm (p : ℝ) (q' : ℝ),
    scaled_density hq hq2 hp2, hval, hval', add_comm (Real.log q') (Real.log p)]
  simp only [Nat.cast_zero, zero_add, one_mul]
  ring

theorem pair_bound (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q')
    (hbp : 1000 ≤ Real.log p) (hbq : 1000 ≤ Real.log q') (ht : 0 < t) :
    (p : ℝ) * q' * pairDensity p q' t ≤
      1.001 * (Real.log p + Real.log q') *
        (decay (Real.log p + Real.log q' - 1) t - decay (Real.log p + Real.log q') t) := by
  have he (s : ℝ) : decay (s - 1) t - decay s t = decay s t * (Real.exp t - 1) := by
    rw [mul_sub, mul_one]
    unfold decay
    rw [← Real.exp_add, show -(s - 1) * t = -s * t + t by ring]
  rw [scaled_pair hp hp2 hq hq2, he, mul_comm (1.001 * _)]
  have hr : primeRate p t + primeRate q' t ≤ 1.001 * (Real.log p + Real.log q') := by
    rw [mul_add]
    exact add_le_add (rate_large hp hp2 hbp ht) (rate_large hq hq2 hbq ht)
  have hpos : 0 ≤ 1.001 * (Real.log p + Real.log q') := by linarith
  exact (mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.exp_pos _).le (Z_nonneg ht.le))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Z_le_exp_sub ht)
      (Real.exp_pos _).le) hpos)

theorem pair_majorant (hs : 2000 ≤ s) :
    Integral (fun t => 1.001 * s * (decay (s - 1) t - decay s t)) (1.001 / (s - 1)) := by
  have hd (u : ℝ) (hu : 0 < u) : Integral (decay u) (1/u) := by
    refine (decay_integral hu 0).congr (fun t => ?_) ?_ <;> simp
  have h : 0 < s - 1 := by linarith
  have h' : 0 < s := by linarith
  refine (((hd (s-1) h).sub (hd s h')).scale (1.001 * s)).congr (fun _ => rfl) ?_
  field_simp
  ring

theorem pair_edge_bound (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q')
    (hbp : 1000 ≤ Real.log p) (hbq : 1000 ≤ Real.log q') :
    (p : ℝ) * q' * pairEdge p q' ≤ 1.001 / (Real.log p + Real.log q' - 1) := by
  have h := (pair_integral hp hq).scale ((p : ℝ) * q')
  exact h.le (pair_majorant (by linarith)) (fun _ ht => pair_bound hp hp2 hq hq2 hbp hbq ht)

end Farhi.Kernel
