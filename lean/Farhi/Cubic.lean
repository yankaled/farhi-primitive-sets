import Farhi.ExponentialTails
import Farhi.ArbitraryBounds

/-!
# A cubic bound on the logarithmic cutoff for negative shifts

Write `u = C + 20` and use speed `c = 2u` up to the exponent
`k = ⌈3u⌉`. The largest speed plus one increment is less than `7u²`.
Its square is therefore below `u log n` when `log n ≥ 49 u³`.
After the cap, the contribution `k log 2` is at least `2u`.
-/

noncomputable section
namespace Farhi
namespace FixedShift
open Transform

variable {C c L l a : ℝ} {k e : ℕ}

theorem speed_mono (hc : 0 < c) (e k : ℕ) : speed c k e ≤ c * (k : ℝ) :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right e k) hc.le

theorem speed_succ (he : e < k) (c : ℝ) : speed c k (e+1) = speed c k e + c := by
  unfold speed
  rw [min_eq_left (show e+1 ≤ k from he), min_eq_left he.le, Nat.cast_add, Nat.cast_one]
  ring

theorem speed_range (hC : 0 ≤ C) (hc : c = 2*(C+20))
    (hk : (k : ℝ) < 3*(C+20) + 1) (ha : 0 ≤ a) (ha' : a ≤ c * (k : ℝ))
    (hbig : 49*(C+20)^3 ≤ L) :
    (a + c)^2 < (C+20)*L ∧ 4*(a+c) ≤ L ∧ a^2 < (C+20)*(L-C) := by
  have hu : 0 < C + 20 := by linarith
  have hc' : 0 < c := by linarith
  have hm : a+c < 7*(C+20)^2 := by
    have hh := mul_lt_mul_of_pos_left hk hc'
    rw [hc] at hh ha' ⊢
    nlinarith [sq_nonneg C]
  have hsq := pow_lt_pow_left₀ hm (by positivity) (by decide : (2:ℕ) ≠ 0)
  have hcube := mul_le_mul_of_nonneg_left hbig hu.le
  have h1 : (a + c)^2 < (C+20)*L := by linarith only [hsq, hcube]
  have h2 : 4*(a+c) ≤ L := by
    have h3 := mul_nonneg (show 0 ≤ (C+20)^2 by positivity) hC
    linarith only [hbig, hm, h3, sq_nonneg (C+20)]
  have h3 : a^2 < (C+20)*(L-C) := by
    rw [hc] at h1
    nlinarith [mul_nonneg ha hu.le]
  exact ⟨h1, h2, h3⟩

theorem early_value (hC : 0 ≤ C) (hc : c = 2*(C+20)) (he : e < k)
    (hk : (k : ℝ) < 3*(C+20) + 1)
    (hl : l = L - (e : ℝ) * Real.log 2) (hbig : 49*(C+20)^3 ≤ L) :
    1 / (L-C) < value c k e l := by
  have hc' : 0 < c := by linarith
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : Real.log 2 ≤ c := by linarith [Real.log_two_lt_d9]
  have hL : l ≤ L := by rw [hl]; exact sub_le_self _ (by positivity)
  have hs : L ≤ l + speed c k e := by
    unfold speed
    rw [min_eq_left he.le, hl]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (e : ℝ))]
  have ha := speed_nonneg hc' k e
  obtain ⟨h1,h2,_⟩ := speed_range hC hc hk ha (speed_mono hc' e k) hbig
  unfold value
  rw [speed_succ he c, ← add_assoc]
  exact early_bound hC hc ha rfl hL h1 h2 hs

theorem late_value (hC : 0 ≤ C) (hc : c = 2*(C+20))
    (hk₁ : 3*(C+20) ≤ (k : ℝ)) (hk₂ : (k : ℝ) < 3*(C+20) + 1) (he : k ≤ e)
    (hl : l = L - (e : ℝ) * Real.log 2) (hl' : 0 ≤ l)
    (hbig : 49*(C+20)^3 ≤ L) :
    1 / (L-C) < value c k e l := by
  have hc' : 0 < c := by linarith
  have hlog : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hke : (k : ℝ) ≤ e := by exact_mod_cast he
  have ha : C+20 ≤ c * (k : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ k) hc'.le]
  have hL : l + C + (C+20) + 5 ≤ L := by
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (e:ℝ))]
  have h3 := (speed_range hC hc hk₂ (by positivity : 0 ≤ c*(k:ℝ)) le_rfl hbig).2.2
  unfold value speed
  rw [min_eq_right he, min_eq_right (show k ≤ e+1 by omega)]
  exact late_bound hC ha hl' rfl hL h3

theorem score_pos (hc : 0 < c) (hk : 0 < k) (e : ℕ) (hl : l = L - (e : ℝ) * Real.log 2)
    (hl' : 0 ≤ l) (hL : 0 < L) : 0 < l + speed c k e := by
  by_cases he : e = 0
  · subst e
    simp [speed, hl, hL]
  exact add_pos_of_nonneg_of_pos hl' (speed_pos hc hk (by omega))

theorem visit_bound (hC : 0 ≤ C) (hc : c = 2*(C+20)) (hk : 0 < k)
    (hk₁ : 3*(C+20) ≤ (k : ℝ)) (hk₂ : (k : ℝ) < 3*(C+20) + 1) {n : ℕ}
    (hbig : 49*(C+20)^3 ≤ Real.log n) :
    w (-C) n < Tails.visit (survival c k) (rateDensity c k) n := by
  let e := Tails.v₂ n
  let l := Tails.ell n
  let L := Real.log n
  have hc' : 0 < c := by linarith
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hbig
  have hn : 2 ≤ n := by
    by_contra h
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [L] at hL
  have hn' : 0 < n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
  have hl : l = L - (e : ℝ) * Real.log 2 := rfl
  have hl' : 0 ≤ l := Tails.ell_nonneg hn'
  have h1 := score_pos hc' hk e hl hl' hL
  have h2 : 0 < l + speed c k (e+1) :=
    add_pos_of_nonneg_of_pos hl' (speed_pos hc' hk (by omega))
  have hv : 1 / (L-C) < value c k e l := by
    rcases lt_or_ge e k with he | he
    · exact early_value hC hc he hk₂ hl hbig
    exact late_value hC hc hk₁ hk₂ he hl hl' hbig
  have hi := value_integral c k e l h1 h2
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [show (n : ℝ) * w (-C) n = 1 / (L-C) by unfold w L; rw [← sub_eq_add_neg]; field_simp]
  exact hv.trans_le ((tails hc' hk).visit_lower hn hi)

end FixedShift

/-- A sufficient logarithmic threshold for a shift `-C`. -/
theorem cubic_certificate (C : ℝ) (hC : 0 ≤ C) :
    ∃ v : ℕ → ℝ, (∀ S : Finset ℕ, Primitive ↑S → ∑ n ∈ S, v n ≤ 1) ∧
    ∀ n : ℕ, 49*(C+20)^3 ≤ Real.log n → w (-C) n < v n := by
  let c := 2 * (C + 20)
  let k := ⌈3 * (C + 20)⌉₊
  have hc : 0 < c := by unfold c; positivity
  have hk₁ : 3*(C+20) ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) < 3*(C+20) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  exact ⟨_, (FixedShift.tails hc hk).visit_cut,
    fun n h => FixedShift.visit_bound hC rfl hk hk₁ hk₂ h⟩

end Farhi
