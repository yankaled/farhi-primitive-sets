import Farhi.CutoffIntegral
import Farhi.CutoffRows
import Farhi.Bernstein
import Farhi.GeneralFlow
import Farhi.TailResult

/-! The explicit upper bound in Appendix C.
`log 993 > 6.9` suffices for the same certificate as the round cutoff 1000. -/
noncomputable section
namespace Farhi
namespace Cutoff

theorem log_large {n : ℕ} (hn : 993 ≤ n) : 6.9 < Real.log n := by
  have h := log_ratio_ge (by norm_num : (0:ℝ) < 993) 1 10
  norm_num at h
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 993)
    (show (993:ℝ) ≤ n by exact_mod_cast hn)
  linarith only [h,hm,Real.log_two_gt_d9]

/-- The comparisons saturate at exponent ten. For larger exponents the same
integral works, while the target weight decreases. -/
theorem cutoff_strict {e : ℕ} {l : ℝ} (hl : 0 ≤ l) (ho : 6.9 < l + e * Real.log 2) :
    1 / (l + e * Real.log 2 - 0.01) < value (terms (c e) (c (e+1))) l / 1000000 := by
  let k := min e 10
  have hk : k ≤ 10 := min_le_right _ _
  have hkl : k ≤ e := min_le_left _ _
  have hs : 6.9 - 0.694*k ≤ l := by
    rcases le_total e 10 with he|he
    · rw [show k = e from min_eq_left he]
      linarith only [ho, mul_le_mul_of_nonneg_left
        (show Real.log 2 ≤ 0.694 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) e)]
    · rw [show k = 10 from min_eq_right he]
      push_cast
      linarith
  have hden : 0 < l + 0.693*k - 0.01 := by
    have hk' : (k:ℝ) ≤ 10 := by exact_mod_cast hk
    linarith
  have heq : c e = c k ∧ c (e+1) = c (k+1) := by
    rcases le_total e 10 with he|he
    · rw [show k = e from min_eq_left he]
      exact ⟨rfl,rfl⟩
    · rw [show k = 10 from min_eq_right he]
      exact ⟨c_cap e he, (c_cap _ (by omega : 10 ≤ e+1)).trans (c_cap 11 (by omega)).symm⟩
  rw [heq.1, heq.2]
  have hle : 0.693 * (k:ℝ) ≤ e * Real.log 2 := by
    rw [mul_comm (0.693:ℝ)]
    exact mul_le_mul (by exact_mod_cast hkl) (by linarith [Real.log_two_gt_d9])
      (by norm_num) (by positivity)
  refine (one_div_le_one_div_of_le hden (by linarith)).trans_lt ?_
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith only [row_bound hk hl hs]

theorem certificate :
    ∃ v : ℕ → ℝ, (∀ S : Finset ℕ, Primitive ↑S → ∑ n ∈ S, v n ≤ 1) ∧
      ∀ n : ℕ, 993 ≤ n → w (-0.01) n < v n := by
  obtain ⟨v,hcut,hv⟩ := general_flow valid
  refine ⟨v,hcut,?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let e := n.factorization 2
  let l := Real.log n - (e:ℝ)*Real.log 2
  have hlog : l + e*Real.log 2 = Real.log n := sub_add_cancel _ _
  have hl : 0 ≤ l := Tails.ell_nonneg (by omega : 0 < n)
  have ho : 6.9 < l + e*Real.log 2 := hlog ▸ log_large hn
  have ho' : e = 0 → 0 < l := by
    intro he
    rw [he, Nat.cast_zero, zero_mul, add_zero] at ho
    linarith
  have h := (cutoff_strict hl ho).trans_le
    (hv n (by omega) _ (cutoff_integral hl ho'))
  rw [hlog] at h
  have he : (n:ℝ) * w (-0.01) n = 1 / (Real.log n - 0.01) := by
    unfold w
    rw [sub_eq_add_neg]
    field_simp
  exact lt_of_mul_lt_mul_left (he.trans_lt h) hn'.le

end Cutoff

/-- Uniform exact supremum for every higher cutoff and every shift at least -0.01. -/
theorem exact_tail {X : ℕ} (hX : 993 ≤ X) {h : ℝ} (hh : -0.01 ≤ h) : TailSharp X h := by
  obtain ⟨v,hc,hv⟩ := Cutoff.certificate
  exact tail_sharp_of_certificate (fun n hn => by linarith [Cutoff.log_large hn]) hc hv hX hh

theorem ordinary_tail {X : ℕ} (hX : 1000 ≤ X) :
    (∀ A : Set ℕ, Primitive A → Above X A →
      Summable (fun n : A => w 0 n.val) ∧ F 0 A < 1) ∧
    IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ Above X A ∧ F 0 A = y} 1 :=
  exact_tail (by omega : 993 ≤ X) (by norm_num)

end Farhi
