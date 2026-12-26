import Paper.BinaryRegular
import Paper.Correction
import Paper.Convergence

/-! Verification of the tail hypotheses of §4 for the manuscript's
specific choice of distributions, including the truncation for §10. -/
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Farhi.Paper.Binary

theorem B_pos {t : ℝ} (ht : 0 < t) (α : ℝ) (j : ℕ) : 0 < B α j t := by
  have hb := b_pos
  exact add_pos_of_pos_of_nonneg (F_pos (by positivity)) (mul_nonneg (by positivity) (le_max_right _ _))

theorem B_le_one {α t : ℝ} (ha : 0 ≤ α) (ht : t ∈ Ioc 0 (exp (-10000))) (j : ℕ) :
    B α j t ≤ 1 := by
  by_cases hz : j = 0
  · simp [hz,B_zero]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj' : (0:ℝ) < j := by linarith
  have hb := b_pos
  let u := min t (1/(b*j))
  have hu : 0 < u := lt_min ht.1 (by positivity)
  have hle : u ≤ t := min_le_left _ _
  have hv := hle.trans ht.2
  apply (B_anti ha j ⟨hu,hv⟩ ht hle).trans
  let x := b*j*u
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    rw [show x = u*(b*j) by unfold x; ring, ← le_div_iff₀ (by positivity : 0 < b*j)]
    exact min_le_right _ _
  have hh := largeH hu hv
  have h := (correction_le ha hj' (by linarith : 3 ≤ Odd.H u)).trans (compare hj hu hh hx')
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ b*u*exp (-x))
  have hi : b*u*exp (-x)*(j*(exp x * E x)) = x*E x := by
    rw [exp_neg]
    unfold x
    field_simp
  change F x + b*u*exp (-x)*max (adjusted α j (Odd.H u)) 0 ≤ 1
  exact (add_le_add le_rfl (hm.trans_eq hi)).trans
    ((F_identity hx.le).trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)))

theorem B_step {α t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2)
    (ht : t ∈ Ioc 0 (exp (-10000))) (j : ℕ) : B α (j+1) t < 2 * B α j t := by
  by_cases hz : j = 0
  · rw [hz,B_zero]
    linarith [B_le_one ha ht 1]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj' : (0:ℝ) < j := by linarith
  have hb := b_pos
  have ht0 := ht.1
  have hx : 0 < b*j*t := by positivity
  have hxy : b*j*t ≤ b*(j+1:ℝ)*t := by gcongr; linarith
  have hm := F_anti hx (hx.trans_le hxy) hxy
  have hp := F_pos hx.le
  have he := exp_le_exp.mpr (neg_le_neg hxy)
  have hg := correction_step ha ha' hj (largeH ht.1 ht.2)
  unfold B
  push_cast
  rw [mul_add (2:ℝ)]
  apply add_lt_add_of_lt_of_le (by linarith)
  rw [show 2 * (b*t*exp (-(b*j*t))*max (adjusted α j (Odd.H t)) 0) =
    b*t*exp (-(b*j*t))*(2 * max (adjusted α j (Odd.H t)) 0) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hg (le_max_right _ _) (by positivity)

theorem binary_law {α δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (hd : δ ≤ exp (-10000)) :
    Two (B α) δ := by
  have hs : Ioc 0 δ ⊆ Ioc 0 (exp (-10000)) := fun _ h => ⟨h.1,h.2.trans hd⟩
  exact ⟨fun t _ => B_zero α t,fun j _ ht => (B_pos ht.1 α j).le,
    fun j _ ht => B_step ha ha' (hs ht) j,fun j => (B_anti ha j).mono hs,
    fun j _ ht => B_ac ht.1 ht.2 hd α j⟩

theorem exit_law {α δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (h0 : 0 < δ)
    (hd : δ ≤ exp (-10000)) {A : Set ℕ} (hA : Primitive A) :
    ∑' n : A, (∫⁻ t in Ioo 0 δ, ENNReal.ofReal (Jlaw (combine (B α)) n t)) ≤ 1 := by
  have hd' := hd.trans (exp_le_exp.mpr (by norm_num : (-10000:ℝ) ≤ -1000))
  exact product_exit (realize h0 hd' (binary_law ha ha' hd)) (law_limit _ hd') hA

end Farhi.Paper.Binary
