import Paper.Odd
/-! Explicit uniform constant in (rec), including the h=0 term at primes
not dividing the integer. The error is zero for positive exponents. -/
noncomputable section
open Real
namespace Farhi.Paper.Odd
variable {H p : ℝ} {h : ℕ}

theorem first (hp : 3 ≤ p) (hH : 100 ≤ H) : a p 1 H < δ p := by
  have hpos : 0 < p := by linarith
  have h2 : 0 < p - 2 := by linarith
  have hl := Real.log_pos (show 1 < p by linarith)
  have hx : 1 ≤ (H+1+1)^3 := one_le_pow₀ (by linarith)
  unfold a δ
  norm_num
  have hy : 1 ≤ (H+1+1:ℝ)^3 := hx
  field_simp
  nlinarith

theorem second (hH : 100 ≤ H) : a 3 2 H < 2 * δ 3 := by
  have hl := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  have hx : 1 ≤ (H+1+2)^3 := one_le_pow₀ (by linarith)
  unfold a δ
  norm_num
  field_simp
  nlinarith

theorem inactive (hp : 3 ≤ p) (hg : p = 3 ∨ 5 ≤ p) (hH : 100 ≤ H) (hh : 1 ≤ h)
    (hoff : ↑h * δ p ≤ a p h H) :
    ↑(h+1 : ℕ) * δ p ≤ a p (h+1) H ∧ 2 ≤ (min h (M H) : ℕ) * (p-2:ℝ) := by
  have h2 : 2 ≤ h := by
    by_contra! hn
    have he : h = 1 := by omega
    subst h
    simp only [Nat.cast_one,one_mul] at hoff
    exact (first hp hH).not_ge hoff
  have h3 : p = 3 → 3 ≤ h := by
    rintro rfl
    by_contra! hn
    have he : h = 2 := by omega
    subst h
    norm_num at hoff
    exact (second hH).not_ge hoff
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast h2
  have hp' : 0 < p := by linarith
  have hl : 0 < H+1+(h:ℝ) := by linarith
  have hm := cap_min hH
  constructor
  · have hk : 2 * ((h:ℝ)+1) * (1+1/(H+1+h))^3 ≤ p*h := by
      have hx : (1+1/(H+1+(h:ℝ)))^3 ≤ (1+1/100:ℝ)^3 := by gcongr; linarith
      apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
      rcases hg with he|he
      · have hhh : (3:ℝ) ≤ h := by exact_mod_cast h3 he
        rw [he]
        linarith
      · nlinarith
    rw [Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (1+1/(H+1+(h:ℝ)))^3 by positivity)
    have hst := step hp hH h
    have hq := mul_le_mul_of_nonneg_right hk (δpos hp).le
    have hr := mul_le_mul_of_nonneg_left hoff hp'.le
    linarith only [hst,hq,hr]
  · have hm2 : (2:ℝ) ≤ (min h (M H) : ℕ) := by exact_mod_cast (show 2 ≤ min h (M H) by omega)
    nlinarith

theorem rec_pos (hp : 3 ≤ p) (hg : p = 3 ∨ 5 ≤ p) (hH : 100 ≤ H) (hh : 1 ≤ h) :
    2 * δ p ≤ ↑(min h (M H)) * log p - p * d p h H +
      2 * d p (h+1) H - dot p (h+1) H := by
  have hid : (p-2)*δ p = log p := mul_div_cancel₀ _ (by linarith : p-2 ≠ 0)
  by_cases hc : ↑h * δ p ≤ a p h H
  · obtain ⟨hn,hb⟩ := inactive hp hg hH hh hc
    simp only [d, max_eq_right (sub_nonpos.mpr hc), max_eq_right (sub_nonpos.mpr hn),
      dot, if_neg (not_lt.mpr hn)]
    rw [← hid]
    linarith only [mul_le_mul_of_nonneg_right hb (δpos hp).le]
  · have he : d p h H = h * δ p - a p h H := max_eq_left (sub_nonneg.mpr (le_of_not_ge hc))
    have hlt : h < M H := by
      by_contra! hn
      linarith [vanishes hp hH hn]
    rw [min_eq_left hlt.le, he]
    have hm : ↑(h+1 : ℕ)*δ p - a p (h+1) H ≤ d p (h+1) H := le_max_left _ _
    push_cast at hm
    linarith only [hm,step_loss hp hH h,congrArg (fun x => (h:ℝ)*x) hid]

theorem rec_all (hp : 3 ≤ p) (hg : p = 3 ∨ 5 ≤ p) (hH : 100 ≤ H) (h : ℕ) :
    2 * log p / ((p-1)*(p-2)) - 4 * log p / (p^2*H^3) ≤
    (↑(min h (M H)) * log p - p * d p h H + 2 * d p (h+1) H - dot p (h+1) H) / (p-1) := by
  have h1 : 0 < p-1 := by linarith
  have hp' : 0 < p := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hH' : 0 < H := by linarith
  have hl := Real.log_pos (show 1 < p by linarith)
  have hid : 2 * log p / ((p-1)*(p-2)) = 2 * δ p / (p-1) := by unfold δ; field_simp
  rw [hid]
  by_cases hh : 1 ≤ h
  · exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right (rec_pos hp hg hH hh) h1.le)
  have he : h = 0 := by omega
  subst h
  have hz : d p 0 H = 0 := by simp [d, (apos hp hH 0).le]
  have hne := first hp hH
  have hd1 : d p 1 H = δ p - a p 1 H := by simp [d, max_eq_left (sub_nonneg.mpr hne.le)]
  have hdot : dot p 1 H ≤ a p 1 H := by
    simp only [dot,Nat.cast_one,one_mul,if_pos hne]
    rw [div_le_iff₀ (by linarith : 0 < H+1+1)]
    nlinarith [apos hp hH 1]
  have hloss : 3 * a p 1 H ≤ 4 * log p / (p^2 * H^3) * (p-1) := by
    unfold a
    rw [Nat.cast_one,pow_one]
    field_simp
    have hx : H^3 ≤ (H+1+1)^3 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right (show 0 ≤ p-3 by linarith) (by positivity : 0 ≤ H^3)]
  simp only [min_eq_left (Nat.zero_le _),Nat.cast_zero,zero_mul,hz,mul_zero,Nat.zero_add,hd1]
  rw [le_div_iff₀ h1,sub_mul,div_mul_cancel₀ _ h1.ne']
  linarith
end Farhi.Paper.Odd
