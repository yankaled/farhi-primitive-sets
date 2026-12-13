import Farhi.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Polynomial certificates for the shifted Laplace transforms in Appendix B.
The identities use exact arithmetic. Each sign follows from positivity of a
polynomial in the distance to the left endpoint of the interval. -/

noncomputable section
namespace Farhi.Transform

def B (s : ℝ) : ℝ :=
  1 / s - 3 / 10 / (s+1) - 7 / 10 / (s+2) + 3 / 10 / (s+3) - 3 / 10 / (s+4)
def C (s : ℝ) : ℝ :=
  1 / s - 3 / 2 / (s+2) + 1 / (s+3) - 1 / 2 / (s+4)
def A (s : ℝ) := s * (B s - B (s+1) / 2)
def G (s : ℝ) :=
  s * (C s - C (s+1) / 2) + C (s+1) / 20 - 11 * C (s+2) / 40
def P (s : ℝ) := s * (B s - B (s+2) / 4)

private def D (s : ℝ) := (s+1)*(s+2)*(s+3)*(s+4)*(s+5)
private def D6 (s : ℝ) := D s * (s+6)

private theorem D_pos {s : ℝ} (hs : 0 < s) : 0 < D s := by
  unfold D
  positivity

private theorem D6_pos {s : ℝ} (hs : 0 < s) : 0 < D6 s := by
  unfold D6 D
  positivity

set_option maxHeartbeats 1200000 in
private theorem mul_A {s : ℝ} (hs : 0 < s) :
    D s * A s =
      120 + 1611/10 * s + 737/10 * s^2 + 72/5 * s^3 + 1 * s^4 := by
  unfold A B D
  rw [show s+1+1 = s+2 by ring,
    show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_B {s : ℝ} (hs : 0 < s) :
    D s * B (s+1) =
      379/5 + 353/5 * s + 104/5 * s^2 + 2 * s^3 := by
  unfold B D
  rw [show s+1+1 = s+2 by ring,
    show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_P {s : ℝ} (hs : 0 < s) :
    D6 s * P s =
      720 + 12717/10 * s + 15623/20 * s^2 + 4431/20 * s^3 + 148/5 * s^4 + 3/2 * s^5 := by
  unfold P B D6 D
  rw [show s+2+1 = s+3 by ring,
    show s+2+2 = s+4 by ring,
    show s+2+3 = s+5 by ring,
    show s+2+4 = s+6 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_G {s : ℝ} (hs : 0 < s) :
    D6 s * G s =
      13911/20 + 43387/40 * s + 2369/4 * s^2 + 6247/40 * s^3 + 401/20 * s^4 + 1 * s^5 := by
  unfold G C D6 D
  rw [show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring,
    show s+2+2 = s+4 by ring,
    show s+2+3 = s+5 by ring,
    show s+2+4 = s+6 by ring]
  field_simp
  ring

theorem A_pos {s : ℝ} (hs : 0 < s) : 0 < A s := by
  apply pos_of_mul_pos_right _ (D_pos hs).le
  rw [mul_A hs]
  positivity

theorem B_succ_pos {s : ℝ} (hs : 0 < s) : 0 < B (s+1) := by
  apply pos_of_mul_pos_right _ (D_pos hs).le
  rw [mul_B hs]
  positivity

set_option maxHeartbeats 1300000 in
private theorem even_one {s : ℝ} (hs : 2 ≤ s) :
    1 < (s-0.31*1+0.78) * (A s + 1 * B (s+1)/2) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s-0.31*1+0.78) * (D s * A s + 1 * (D s * B (s+1))/2) - D s := by
    rw [mul_A h, mul_B h]
    unfold D
    have hpol : 0 < 14961/1000 + 30953/250 * (s-2) + 13967/200 * (s-2)^2 + 6649/500 * (s-2)^3 + 87/100 * (s-2)^4 := by positivity
    convert hpol using 1
    ring
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem even_end {s : ℝ} (hs : 2 ≤ s) :
    1 < (s-0.31*s+0.78) * (A s + s * B (s+1)/2) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s-0.31*s+0.78) * (D s * A s + s * (D s * B (s+1))/2) - D s := by
    rw [mul_A h, mul_B h]
    unfold D
    have hpol : 0 < 4788/125 + 53973/250 * (s-2) + 86591/500 * (s-2)^2 + 5413/100 * (s-2)^3 + 934/125 * (s-2)^4 + 19/50 * (s-2)^5 := by positivity
    convert hpol using 1
    ring
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

theorem even {s r : ℝ} (hs : 2 ≤ s) (hr : 1 ≤ r) (hrs : r ≤ s) :
    1 / (s - 0.31*r + 0.78) < A s + r * B (s+1)/2 := by
  rw [div_lt_iff₀ (by linarith : 0 < s - 0.31*r + 0.78)]
  have hb := B_succ_pos (show 0 < s by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (even_one hs).le (sub_nonneg.mpr hrs)
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hrs)) hb.le
  rcases hr.eq_or_lt with he | he
  · subst r
    rw [mul_comm]
    exact even_one hs
  have h₄ := mul_lt_mul_of_pos_left (even_end hs) (sub_pos.mpr he)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ s-1 by linarith)
  have h₅ := mul_nonneg (show 0 ≤ s-1 by linarith) h₃
  linarith only [h₁, h₅, h₄]

set_option maxHeartbeats 1300000 in
theorem possible_margin {s : ℝ} (hs : 1 ≤ s) :
    1.01 / (s+0.78) < P s := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-1 := sub_nonneg.mpr hs
  have hd := D6_pos h
  have hc : 0 < (s+0.78) * (D6 s * P s) - 1.01 * D6 s := by
    rw [mul_P h]
    unfold D6 D
    have hpol : 0 < 29499/100 + 1368919/1000 * (s-1) + 692931/500 * (s-1)^2 + 588561/1000 * (s-1)^3 + 61519/500 * (s-1)^4 + 25/2 * (s-1)^5 + 49/100 * (s-1)^6 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

theorem possible {s : ℝ} (hs : 1 ≤ s) :
    1 / (s+0.78) < P s := by
  have hd : 0 < s + 0.78 := by linarith
  exact lt_trans (div_lt_div_of_pos_right (by norm_num) hd) (possible_margin hs)

set_option maxHeartbeats 1300000 in
theorem forced {s : ℝ} (hs : 1 ≤ s) :
    G s < 1 / (s+0.90) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-1 := sub_nonneg.mpr hs
  have hd := D6_pos h
  have hc : 0 < D6 s - (s+0.90) * (D6 s * G s) := by
    rw [mul_G h]
    unfold D6 D
    have hpol : 0 < 19557/100 + 11479/100 * (s-1) + 7223/400 * (s-1)^2 + 93/16 * (s-1)^3 + 103/100 * (s-1)^4 + 1/20 * (s-1)^5 := by positivity
    convert hpol using 1
    ring
  rw [lt_div_iff₀ (by positivity : 0 < s + 0.90)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_tail {s : ℝ} (hs : 10 ≤ s) :
    1 / (s+0.78) < A s := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-10 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s+0.78) * (D s * A s) - D s := by
    rw [mul_A h]
    unfold D
    have hpol : 0 < 39039/50 + 271489/500 * (s-10) + 49773/500 * (s-10)^2 + 1783/250 * (s-10)^3 + 9/50 * (s-10)^4 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_2 {s : ℝ} (hs : 2 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*8) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*8))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 7466886/25 + 115750119/100 * (s-2) + 663492373/400 * (s-2)^2 + 317595039/250 * (s-2)^3 + 4772529059/8000 * (s-2)^4 + 292075383/1600 * (s-2)^5 + 1859429/50 * (s-2)^6 + 1250241/250 * (s-2)^7 + 6799137/16000 * (s-2)^8 + 65637/3200 * (s-2)^9 + 27/64 * (s-2)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_4 {s : ℝ} (hs : 4 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*21) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-4 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*21))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 189145728/25 + 15941376503/875 * (s-4) + 44168187832/2625 * (s-4)^2 + 118140970943/14000 * (s-4)^3 + 1760433799/672 * (s-4)^4 + 29860306123/56000 * (s-4)^5 + 24369515189/336000 * (s-4)^6 + 730387481/112000 * (s-4)^7 + 4144753/11200 * (s-4)^8 + 18999/1600 * (s-4)^9 + 9/56 * (s-4)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_6 {s : ℝ} (hs : 6 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*55) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-6 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*55))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 7739983944/125 + 70571658477/625 * (s-6) + 1077369494807/13750 * (s-6)^2 + 129529708587/4400 * (s-6)^3 + 1502932976327/220000 * (s-6)^4 + 456139372287/440000 * (s-6)^5 + 92144292197/880000 * (s-6)^6 + 48903309/7040 * (s-6)^7 + 11508501/40000 * (s-6)^8 + 581337/88000 * (s-6)^9 + 27/440 * (s-6)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_8 {s : ℝ} (hs : 8 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*149) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-8 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*149))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 1424639910096/3725 + 9725305546968/18625 * (s-8) + 20860255987963/74500 * (s-8)^2 + 24479612002173/298000 * (s-8)^3 + 8900319633329/596000 * (s-8)^4 + 2114467615893/1192000 * (s-8)^5 + 332896340969/2384000 * (s-8)^6 + 17052025611/2384000 * (s-8)^7 + 267672507/1192000 * (s-8)^8 + 178983/47680 * (s-8)^9 + 27/1192 * (s-8)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

private theorem exp_lower {s : ℝ} {j : ℕ} {d : ℝ} (hs : s ≤ 2*j)
    (hd : (2.7182818286 : ℝ)^j ≤ d) : 1 / d ≤ Real.exp (-s/2) := by
  have h : Real.exp (s/2) ≤ d := calc
    _ ≤ Real.exp (j*1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 ^ j := Real.exp_nat_mul 1 j
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le j).trans hd
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h

theorem odd {s : ℝ} (hs : 2 ≤ s) :
    1 / (s+0.78) < A s + 2 / 3 * Real.exp (-s/2) * A (3*s/2) := by
  have hs0 : 0 < s := by linarith
  have ha := A_pos (show 0 < 3*s/2 by positivity)
  by_cases h2 : s ≤ 4
  · have he := exp_lower (s := s) (j := 2) (d := 8) (by push_cast; linarith) (by norm_num)
    refine (odd_2 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h4 : s ≤ 6
  · have he := exp_lower (s := s) (j := 3) (d := 21) (by push_cast; linarith) (by norm_num)
    refine (odd_4 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h6 : s ≤ 8
  · have he := exp_lower (s := s) (j := 4) (d := 55) (by push_cast; linarith) (by norm_num)
    refine (odd_6 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h8 : s ≤ 10
  · have he := exp_lower (s := s) (j := 5) (d := 149) (by push_cast; linarith) (by norm_num)
    refine (odd_8 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  exact (odd_tail (by linarith : 10 ≤ s)).trans_le (le_add_of_nonneg_right (by positivity))

end Farhi.Transform
