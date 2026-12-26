import RealEuler

/- Denominators -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

def den (ℓ t : ℝ) := 1-(1-ℓ/2)*exp (-(b*t))
def lin (ℓ t : ℝ) := ℓ/2+q ℓ*t
def T (β t : ℝ) := 2*b*(Odd.H t-log (Odd.H t))+β
def main (β ℓ t : ℝ) := t^(ℓ-2)*(exp (delta (2-ℓ) t)*(1+t*T β t)/den ℓ t - 1/(ℓ/2))
def simple (ℓ t : ℝ) := -q ℓ/(ℓ/2)^2*(t^(ℓ-1)/(1+q ℓ*t/(ℓ/2)))
def linearized (β ℓ t : ℝ) := 1/(ℓ/2)*(t^(ℓ-1)*(T β t+Xi2))

theorem q_bounds (hl : 0 < ℓ) (hu : ℓ ≤ 1) : 1/4 ≤ q ℓ ∧ q ℓ ≤ 1 := by
  unfold q; constructor <;> nlinarith [Binary.b_half,Binary.b_one,b_pos]

theorem den_bounds (hl : 0 < ℓ) (hu : ℓ ≤ 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    (ℓ/2+t)/8 ≤ den ℓ t ∧ (ℓ/2+t)/8 ≤ lin ℓ t ∧
    |den ℓ t-lin ℓ t| ≤ t^2 ∧ |den ℓ t-ℓ/2| ≤ t := by
  have hb := b_pos
  have hB := Binary.b_one
  have hp := ht.1
  have ht' := ht.2
  have ha : b*t ≤ 1 := mul_le_one₀ hB hp.le ht'
  have he : exp (-(b*t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hm : b*t/2 ≤ 1-exp (-(b*t)) := by
    rw [exp_neg]
    have hx := one_div_le_one_div_of_le (by positivity : 0 < b*t+1) (add_one_le_exp (b*t))
    rw [one_div,one_div] at hx
    apply le_trans _ (sub_le_sub_left hx 1)
    rw [← one_div,le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ b*t by positivity) (sub_nonneg.mpr ha)]
  have hx := add_one_le_exp (-(b*t))
  have hq := q_bounds hl hu
  have hd : |exp (-(b*t))-1- -(b*t)| ≤ t^2 :=
    (abs_exp_sub_one_sub_id_le (by rw [abs_neg,abs_of_pos (mul_pos hb hp)]; exact ha)).trans (by
      rw [neg_sq]; exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hp.le hB) 2)
  have hz : 0 ≤ 1-ℓ/2 := by linarith
  have hh := mul_le_mul_of_nonneg_right hd hz
  rw [den,lin]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right Binary.b_half hp.le]
  · nlinarith [hq.1]
  · rw [q,show 1-(1-ℓ/2)*exp (-(b*t))-(ℓ/2+b*(1-ℓ/2)*t) =
        -(exp (-(b*t))-1- -(b*t))*(1-ℓ/2) by ring,abs_mul,abs_neg,abs_of_nonneg hz]
    exact hh.trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith))
  · apply abs_le.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx hz]

theorem T_bound (β : ℝ) (_hp : 0 < t) (ht : log t ≤ -1) :
    |T β t| ≤ (2+|β|)*(1-log t) := by
  have h1 : 1 ≤ Odd.H t := by unfold Odd.H; linarith
  have h2 := log_nonneg h1
  have h3 := log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
  unfold T
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (by have := b_pos; positivity) (by linarith : 0 ≤ Odd.H t-log (Odd.H t)))]
  unfold Odd.H at *
  nlinarith [Binary.b_one,b_pos,abs_nonneg β]
end Farhi.Paper.Continued
end

/- Numerator -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

def scale (β : ℝ) := 2+|β|+B
def size (β : ℝ) := B^2+E+(B+B^2+E)*scale β
def shiftC := 2*(κ+5*So)
def N (β ℓ t : ℝ) := exp (delta (2-ℓ) t)*(1+t*T β t)
def G (β ℓ t : ℝ) := T β t + Xi (2-ℓ)

theorem pos (β : ℝ) : 0 < scale β ∧ 0 < size β ∧ 0 < shiftC := by
  have := E_pos
  have := B_pos
  have := Normalizer.kappa_pos
  have := so_nn
  unfold size scale shiftC
  exact ⟨by positivity,by positivity,by positivity⟩

theorem xi_bound (hl : 0 < ℓ) (hu : ℓ ≤ 1) :
    |Xi (2-ℓ)-Xi2| ≤ shiftC*(ℓ/2) ∧ |Xi (2-ℓ)| ≤ B := by
  have h := xi_control (show 2-ℓ ∈ Icc (1:ℝ) 2 from ⟨by linarith,by linarith⟩)
  rw [sub_sub_cancel] at h
  have he := E_pos
  have hm := mul_le_of_le_one_right
    (by linarith [Normalizer.kappa_pos,so_nn] : 0 ≤ κ+5*So) hu
  have hh := abs_sub_le (Xi (2-ℓ)) Xi2 0
  rw [sub_zero,sub_zero] at hh
  unfold shiftC B
  exact ⟨by linarith,by linarith⟩

theorem G_bound (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1) (hp : 0 < t) (ht : log t ≤ -1) :
    |G β ℓ t| ≤ scale β*(1-log t) := by
  unfold G scale
  apply (abs_add_le _ _).trans
  nlinarith [T_bound β hp ht,(xi_bound hl hu).2,B_pos]

theorem N_bound (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : B*t ≤ 1) :
    |N β ℓ t-1-t*G β ℓ t| ≤ size β*t^2*(1-log t) := by
  let z := 2-ℓ
  let U := exp (delta z t)
  have hz : z ∈ Icc (1:ℝ) 2 := ⟨by unfold z; linarith,by unfold z; linarith⟩
  have he := first_order ht hs hz
  have hp := ht.1
  have hB := B_pos
  have hE := E_pos
  have hT : |T β t| ≤ scale β*(1-log t) :=
    (T_bound β hp hv).trans (by unfold scale; nlinarith)
  have hd : |U-1| ≤ (B+B^2+E)*t := by
    have hi := abs_sub_le U (1+t*Xi z) 1
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp] at hi
    have hx : |Xi z| ≤ B := (xi_bound hl hu).2
    have hq := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith [ht.2])
      (show 0 ≤ B^2+E by positivity)
    change |U-(1+t*Xi z)| ≤ _ at he
    linarith only [hi,he,hq,mul_le_mul_of_nonneg_left hx hp.le]
  have hid : N β ℓ t-1-t*G β ℓ t =
      U-(1+t*Xi z)+(U-1)*(t*T β t) := by unfold N G U z; ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hp]
  apply (add_le_add he (mul_le_mul hd (mul_le_mul_of_nonneg_left hT hp.le) (by positivity)
    (by positivity))).trans
  unfold size
  linarith only [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1-log t)
    (show 0 ≤ (B^2+E)*t^2 by positivity)]
end Farhi.Paper.Continued
end

/- Division -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

theorem division (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : B*t ≤ 1) :
    let d := ℓ/2
    |N β ℓ t / den ℓ t - 1/lin ℓ t - t/d*(T β t+Xi2)| ≤
      8*size β*t^2*(1-log t)/(d+t) + 64*t^2/(d+t)^2 +
      8*scale β*t^2*(1-log t)/(d+t)/d + shiftC*t := by
  let d := ℓ/2
  let a := den ℓ t
  let y := lin ℓ t
  have hp := ht.1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ha,hy,he,hx⟩ := den_bounds hl hu ht
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have heq : N β ℓ t / a - 1/y - t/d*(T β t+Xi2) =
      (N β ℓ t-1-t*G β ℓ t)/a + (y-a)/(a*y) + t*G β ℓ t*(d-a)/(a*d) +
        t*(Xi (2-ℓ)-Xi2)/d := by
    unfold G
    field_simp
    ring
  have hn := N_bound β hl hu ht hv hs
  have hg := G_bound β hl hu hp hv
  have h1 : |(N β ℓ t-1-t*G β ℓ t)/a| ≤ 8*size β*t^2*(1-log t)/(d+t) := by
    rw [abs_div,abs_of_pos ha']
    apply (div_le_div₀ ((abs_nonneg _).trans hn) hn (by positivity) ha).trans
    change _/( (d+t)/8) ≤ _
    exact le_of_eq (by field_simp)
  have h2 : |(y-a)/(a*y)| ≤ 64*t^2/(d+t)^2 := by
    rw [abs_div,abs_of_pos (mul_pos ha' hy'),abs_sub_comm]
    apply (div_le_div₀ (sq_nonneg _) he (by positivity) (mul_le_mul ha hy (by positivity) ha'.le)).trans
    change _/(((d+t)/8)*((d+t)/8)) ≤ _
    exact le_of_eq (by field_simp; ring)
  have h3 : |t*G β ℓ t*(d-a)/(a*d)| ≤ 8*scale β*t^2*(1-log t)/(d+t)/d := by
    rw [abs_div,abs_of_pos (mul_pos ha' hd),abs_mul,abs_mul,abs_of_pos hp,abs_sub_comm]
    have h0 := (abs_nonneg _).trans hg
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hg hp.le) hx (abs_nonneg _) (by positivity)
    apply (div_le_div₀ (by positivity) h (by positivity) (mul_le_mul_of_nonneg_right ha hd.le)).trans
    change _/(((d+t)/8)*d) ≤ _
    exact le_of_eq (by field_simp)
  have h4 : |t*(Xi (2-ℓ)-Xi2)/d| ≤ shiftC*t := by
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hp,div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left (xi_bound hl hu).1 hp.le).trans_eq (by unfold d; ring)
  change |N β ℓ t / a - 1/y - t/d*(T β t+Xi2)| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
end Farhi.Paper.Continued
end

/- Kernel -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Continued
open PoleProof RegularEuler
variable {β r z ℓ d t a u v M : ℝ}

def envelope (β ℓ t : ℝ) :=
  8*size β*cost2 ℓ (ℓ/2) t + 64*cost1 ℓ (ℓ/2) t +
    (8*scale β/(ℓ/2))*cost2 ℓ (ℓ/2) t + shiftC*t^(ℓ-1)

theorem kernel_error (β : ℝ) (hl : 0 < ℓ) (hu : ℓ ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : log t ≤ -1) (hs : B*t ≤ 1) :
    |main β ℓ t - simple ℓ t - linearized β ℓ t| ≤ envelope β ℓ t := by
  have hp := ht.1
  have hd : 0 < ℓ/2 := by positivity
  have hq : 0 < q ℓ := by linarith [(q_bounds hl hu).1]
  have hr : t^(ℓ-1) = t^(ℓ-2)*t := by
    rw [← rpow_add_one hp.ne',show ℓ-2+1 = ℓ-1 by ring]
  have hr' : t^ℓ = t^(ℓ-2)*t^2 := by
    rw [show t^2 = t^(2:ℝ) by norm_cast,← rpow_add hp,sub_add_cancel]
  have hi : simple ℓ t = t^(ℓ-2)*(1/lin ℓ t-1/(ℓ/2)) := by
    rw [simple,lin,hr,show 1+q ℓ*t/(ℓ/2) = (ℓ/2+q ℓ*t)/(ℓ/2) by field_simp]
    field_simp
    ring
  have he : main β ℓ t - simple ℓ t - linearized β ℓ t =
      t^(ℓ-2)*(N β ℓ t / den ℓ t - 1/lin ℓ t - t/(ℓ/2)*(T β t+Xi2)) := by
    rw [hi,main,linearized,hr,N]
    ring
  rw [he,abs_mul,abs_of_pos (rpow_pos_of_pos hp _)]
  apply (mul_le_mul_of_nonneg_left (division β hl hu ht hv hs) (by positivity : 0 ≤ t^(ℓ-2))).trans
  unfold envelope cost1 cost2
  rw [hr,hr']
  exact le_of_eq (by ring)
end Farhi.Paper.Continued
end

#print axioms Farhi.Paper.Continued.q_bounds
#print axioms Farhi.Paper.Continued.den_bounds
#print axioms Farhi.Paper.Continued.T_bound
#print axioms Farhi.Paper.Continued.pos
#print axioms Farhi.Paper.Continued.xi_bound
#print axioms Farhi.Paper.Continued.G_bound
#print axioms Farhi.Paper.Continued.N_bound
#print axioms Farhi.Paper.Continued.division
#print axioms Farhi.Paper.Continued.kernel_error
