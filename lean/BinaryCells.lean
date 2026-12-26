import Paper.Claims

/- BinaryBounds -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

def rho (x : ℝ) := min 1 (x*(1+|log x|))
def C (α : ℝ) (j : ℕ) (t : ℝ) := 2*B α j t-B α (j+1) t

theorem b_half : 1/2 ≤ b := by unfold b; linarith [log_two_gt_d9]
theorem b_one : b ≤ 1 := by unfold b; linarith [log_two_lt_d9]

theorem E_large (hx : 0 < x) : exp x * E x ≤ 1/x := by
  refine (mul_le_mul_of_nonneg_left (E_bounds hx).2 (exp_pos x).le).trans_eq ?_
  rw [← mul_div_assoc,← exp_add,add_neg_cancel,exp_zero]

theorem E_small (hx : 0 < x) (hh : x ≤ 1) : exp x * E x ≤ 1-log x := by
  have h := increasing (show x ∈ Ioi (0:ℝ) from hx) (show 1 ∈ Ioi (0:ℝ) from (zero_lt_one : (0:ℝ)<1)) hh
  unfold regular at h
  rw [log_one] at h
  linarith [E_large zero_lt_one]

theorem F_bounds (hx : 0 ≤ x) : 1-rho x ≤ exp x * F x ∧ exp x * F x ≤ 1 := by
  rcases hx.eq_or_lt with rfl|hp
  · simp [rho,F_zero]
  have he : exp x * F x + x*(exp x*E x) = 1 := by
    rw [mul_left_comm x,← mul_add,F_identity hp.le,← exp_add,add_neg_cancel,exp_zero]
  have h1 : exp x * E x ≤ 1+|log x| := by
    rcases le_total x 1 with h|h
    · rw [abs_of_nonpos (log_nonpos hp.le h)]
      linarith [E_small hp h]
    · exact (E_large hp).trans (((div_le_one hp).mpr h).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have h2 : x*(exp x*E x) ≤ rho x :=
    le_min ((mul_le_mul_of_nonneg_left (E_large hp) hp.le).trans_eq (by field_simp))
      (mul_le_mul_of_nonneg_left h1 hp.le)
  have hn := (E_bounds hp).1
  exact ⟨by linarith,by linarith [show 0 ≤ x*(exp x*E x) by positivity]⟩

theorem E_anti (hx : 0 < x) (he : x ≤ y) : E y ≤ E x := by
  apply setIntegral_mono_set (e_integrable hx) _ (Eventually.of_forall (Ioi_subset_Ioi he))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact div_nonneg (exp_pos _).le (hx.trans ht).le

theorem step_loss (hx : 0 ≤ x) (ht : 0 < t) (hh : 10000 ≤ Odd.H t) (he : y = x+b*t) :
    exp x * (F x - F y) ≤ 2*t*Odd.H t := by
  have hb := b_pos
  have hy : 0 < y := by rw [he]; positivity
  have hxy : x < y := by linarith [mul_pos hb ht]
  have h1 : exp x*E y ≤ Odd.H t + 2 := by
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxy.le) (E_bounds hy).1).trans ?_
    rcases le_total y 1 with h|h
    · have hu := log_le_log (by positivity : 0 < b*t) (by linarith : b*t ≤ y)
      rw [log_mul hb.ne' ht.ne'] at hu
      have hv := log_le_log (by norm_num : (0:ℝ) < 1/2) b_half
      rw [one_div,log_inv] at hv
      unfold Odd.H; linarith [log_two_lt_d9,E_small hy h]
    · exact (E_large hy).trans (((div_le_one hy).mpr h).trans (by linarith))
  have h2 : x*E y ≤ x*E x := by
    rcases hx.eq_or_lt with rfl|h
    · simp
    exact mul_le_mul_of_nonneg_left (E_anti h hxy.le) h.le
  have h3 : F x-F y ≤ exp (-x)-exp (-y)+b*t*E y := by
    have hi := F_identity hy.le
    rw [he] at hi h2 ⊢
    linarith [F_identity hx]
  refine (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans ?_
  rw [mul_add,mul_sub,← exp_add,← exp_add,add_neg_cancel,exp_zero,show x + -y = -(b*t)
    by linarith,mul_left_comm (exp x) (b*t)]
  have ha := mul_le_mul_of_nonneg_left h1 (mul_pos hb ht).le
  have h4 := mul_le_mul_of_nonneg_right b_one (show 0 ≤ t * (Odd.H t+2) by
    exact mul_nonneg ht.le (by linarith))
  nlinarith [add_one_le_exp (-(b*t)),mul_le_mul_of_nonneg_right b_one ht.le]
end Farhi.Paper.Binary
end

/- Cells -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

theorem G_uniform {e : ℝ} (he : 0 < e) (hh : 10000 ≤ H) (he' : e ≤ exp (2*H)/b) :
    G e H ≤ 6*H^2 := by
  have hp : 0 < H := by linarith
  have hb := b_pos
  have h1 : e*log (1+2*H/e) ≤ 2*H := by
    have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+2*H/e)
    rw [add_sub_cancel_left] at hl
    exact (mul_le_mul_of_nonneg_left hl he.le).trans_eq (by field_simp)
  have h2 : e/(2*H) ≤ exp (2*H)/2 := by
    have hm := (le_div_iff₀ hb).mp he'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left b_half he.le,exp_pos (2*H)]
  have h3 : log (1+e/(2*H)) ≤ 2*H :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith [add_one_le_exp (2*H)])
  rw [G_id he hp]
  nlinarith

theorem C_lower (ha : 0 ≤ α) (ha' : α ≤ 2) (ht : t ∈ Ioc 0 (exp (-10000))) (j : ℕ) :
    1-rho (b*j*t) ≤ exp (b*j*t)*C α j t := by
  have hh := largeH ht.1 ht.2
  have hb := b_pos
  have ht' := ht.1
  by_cases hz : j = 0
  · subst j
    have h1 := B_le_one ha ht 1
    simp only [Nat.cast_zero,mul_zero,zero_mul,exp_zero,one_mul,rho,zero_add,C,B_zero]
    norm_num
    linarith
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have hp : (0:ℝ) < j := by linarith
  have hx : 0 < b*j*t := by positivity
  have hxy : b*j*t ≤ b*((j:ℝ)+1)*t := by nlinarith [mul_pos hb ht']
  have hg := correction_step ha ha' hj hh
  have hy := hx.trans_le hxy
  have he := F_anti (show b*j*t ∈ Ioi (0:ℝ) from hx)
    (show b*((j:ℝ)+1)*t ∈ Ioi (0:ℝ) from hy) hxy
  have hc := mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hxy)) (mul_pos hb ht').le)
    hg (le_max_right _ _) (by positivity)
  apply (F_bounds hx.le).1.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simp only [C,B,Nat.cast_add,Nat.cast_one]
  linarith

theorem C_upper (ha : 0 ≤ α) (ht : t ∈ Ioc 0 (exp (-10000)))
    (he : (j:ℝ) ≤ exp (2*Odd.H t)/b) :
    exp (b*j*t)*C α j t ≤ 1+14*t*(Odd.H t)^2 := by
  have hh := largeH ht.1 ht.2
  have hb := b_pos
  have ht' := ht.1
  have hx : 0 ≤ b*j*t := by positivity
  have hf := (F_bounds hx).2
  have h1 := step_loss (y := b*((j:ℝ)+1)*t) hx ht' hh (by ring)
  have hg : max (adjusted α j (Odd.H t)) 0 ≤ 6*(Odd.H t)^2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp [adjusted,G]; positivity
    · have hp : (0:ℝ) < j := by exact_mod_cast hj
      exact (correction_le ha hp (by linarith : 3 ≤ Odd.H t)).trans (G_uniform hp hh he)
  let x := b*j*t
  have hb' : exp x * B α j t ≤ exp x * F x + 6*t*(Odd.H t)^2 := by
    change exp x * (F x + b*t*exp (-x)*max (adjusted α j (Odd.H t)) 0) ≤ _
    rw [mul_add,← mul_assoc (exp x) _ (max _ _),mul_left_comm (exp x) (b*t),
      ← exp_add,add_neg_cancel,exp_zero,mul_one]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right b_one ht'.le) hg
      (le_max_right _ _) (by positivity)
    linarith
  let y := b*((j:ℝ)+1)*t
  have hy : F y ≤ B α (j+1) t := by
    simp only [B,Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_right _ _))
  have h2 : 2*t*Odd.H t ≤ 2*t*(Odd.H t)^2 := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold C
  unfold x at hb'
  unfold y at hy
  linarith [mul_le_mul_of_nonneg_left hy (exp_pos (b*j*t)).le]
end Farhi.Paper.Binary
end

/- Increment -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

def primitiveE (v : ℝ) := (1-γ)*v - v*log v

theorem E_uniform (hx : 0 < x) (hy : x ≤ y) :
    exp (-y)*(-γ-log x) ≤ E x := by
  rcases le_total 0 (-γ-log x) with hg|hg
  · apply le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hy)) hg)
    refine (mul_le_mul_of_nonneg_left (E_lower hx) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hg).trans (E_bounds hx).1

theorem increment (hx : 0 ≤ x) (hy : x < y) :
    exp (-y) * (primitiveE y - primitiveE x) ≤ F x - F y := by
  have hy' := hx.trans_lt hy
  rcases hx.eq_or_lt with rfl|hx
  · have h1 := mul_le_mul_of_nonneg_left (E_uniform hy' le_rfl) hy'.le
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos (-y)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h2
    rw [F_zero,primitiveE,primitiveE]
    linarith only [h1,h2,F_identity hy'.le]
  let g := fun v => F v + exp (-y)*primitiveE v
  have hd (v : ℝ) (hv : v ∈ Icc x y) :
      HasDerivAt g (-E v + exp (-y)*(-γ-log v)) v := by
    have hp := hx.trans_le hv.1
    have ht : HasDerivAt primitiveE (-γ-log v) v := by
      unfold primitiveE
      convert (((hasDerivAt_id' v).const_mul (1-γ)).sub
        ((hasDerivAt_id' v).fun_mul (Real.hasDerivAt_log hp.ne'))) using 1
      field_simp
      ring
    exact (F_deriv hp).add (ht.const_mul _)
  have hc : DifferentiableOn ℝ g (Icc x y) := fun v hv => (hd v hv).differentiableAt.differentiableWithinAt
  have ha : AntitoneOn g (Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn (hc.mono interior_subset)
    intro v hv
    have hv' : v ∈ Icc x y := interior_subset hv
    rw [(hd v hv').deriv]
    linarith [E_uniform (hx.trans_le hv'.1) hv'.2]
  have hm := ha (show x ∈ Icc x y from ⟨le_rfl,hy.le⟩)
    (show y ∈ Icc x y from ⟨hy.le,le_rfl⟩) hy.le
  unfold g at hm
  linarith

theorem scale_primitive (ht : 0 < t) (j : ℕ) :
    primitiveE (b*((j:ℝ)+1)*t) - primitiveE (b*j*t) =
    b*t * (Odd.H t-log b-γ-(∫ v in (j:ℝ)..j+1, log v)) := by
  have hb := b_pos
  rw [primitiveE,primitiveE,integral_log,Odd.H,log_mul (by positivity) ht.ne',
    log_mul hb.ne' (by positivity)]
  by_cases hj : j = 0
  · simp [hj]; ring
  · rw [log_mul (by positivity) ht.ne',log_mul hb.ne' (by positivity)]; ring

theorem F_part (ht : 0 < t) (j : ℕ) :
    let x := b*j*t
    let y := b*((j:ℝ)+1)*t
    exp (-x)+b*t*exp (-y)*(2*Odd.H t-2*log b-2*γ-
      2*(∫ v in (j:ℝ)..j+1, log v)-exp (b*t)) ≤ 2*F x-F y+y*E y := by
  have hb := b_pos
  have hx : 0 ≤ b*j*t := by positivity
  have hh : b*j*t < b*((j:ℝ)+1)*t := by nlinarith [mul_pos hb ht]
  have hy := hx.trans_lt hh
  have hi := increment hx hh
  rw [scale_primitive ht] at hi
  dsimp only
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(b*t))) (exp_pos (-(b*j*t))).le
  rw [← exp_add,show -(b*j*t) + -(b*t) = -(b*((j:ℝ)+1)*t) by ring] at he
  rw [mul_sub (b*t*exp _) _ (exp _),mul_assoc (b*t) _ (exp _),← exp_add,
    show -(b*((j:ℝ)+1)*t)+b*t = -(b*j*t) by ring]
  linarith only [hi,he,F_identity hy.le]
end Farhi.Paper.Binary
end

/- SharpCell -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

def M (α : ℝ) (j : ℕ) (t : ℝ) := C α j t - t*deriv (B α (j+1)) t

theorem B_deriv (ht : 0 < t) (hh : 0 < Odd.H t) (hj : 0 < j)
    (ha : 0 < adjusted α j (Odd.H t)) :
    let x := b*j*t
    t * deriv (B α j) t = -x*E x + b*t * exp (-x) *
      ((1-x)*adjusted α j (Odd.H t) - deriv (adjusted α j) (Odd.H t)) := by
  have hb := b_pos
  have hx : 0 < b*j*t := by positivity
  have hv := (hasDerivAt_id' t).const_mul (b*j)
  have hd := ((adjusted_deriv (α := α) (Nat.cast_nonneg j) hh).differentiableAt.hasDerivAt).comp
    t ((Real.hasDerivAt_log ht.ne').neg)
  have he := (F_deriv hx).comp t hv
  have hg := (((hasDerivAt_id' t).const_mul b).fun_mul hv.neg.exp).fun_mul hd
  have hn : B α j =ᶠ[𝓝 t] fun u => F (b*j*u)+ b*u*exp (-(b*j*u))*adjusted α j (Odd.H u) := by
    have hh' : 0 < ((adjusted α j) ∘ (fun v => -log v)) t := ha
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hh')] with u hu
    change 0 < adjusted α j (Odd.H u) at hu
    simp [B,max_eq_left hu.le]
  rw [hn.deriv_eq]
  erw [(he.add hg).deriv]
  simp only [Function.comp_apply,Pi.neg_apply]
  field_simp
  ring

theorem M_bound (ht : 0 < t) (hh : 3 ≤ Odd.H t) (ha : 0 ≤ α)
    (hj : 0 < adjusted α ((j:ℝ)+1) (Odd.H t)) :
    let x := b*j*t
    let y := b*((j:ℝ)+1)*t
    1 + b*t*(exp (-(b*t))*(2*Odd.H t-2*log b-2*γ-2*log (2*Odd.H t) +
      α*(2*log (Odd.H t)/Odd.H t) + y*adjusted α ((j:ℝ)+1) (Odd.H t))-1) ≤
      exp x * M α j t := by
  have hb := b_pos
  have hg := B_deriv (α := α) ht (by linarith) (Nat.succ_pos j) (by simpa using hj)
  simp only [Nat.cast_succ] at hg
  let x := b*j*t
  let y := b*((j:ℝ)+1)*t
  let a := adjusted α (j:ℝ) (Odd.H t)
  let c := adjusted α ((j:ℝ)+1) (Odd.H t)
  have hF := F_part ht j
  have hc : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (by
    unfold x y; nlinarith [mul_pos hb ht])
  have hG : exp (-y)*a ≤ exp (-x)*max a 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left a 0) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hc (le_max_right _ _))
  let J := 2*Odd.H t-2*log b-2*γ-2*log (2*Odd.H t)+
    α*(2*log (Odd.H t)/Odd.H t)+y*c
  have hm : exp (-x)+b*t*exp (-y)*(J-exp (b*t)) ≤ M α j t := by
    rw [M,hg,C]
    simp only [B,Nat.cast_add,Nat.cast_one,max_eq_left hj.le]
    have h1 := mul_le_mul_of_nonneg_left (cancellation (Nat.cast_nonneg j) hh ha)
      (show 0 ≤ b*t*exp (-y) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hG (mul_pos hb ht).le
    dsimp only [x,y,J,c,a] at h1 h2 ⊢
    dsimp only at hF
    linarith only [hF,h1,h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos x).le)
  change 1+b*t*(exp (-(b*t))*J-1) ≤ exp x * (exp (-x)+b*t*exp (-y)*(J-exp (b*t)))
  rw [mul_add (exp x),← mul_assoc (exp x) _ (J-_),mul_left_comm (exp x) (b*t),← exp_add,
    add_neg_cancel,exp_zero,← exp_add,show x + -y = -(b*t) by unfold x y; ring]
  rw [mul_assoc (b*t),mul_sub (exp _),← exp_add,neg_add_cancel,exp_zero]
end Farhi.Paper.Binary
end

/- Margin -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

variable {σ c : ℝ}

theorem margin_eventual (ha : 0 ≤ α) (hs : 1 < σ) (hh : α*σ < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∀ j : ℕ, (j:ℝ) ≤ exp (σ*H)/b →
      c*H ≤ margin α ((j:ℝ)+1) H := by
  let c := (2-α*σ)/2
  have hc : 0 < c := by unfold c; linarith
  refine ⟨c,hc,?_⟩
  have hav := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
    ((tendsto_const_nhds (x := log 3)).div_atTop (tendsto_id (α := ℝ)))).const_mul α
  simp only [add_zero,mul_zero,id_eq] at hav
  filter_upwards [eventually_ge_atTop 1,hav.eventually (gt_mem_nhds hc)] with H hH h j hj
  have hp : 0 < H := by linarith
  have hb := b_pos
  have hj' := (le_div_iff₀ hb).mp hj
  have he : H+((j:ℝ)+1)/2 ≤ 3*exp (σ*H) := by
    nlinarith [add_one_le_exp (σ*H),mul_le_mul_of_nonneg_right b_half (Nat.cast_nonneg (α := ℝ) j)]
  have hg := log_le_log (by positivity : 0 < H+((j:ℝ)+1)/2) he
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hg
  rw [← add_div,← mul_div_assoc,div_lt_iff₀ hp] at h
  unfold margin
  have heq : (2-α*σ)=2*c := by unfold c; ring
  linarith [mul_le_mul_of_nonneg_left hg ha,congrArg (· * H) heq]

theorem positive_range {e : ℝ} (he : 0 < e) (hh : 0 < H) (hm : 0 ≤ margin α e H) :
    0 < adjusted α e H := by
  rw [adjusted_id he hh]
  have hl : 0 < log (1+2*H/e) := Real.log_pos (by linarith [show 0 < 2*H/e by positivity])
  have hq := Real.log_le_log hh (show H ≤ H+e/2 by linarith)
  exact add_pos_of_pos_of_nonneg (mul_pos he hl) (mul_nonneg (sub_nonneg.mpr hq) hm)

theorem large_log (ht : 0 < t) (hh : 10000 ≤ Odd.H t)
    (hx : 1 / (Odd.H t)^4 ≤ b*j*t) :
    Odd.H t/2 ≤ log (Odd.H t + ((j:ℝ)+1)/2) - log (Odd.H t) := by
  let H := Odd.H t
  have hp : 0 < H := by unfold H; linarith
  have hj : (0:ℝ) < j := by
    have hb := b_pos
    have h0 := lt_of_lt_of_le (by positivity : 0 < 1/H^4) hx
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h0 ht.le) hb.le
  have hy : 1/H^4 ≤ 2*(H+((j:ℝ)+1)/2)*t := hx.trans (by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith [mul_le_mul_of_nonneg_right b_one hj.le])
  have hl := Real.log_le_log (by positivity : 0 < 1/H^4) hy
  rw [one_div,log_inv,log_pow,log_mul (by positivity) ht.ne',log_mul (by norm_num)
    (by positivity),show log t = -H by unfold H Odd.H; ring] at hl
  norm_num at hl
  change H/2 ≤ log (H+((j:ℝ)+1)/2) - log H
  change 10000 ≤ H at hh
  linarith [log_line hp,log_two_lt_d9]

theorem large_correction (hc : 0 < c) (ht : 0 < t) (hh : 10000 ≤ Odd.H t)
    (hm : c*Odd.H t ≤ margin α ((j:ℝ)+1) (Odd.H t))
    (hx : 1 / (Odd.H t)^4 ≤ b*j*t) :
    c/2*(Odd.H t)^2 ≤ adjusted α ((j:ℝ)+1) (Odd.H t) := by
  have hp : 0 < Odd.H t := by linarith
  rw [adjusted_id (by positivity : 0 < (j:ℝ)+1) hp]
  have hz := log_nonneg (show 1 ≤ 1+2*Odd.H t/((j:ℝ)+1) from
    le_add_of_nonneg_right (by positivity))
  have hu := mul_le_mul (large_log ht hh hx) hm (by positivity) (by linarith [large_log ht hh hx])
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) hz]
end Farhi.Paper.Binary
end

/- Leading -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Binary
variable {x y α t H : ℝ} {j : ℕ}

def allowance (x H : ℝ) := if 1/H^4 ≤ x then min x 1 * H^2 else 0
def lead (α H : ℝ) :=
  2*H-2*log b-2*γ-2*log (2*H)+α*(2*log H/H)
def binaryTerm (α H : ℝ) := 2*b*(H-log H)+beta0+2*b*α*(log H/H)

theorem lead_id (α : ℝ) (hh : 0 < H) : b*(lead α H-1) = binaryTerm α H + 2*κ := by
  have hb := b_pos
  unfold lead binaryTerm beta0
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hh.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) hb.ne']
  ring

theorem lead_upper (ha : 0 ≤ α) (ha' : α ≤ 2) (hh : 10000 ≤ H) : lead α H ≤ 4*H := by
  have hp : 0 < H := by linarith
  have hw : 2*log H/H ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [log_le_sub_one_of_pos hp])
  have hx := log_le_log (by norm_num : (0:ℝ) < 1/2) b_half
  rw [one_div,log_inv] at hx
  unfold lead γ
  nlinarith [log_two_lt_d9,log_nonneg (show 1 ≤ 2*H by linarith),one_half_lt_eulerMascheroniConstant]

theorem residual_allowance {c : ℝ} (hc : 0 < c) (ht : 0 < t) (hh : 10000 ≤ Odd.H t)
    (hm : c*Odd.H t ≤ margin α ((j:ℝ)+1) (Odd.H t)) :
    c/4 * allowance (b*j*t) (Odd.H t) ≤ b*exp (-(b*t))*
      (b*((j:ℝ)+1)*t*adjusted α ((j:ℝ)+1) (Odd.H t)) := by
  have hb := b_pos
  have hp : 0 < Odd.H t := by linarith
  have hj := positive_range (by positivity : 0 < (j:ℝ)+1) hp ((mul_pos hc hp).le.trans hm)
  have hl : t ≤ 1/10 := by
    have he := add_one_le_exp (Odd.H t)
    rw [Odd.H,exp_neg,exp_log ht] at he
    unfold Odd.H at hh
    have hv : 10 ≤ 1/t := by rw [one_div]; linarith
    linarith [(le_div_iff₀ ht).mp hv]
  have he : 1/2 ≤ b*exp (-(b*t)) := by
    have hb' : 0.69 < b := by unfold b; linarith [log_two_gt_d9]
    have hx : 0.9 ≤ exp (-(b*t)) := by
      nlinarith [add_one_le_exp (-(b*t)),mul_le_mul_of_nonneg_right b_one ht.le]
    nlinarith
  unfold allowance
  split
  next h =>
    have hx : min (b*j*t) 1 ≤ b*((j:ℝ)+1)*t := (min_le_left _ _).trans
      (by nlinarith [mul_pos hb ht])
    refine le_trans ?_ (mul_le_mul he (mul_le_mul hx (large_correction hc ht hh hm h)
      (by positivity) (by positivity)) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  next => rw [mul_zero]; positivity

theorem M_uniform {c : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (ha' : α ≤ 2) (ht : 0 < t)
    (hh : 10000 ≤ Odd.H t) (hm : c*Odd.H t ≤ margin α ((j:ℝ)+1) (Odd.H t)) :
    1+t*(binaryTerm α (Odd.H t)+2*κ+c/4*allowance (b*j*t) (Odd.H t)-4*t*Odd.H t)
       ≤ exp (b*j*t)*M α j t := by
  have hb := b_pos
  have hp : 0 < Odd.H t := by linarith
  have hj := positive_range (by positivity : 0 < (j:ℝ)+1) hp ((mul_pos hc hp).le.trans hm)
  have hr := residual_allowance hc ht hh hm
  have hg : b*(1-exp (-(b*t))) ≤ t := by
    have h1 := exp_le_one_iff.mpr (show -(b*t) ≤ 0 by nlinarith)
    nlinarith [add_one_le_exp (-(b*t)), mul_le_mul_of_nonneg_right b_one ht.le,
      mul_le_mul_of_nonneg_right b_one (sub_nonneg.mpr h1)]
  have hu := mul_le_mul (lead_upper ha ha' hh) hg
    (mul_nonneg hb.le (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))) (by positivity)
  refine le_trans ?_ (M_bound ht (by linarith) ha hj)
  change _ ≤ 1+b*t*(exp (-(b*t))*(lead α (Odd.H t) +
    b*((j:ℝ)+1)*t*adjusted α ((j:ℝ)+1) (Odd.H t))-1)
  rw [← lead_id α hp,mul_comm b t,mul_assoc t]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [mul_comm t b]
  linarith only [hu,hr]
end Farhi.Paper.Binary
end

#print axioms Farhi.Paper.Binary.b_half
#print axioms Farhi.Paper.Binary.b_one
#print axioms Farhi.Paper.Binary.E_large
#print axioms Farhi.Paper.Binary.E_small
#print axioms Farhi.Paper.Binary.F_bounds
#print axioms Farhi.Paper.Binary.E_anti
#print axioms Farhi.Paper.Binary.step_loss
#print axioms Farhi.Paper.Binary.G_uniform
#print axioms Farhi.Paper.Binary.C_lower
#print axioms Farhi.Paper.Binary.C_upper
#print axioms Farhi.Paper.Binary.E_uniform
#print axioms Farhi.Paper.Binary.increment
#print axioms Farhi.Paper.Binary.scale_primitive
#print axioms Farhi.Paper.Binary.F_part
#print axioms Farhi.Paper.Binary.B_deriv
#print axioms Farhi.Paper.Binary.M_bound
#print axioms Farhi.Paper.Binary.margin_eventual
#print axioms Farhi.Paper.Binary.positive_range
#print axioms Farhi.Paper.Binary.large_log
#print axioms Farhi.Paper.Binary.large_correction
#print axioms Farhi.Paper.Binary.lead_id
#print axioms Farhi.Paper.Binary.lead_upper
#print axioms Farhi.Paper.Binary.residual_allowance
#print axioms Farhi.Paper.Binary.M_uniform
