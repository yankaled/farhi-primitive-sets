import BetaContinuation

/- Filter -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

def rays : Set ℂ := {w | w ≠ 0 ∧ ∃ θ ∈ Icc (-angle) angle, w = polar ‖w‖ θ}
def F := 𝓝[rays] (0:ℂ)
def R (w : ℂ) := Rlog ‖w‖
def v (w : ℂ) := w*Complex.log w
def size (τ : ℝ) (w : ℂ) := ‖w‖^2*Transfer.factor τ (R w)

theorem punct : ∀ᶠ w in F, w ≠ 0 ∧ ∃ θ ∈ Icc (-angle) angle, w = polar ‖w‖ θ :=
  self_mem_nhdsWithin
theorem zero : Tendsto (fun w : ℂ => w) F (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem small : Tendsto (fun w : ℂ => ‖w‖) F (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using zero.norm,punct.mono fun _ hw => norm_pos_iff.mpr hw.1⟩

theorem R_eq (w : ℂ) : R w = -log ‖w‖ := by rw [R,Rlog,one_div,log_inv]

theorem large : ∀ᶠ w in F, 1 ≤ R w := by
  filter_upwards [(tendsto_log_nhdsGT_zero.comp small).eventually (eventually_le_atBot (-1))] with w hw
  rw [R_eq]
  exact le_neg.mpr hw

theorem log_norm : ∀ᶠ w in F, ‖Complex.log w‖ ≤ (1+π)*R w := by
  filter_upwards [punct,large] with w hw hr
  obtain ⟨hn,θ,_,he⟩ := hw
  have hp := norm_pos_iff.mpr hn
  rw [R_eq] at hr
  have hh := log_size hp (by linarith) θ
  rw [Principal.l,sub_sub_cancel,norm_neg,← he] at hh
  exact hh

theorem decay (k : ℕ) : Tendsto (fun w => ‖w‖*(R w)^k) F (𝓝 0) := by
  have h := ((PoleProof.small_log k).comp small).abs
  simp only [abs_zero] at h
  apply h.congr'
  filter_upwards [large] with w hw
  rw [R_eq] at hw ⊢
  simp only [Function.comp_apply,abs_mul,abs_pow,abs_norm,abs_of_neg (by linarith : log ‖w‖ < 0)]

theorem vanishes : Tendsto v F (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun w => (1+π)*(‖w‖*R w))
  · filter_upwards [log_norm] with w hw
    rw [v,norm_mul]
    linarith only [mul_le_mul_of_nonneg_left hw (norm_nonneg w)]
  · simpa only [pow_one,mul_zero] using (decay 1).const_mul (1+π)
end Farhi.Paper.Final
end

/- Orders -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

def Err (τ : ℝ) (f : ℂ → ℂ) := f =O[F] size τ

theorem squeeze (hτ : 0 ≤ τ) :
    ∀ᶠ w in F, ‖w‖^2*R w ≤ size τ w ∧ 0 ≤ size τ w := by
  filter_upwards [large] with w hw
  have hl := log_nonneg hw
  have hp : 0 < R w := by linarith
  unfold size Transfer.factor
  exact ⟨mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right
    (by positivity))) (sq_nonneg _),by positivity⟩

theorem tiny (hτ : 0 ≤ τ) : Tendsto (size τ) F (𝓝 0) := by
  apply squeeze_zero' ((squeeze hτ).mono fun _ h => h.2)
    (g := fun w => ‖w‖*(‖w‖*R w)+τ*(‖w‖*(‖w‖*R w^2))) 
  · filter_upwards [large] with w hw
    have hp : 0 < R w := by linarith
    have he := log_le_sub_one_of_pos hp
    unfold size Transfer.factor
    linarith only [mul_le_mul_of_nonneg_left (by linarith : log (R w) ≤ R w)
      (show 0 ≤ τ*‖w‖^2*R w by positivity)]
  · have hz : Tendsto (fun w : ℂ => ‖w‖) F (𝓝 0) := by simpa using zero.norm
    simpa only [pow_one,mul_zero,add_zero] using
      (hz.mul (decay 1)).add ((hz.mul (decay 2)).const_mul τ)

theorem square (hτ : 0 ≤ τ) : Err τ (fun w => w^2) := by
  apply IsBigO.of_bound 1
  filter_upwards [squeeze hτ,large] with w hs hr
  rw [norm_pow,one_mul,Real.norm_of_nonneg hs.2]
  exact (le_mul_of_one_le_right (sq_nonneg _) hr).trans hs.1

theorem mixed (hτ : 0 ≤ τ) : Err τ (fun w => w*v w) := by
  apply IsBigO.of_bound (1+π)
  filter_upwards [squeeze hτ,log_norm] with w hs hl
  rw [v,norm_mul,norm_mul,Real.norm_of_nonneg hs.2]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left hs.1 (show (0:ℝ) ≤ 1+π by positivity)]

theorem cube (hτ : 0 ≤ τ) : Err τ (fun w => (v w)^3) := by
  apply IsBigO.of_bound ((1+π)^3)
  filter_upwards [squeeze hτ,log_norm,(decay 2).eventually (gt_mem_nhds zero_lt_one)]
    with w hs hl he
  rw [v,norm_pow,norm_mul,Real.norm_of_nonneg hs.2]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl (norm_nonneg w)) 3).trans
  have h : ‖w‖^3*R w^3 ≤ size τ w := by
    apply le_trans _ hs.1
    have hp : 0 ≤ R w := by
      by_contra! hn
      linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1+π) hn,norm_nonneg (Complex.log w)]
    linarith only [mul_le_mul_of_nonneg_right (show ‖w‖*R w^2 < 1 from he).le
      (by positivity : 0 ≤ ‖w‖^2*R w)]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+π)^3)]
end Farhi.Paper.Final
end

/- JetRules -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

def poly (a b c d w : ℂ) := a+b*v w+c*w+d*v w^2
def Jet (τ : ℝ) (f : ℂ → ℂ) (a b c d : ℂ) :=
  (fun w => f w-poly a b c d w) =O[F] size τ

theorem Err.by_mul (hf : Err τ f) (hg : Tendsto g F (𝓝 e)) :
    Err τ (fun w => f w*g w) := by
  unfold Err at *
  simpa only [mul_one] using hf.mul (hg.isBigO_one ℝ)

theorem poly_lim : Tendsto (poly a b₁ c d₁) F (𝓝 a) := by
  simpa only [poly,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero] using
    (((vanishes.const_mul b₁).const_add a).add (zero.const_mul c)).add ((vanishes.pow 2).const_mul d₁)

theorem Jet.lim (hf : Jet τ f a b₁ c d₁) (hτ : 0 ≤ τ) : Tendsto f F (𝓝 a) := by
  unfold Jet at hf
  simpa only [sub_add_cancel,zero_add] using
    (hf.trans_tendsto (tiny hτ)).add (poly_lim (a := a) (b₁ := b₁) (c := c) (d₁ := d₁))

theorem Jet.congr (hf : Jet τ f a b₁ c d₁) (he : f =ᶠ[F] g) : Jet τ g a b₁ c d₁ := by
  unfold Jet at *
  exact hf.congr' (he.sub EventuallyEq.rfl) EventuallyEq.rfl

theorem Jet.add (hf : Jet τ f a b₁ c d₁) (hg : Jet τ g e h i j) :
    Jet τ (fun w => f w+g w) (a+e) (b₁+h) (c+i) (d₁+j) := by
  unfold Jet poly at *
  apply (hf.add hg).congr' _ EventuallyEq.rfl
  filter_upwards with w; ring

theorem Jet.sub (hf : Jet τ f a b₁ c d₁) (hg : Jet τ g e h i j) :
    Jet τ (fun w => f w-g w) (a-e) (b₁-h) (c-i) (d₁-j) := by
  unfold Jet poly at *
  apply (hf.sub hg).congr' _ EventuallyEq.rfl
  filter_upwards with w; ring

theorem Jet.smul (k : ℂ) (hf : Jet τ f a b₁ c d₁) :
    Jet τ (fun w => k*f w) (k*a) (k*b₁) (k*c) (k*d₁) := by
  unfold Jet poly at *
  apply (hf.const_mul_left k).congr' _ EventuallyEq.rfl
  filter_upwards with w; ring

theorem Err.jet (he : Err τ f) : Jet τ f 0 0 0 0 := by simpa [Jet,poly] using he
theorem const_jet (τ : ℝ) (a : ℂ) : Jet τ (fun _ => a) a 0 0 0 := by
  simp [Jet,poly]; exact isBigO_zero _ _
theorem w_jet (τ : ℝ) : Jet τ (fun w => w) 0 0 1 0 := by simp [Jet,poly]; exact isBigO_zero _ _
theorem v_jet (τ : ℝ) : Jet τ v 0 1 0 0 := by simp [Jet,poly]; exact isBigO_zero _ _
end Farhi.Paper.Final
end

/- JetMul -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem Jet.mul (hf : Jet τ f a b₁ c d₁) (hg : Jet τ g e h i j) (hτ : 0 ≤ τ) :
    Jet τ (fun w => f w*g w) (a*e) (a*h+b₁*e) (a*i+c*e) (a*j+d₁*e+b₁*h) := by
  have h1 := Err.by_mul (show Err τ _ from hf) (hg.lim hτ)
  have h2 := Err.by_mul (show Err τ _ from hg)
    (poly_lim (a := a) (b₁ := b₁) (c := c) (d₁ := d₁))
  have h3 := square hτ
  have h4 := mixed hτ
  have h5 := cube hτ
  have h6 := h4.by_mul vanishes
  have h7 := h5.by_mul vanishes
  unfold Jet at *
  unfold Err at *
  have he := ((((h1.add h2).add (h3.const_mul_left (c*i))).add (h4.const_mul_left (b₁*i+c*h))).add
    (h5.const_mul_left (b₁*j+d₁*h))).add
      ((h6.const_mul_left (c*j+d₁*i)).add (h7.const_mul_left (d₁*j)))
  apply he.congr' _ EventuallyEq.rfl
  filter_upwards with w
  unfold poly; ring

theorem analytic_jet (hτ : 0 ≤ τ) (hf : AnalyticAt ℂ f 0) :
    Jet τ f (f 0) 0 (deriv f 0) 0 := by
  obtain ⟨r,hr,hD⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball (0:ℂ) r) :=
    fun _ hz => (hD hz).differentiableAt.differentiableWithinAt
  have hs := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) hr)).mpr hd
  have h₂ := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) hr)).mpr hs
  have ht := (h₂.differentiableAt (ball_mem_nhds _ hr)).continuousAt.tendsto.comp zero
  have h := (square hτ).by_mul ht
  unfold Jet poly
  unfold Err at h
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [punct] with w hw
  simp only [Function.comp_apply,Cauchy.dslope_zero _ hw.1,dslope_same,zero_mul,add_zero]
  field_simp [hw.1]
  ring
end Farhi.Paper.Final
end

/- ExpJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem exp_series (hτ : 0 ≤ τ) (hf : Jet τ f 0 b₁ c d₁) :
    Jet τ (fun w => Complex.exp (f w)) 1 b₁ c (d₁+(1/2)*b₁*b₁) := by
  have hcube : Jet τ (fun w => f w^3) 0 0 0 0 := by
    simpa only [zero_mul,mul_zero,zero_add,add_zero,pow_succ,pow_zero,one_mul] using
      ((hf.mul hf hτ).mul hf hτ)
  have he : Err τ (fun w => Complex.exp (f w)-(1+f w+(1/2)*(f w*f w))) := by
    have hi : Err τ (fun w => f w^3) := by simpa [Jet,poly] using hcube
    apply IsBigO.trans _ (show (fun w => f w^3) =O[F] size τ from hi)
    apply IsBigO.of_bound 1
    filter_upwards [(hf.lim hτ).norm.eventually (gt_mem_nhds
      (by simp : ‖(0:ℂ)‖ < 1))] with w hw
    have hh := Complex.exp_bound (show ‖f w‖ ≤ 1 from le_of_lt hw) (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    rw [one_mul,norm_pow,show (1:ℂ)/2*(f w*f w) = f w^2/2 by ring]
    exact hh.trans (by nlinarith [show 0 ≤ ‖f w‖^3 by positivity])
  have h := (((const_jet τ 1).add hf).add ((hf.mul hf hτ).smul (1/2))).add he.jet
  simp only [zero_mul,mul_zero,zero_add,add_zero,mul_assoc,add_sub_cancel] at h ⊢
  exact h

theorem local_analytic {r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℂ, ‖w‖ < r → DifferentiableAt ℂ f w) : AnalyticAt ℂ f 0 := by
  have hg : DifferentiableOn ℂ f (ball 0 r) :=
    fun w hw => (hf w (by simpa using hw)).differentiableWithinAt
  exact hg.analyticOnNhd isOpen_ball _ (mem_ball_self hr)

def betaReg (w : ℂ) := Complex.exp (v w-w*off w)*pair w

theorem off_zero : off 0 = ((log (2*b):ℝ):ℂ) := by
  rw [off,q,Complex.ofReal_log (by have := b_pos; positivity)]
  push_cast; congr 1; ring

theorem beta_jet (hτ : 0 ≤ τ) :
    Jet τ betaReg 1 1 (-((log (2*b):ℝ):ℂ)) (1/2) := by
  have hp := analytic_jet hτ (local_analytic (by norm_num : (0:ℝ)<1/2) (fun _ h => pair_diff h))
  rw [pair_one,pair_stationary.deriv] at hp
  have ho := analytic_jet hτ (local_analytic (by norm_num : (0:ℝ)<1/2) (fun _ h => off_diff h))
  rw [off_zero] at ho
  have hv := (v_jet τ).sub ((w_jet τ).mul ho hτ)
  simp only [zero_mul,zero_add,one_mul,sub_zero,zero_sub,add_zero] at hv
  simpa [betaReg] using (exp_series hτ hv).mul hp hτ
end Farhi.Paper.Final
end

/- EulerJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem reflect_disk (hw : ‖w‖ < 1/2) : 2-w ∈ disk := by
  rw [disk,mem_ball,dist_zero_right]
  linarith [norm_sub_le (2:ℂ) w,show ‖(2:ℂ)‖ = 2 by norm_num]

theorem shift_diff (hf : DifferentiableOn ℂ f disk) : AnalyticAt ℂ (fun w => f (2-w)) 0 :=
  local_analytic (by norm_num : (0:ℝ)<1/2) fun w hw =>
    (hf.differentiableAt (isOpen_ball.mem_nhds (reflect_disk hw))).comp w
      (differentiableAt_id.const_sub 2)

theorem agree (hx : x ∈ Icc (1:ℝ) 2) : Slope.P x = (Paper.P x:ℂ) := by
  rw [Slope.P,Disk.real_e hx.2 le_rfl,Disk.real_start hx]

theorem P2_complex : Slope.P 2 = (P2:ℂ) := by
  simpa [P2] using agree (right_mem_Icc.mpr (by norm_num : (1:ℝ) ≤ 2))

theorem P2_deriv : HasDerivAt Slope.P ((deriv Paper.P 2:ℝ):ℂ) 2 := by
  have hz : ((2:ℝ):ℂ) ∈ disk := by norm_num [disk,mem_ball]
  have h := (analytic_P.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hr := AtEquality.P_derivative.differentiableAt.hasDerivAt.ofReal_comp
  have ht := (h.comp_ofReal.hasDerivWithinAt (s := Icc (1:ℝ) 2)).congr
    (f₁ := fun x => (Paper.P x:ℂ)) (fun _ hx => (agree hx).symm) (by simpa using P2_complex.symm)
  have hu : UniqueDiffWithinAt ℝ (Icc (1:ℝ) 2) 2 :=
    uniqueDiffOn_Icc (by norm_num : (1:ℝ) < 2) _ (by norm_num)
  have he := (ht.derivWithin hu).symm.trans (hr.hasDerivWithinAt.derivWithin hu)
  rw [he,Complex.ofReal_ofNat] at h
  exact h

theorem P_jet (hτ : 0 ≤ τ) :
    Jet τ (fun w => Slope.P (2-w)) (P2:ℂ) 0 (-((deriv Paper.P 2:ℝ):ℂ)) 0 := by
  have hh := analytic_jet hτ (shift_diff analytic_P)
  have hd : HasDerivAt Slope.P ((deriv Paper.P 2:ℝ):ℂ) (2-0) := by simpa using P2_deriv
  have he : HasDerivAt (fun w => Slope.P (2-w)) (-((deriv Paper.P 2:ℝ):ℂ)) 0 := by
    simpa only [mul_neg,mul_one] using hd.comp 0 ((hasDerivAt_id' (0:ℂ)).const_sub 2)
  rw [he.deriv,sub_zero,P2_complex] at hh
  exact hh
end Farhi.Paper.Final
end

/- CutJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Final
open Wide Slope Transfer Model BetaSector
variable {z w : ℂ} {u x y s t r δ θ τ β : ℝ} {f g : ℂ → ℂ} {a b₁ c d₁ e h i j : ℂ}

theorem small_dom (hd : 0 < δ) : ∀ᶠ w in F, w ∈ dom δ := by
  filter_upwards [punct,zero.eventually (ball_mem_nhds _ (by positivity : 0 < δ/4))]
    with w hw hb
  refine ⟨hb,?_⟩
  obtain ⟨hn,θ,ha,he⟩ := hw
  have hg : angle < π := by unfold angle; linarith [pi_pos]
  have hs := Cauchy.slit_polar (norm_pos_iff.mpr hn)
    (show θ ∈ Ioo (-π) π from ⟨by linarith [ha.1],by linarith [ha.2]⟩)
  rwa [← he] at hs

theorem q_jet (τ : ℝ) :
    Jet τ (fun w => q (2-w)) (b:ℂ) 0 (-(b:ℂ)/2) 0 := by
  have h := ((const_jet τ (b:ℂ)).sub ((w_jet τ).smul ((b:ℂ)/2)))
  simp only [mul_zero,mul_one,sub_zero,zero_sub,neg_div] at h ⊢
  apply h.congr
  filter_upwards with w; unfold q; ring

theorem small_jet (hτ : 0 ≤ τ) (hd : cutoff δ) (hu : δ < 1/2) :
    Jet τ (fun w => w^3*smallPart δ (2-w)) ((-4*b:ℝ):ℂ) ((-4*b:ℝ):ℂ)
      ((2*b+4*b*log (2*b):ℝ):ℂ) ((-2*b:ℝ):ℂ) := by
  have ht := ((tail_analytic hd.1.1 hu).1.differentiableAt
    (ball_mem_nhds _ (by have := hd.1.1; positivity : 0 < δ/4))).continuousAt.tendsto.comp zero
  have he := ((square hτ).by_mul ht).jet.smul (1/2)
  have hf := ((q_jet τ).mul ((beta_jet hτ).sub he) hτ).smul (-4)
  refine Jet.congr (f := fun w => -4*(q (2-w)*(betaReg w-(1/2)*(w^2*tail δ w)))) ?_ ?_
  · convert hf using 1 <;> push_cast <;> ring
  · filter_upwards [small_dom hd.1.1] with w hw
    have hn := Complex.slitPlane_ne_zero hw.2
    rw [small_eq hd hu hw,betaReg,beta,v,mul_sub w]
    field_simp
    ring
end Farhi.Paper.Final
end

#print axioms Farhi.Paper.Final.punct
#print axioms Farhi.Paper.Final.zero
#print axioms Farhi.Paper.Final.small
#print axioms Farhi.Paper.Final.R_eq
#print axioms Farhi.Paper.Final.large
#print axioms Farhi.Paper.Final.log_norm
#print axioms Farhi.Paper.Final.decay
#print axioms Farhi.Paper.Final.vanishes
#print axioms Farhi.Paper.Final.squeeze
#print axioms Farhi.Paper.Final.tiny
#print axioms Farhi.Paper.Final.square
#print axioms Farhi.Paper.Final.mixed
#print axioms Farhi.Paper.Final.cube
#print axioms Farhi.Paper.Final.Err.by_mul
#print axioms Farhi.Paper.Final.poly_lim
#print axioms Farhi.Paper.Final.Jet.lim
#print axioms Farhi.Paper.Final.Jet.congr
#print axioms Farhi.Paper.Final.Jet.add
#print axioms Farhi.Paper.Final.Jet.sub
#print axioms Farhi.Paper.Final.Jet.smul
#print axioms Farhi.Paper.Final.Err.jet
#print axioms Farhi.Paper.Final.const_jet
#print axioms Farhi.Paper.Final.w_jet
#print axioms Farhi.Paper.Final.v_jet
#print axioms Farhi.Paper.Final.Jet.mul
#print axioms Farhi.Paper.Final.analytic_jet
#print axioms Farhi.Paper.Final.exp_series
#print axioms Farhi.Paper.Final.local_analytic
#print axioms Farhi.Paper.Final.off_zero
#print axioms Farhi.Paper.Final.beta_jet
#print axioms Farhi.Paper.Final.reflect_disk
#print axioms Farhi.Paper.Final.shift_diff
#print axioms Farhi.Paper.Final.agree
#print axioms Farhi.Paper.Final.P2_complex
#print axioms Farhi.Paper.Final.P2_deriv
#print axioms Farhi.Paper.Final.P_jet
#print axioms Farhi.Paper.Final.small_dom
#print axioms Farhi.Paper.Final.q_jet
#print axioms Farhi.Paper.Final.small_jet
