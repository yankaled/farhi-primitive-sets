import Paper.Claims
import Paper.Moments

/- Taylor -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

/- In the scaled variable u, write z = log u, y = log L, and h = y-z. -/
def target (β d K B h : ℝ) := 2*b*(h-log h) + β + (d*log h-K)/h - B/h^2

def approx (β d K y z : ℝ) :=
  2*b*(y-log y)+β+d*(log y/y)-K/y + (2*b/y-2*b)*z

def scale (d y : ℝ) := 1 + |d| * log y

theorem scale_pos (d : ℝ) (hy : 1 ≤ y) : 1 ≤ scale d y :=
  le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (log_nonneg hy))

theorem taylor_log (hy : 1 ≤ y) (hh : 1 ≤ h) (he : h = y-z) :
    |y^2 * (log y-log h-z/y)| ≤ (1+|z|)^3 := by
  have ha : 0 < y := by linarith
  have hb : 0 < h := by linarith
  have hl := log_le_sub_one_of_pos (div_pos ha hb)
  have hl' := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at hl
  rw [log_div hb.ne' ha.ne'] at hl'
  have hrs : y/h ≤ 1+|z| := by
    rw [div_le_iff₀ hb]
    nlinarith [le_abs_self z,abs_nonneg z]
  rw [abs_of_nonneg]
  · calc
      _ ≤ y^2 * ((y/h-1)-z/y) := by gcongr
      _ = y/h*z^2 := by rw [show z = y-h by linarith]; field_simp
      _ ≤ (1+|z|)*(1+|z|)^2 := by
        apply mul_le_mul hrs _ (sq_nonneg _) (by positivity)
        nlinarith [abs_nonneg z,sq_abs z]
      _ = _ := by ring
  · apply mul_nonneg (sq_nonneg _)
    have hf : h/y-1 = -(z/y) := by rw [he]; field_simp; ring
    linarith

theorem log_diff (hy : 1 ≤ y) (hh : 1 ≤ h) (he : h = y-z) :
    |y * (log y - log h)| ≤ (1+|z|)^2 := by
  have ha : 0 < y := by linarith
  have hb : 0 < h := by linarith
  have hl := log_le_sub_one_of_pos (div_pos ha hb)
  have hl' := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at hl
  rw [log_div hb.ne' ha.ne'] at hl'
  have hrs : y/h ≤ 1+|z| := by
    rw [div_le_iff₀ hb]
    nlinarith [le_abs_self z,abs_nonneg z]
  apply abs_le.mpr
  constructor
  · have hn : y*(h/y-1) = -z := by field_simp; linarith
    nlinarith [neg_abs_le z,abs_nonneg z,sq_nonneg z]
  · calc
      _ ≤ y*(y/h-1) := by gcongr
      _ = y/h*z := by field_simp; rw [he]; ring
      _ ≤ (1+|z|)*(1+|z|) := by
        apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self z) (div_nonneg ha.le hb.le))
        gcongr; linarith
      _ = _ := by ring

theorem taylor_ratio (hy : 1 ≤ y) (hh : 1 ≤ h) (he : h = y-z) :
    |y^2*(log h/h-log y/y)| ≤ (1+log y)*(1+|z|)^3 := by
  have ha : 0 < y := by linarith
  have hb : 0 < h := by linarith
  have hq : y/h ≤ 1+|z| := by
    rw [div_le_iff₀ hb]
    nlinarith [le_abs_self z,abs_nonneg z]
  have hl := log_nonneg hy
  rw [show y^2*(log h/h-log y/y) =
      y/h * (z*log y - y*(log y-log h)) by field_simp; rw [show z = y-h by linarith]; ring,
    abs_mul,abs_of_pos (div_pos ha hb)]
  calc
    _ ≤ (1+|z|) * (|z*log y| + |y*(log y-log h)|) := by
      exact mul_le_mul hq (abs_sub _ _) (abs_nonneg _) (by positivity)
    _ ≤ (1+|z|) * ((1+|z|)^2*log y + (1+|z|)^2) := by
      rw [abs_mul,abs_of_nonneg hl]
      have hu := log_diff hy hh he
      have hz : |z| ≤ (1+|z|)^2 := by nlinarith [abs_nonneg z]
      gcongr
    _ = _ := by ring
end Farhi.Paper.Laplace
end

/- Retained -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def localC (d K B : ℝ) := 2*b+(1+|d|)+|K|+|B|

theorem local_pos (d K B : ℝ) : 0 ≤ localC d K B := by
  have := b_pos; unfold localC; positivity

theorem retained (β d K B : ℝ) (hy : 1 ≤ y) (hh : 1 ≤ h) (he : h = y-z) :
    |y^2*(target β d K B h - approx β d K y z)| ≤
      localC d K B * scale d y * (1+|z|)^3 := by
  let Z := 1+|z|
  have hZ : 1 ≤ Z := le_add_of_nonneg_right (abs_nonneg z)
  have hp : 0 < Z := by linarith
  have ha : 0 < y := by linarith
  have hb : 0 < h := by linarith
  have hq : y/h ≤ Z := by
    rw [div_le_iff₀ hb]; unfold Z; nlinarith [le_abs_self z,abs_nonneg z]
  have hs := scale_pos d hy
  have hs' : 0 ≤ scale d y := by linarith
  have h1 : |2*b * (y^2*(log y-log h-z/y))| ≤ 2*b*scale d y*Z^3 := by
    rw [abs_mul,abs_of_pos (by have := b_pos; positivity : 0 < 2*b)]
    exact mul_le_mul (le_mul_of_one_le_right (by have := b_pos; positivity) hs)
      (taylor_log hy hh he) (abs_nonneg _) (by have := b_pos; positivity)
  have h2 : |d*(y^2*(log h/h-log y/y))| ≤ (1+|d|)*scale d y*Z^3 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (taylor_ratio hy hh he) (abs_nonneg d)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold scale
    nlinarith [mul_nonneg (sq_nonneg |d|) (log_nonneg hy)]
  have h3 : |K*(y/h*z)| ≤ |K| * scale d y*Z^3 := by
    rw [abs_mul,abs_mul,abs_of_pos (div_pos ha hb),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
    calc
      _ ≤ Z*Z := mul_le_mul hq (by unfold Z; linarith) (abs_nonneg _) hp.le
      _ ≤ Z^3 := by nlinarith [mul_le_mul_of_nonneg_right hZ (sq_nonneg Z)]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hs
  have h4 : |B*(y/h)^2| ≤ |B| * scale d y*Z^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (y/h)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg B)
    exact (pow_le_pow_left₀ (by positivity) hq 2).trans
      ((pow_le_pow_right₀ hZ (by decide : 2 ≤ 3)).trans (le_mul_of_one_le_left (by positivity) hs))
  have hx : y^2*(target β d K B h - approx β d K y z) =
      2*b * (y^2*(log y-log h-z/y)) + d*(y^2*(log h/h-log y/y)) -
        K*(y/h*z) - B*(y/h)^2 := by
    unfold target approx
    rw [show z = y-h by linarith]
    field_simp
    ring
  rw [hx]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_)
  unfold localC Z; ring
end Farhi.Paper.Laplace
end

/- Outside -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def tailC (β d K c : ℝ) := 2*b*c+|β|+|d|+|K|+2*b

theorem tail_pos (β d K : ℝ) (hc : 1 ≤ c) : 0 ≤ tailC β d K c := by
  have := b_pos; have hc' : 0 < c := by linarith
  unfold tailC; positivity

theorem outside (β d K : ℝ) (hy : 1 ≤ y) (hc : 1 ≤ c) (ht : y ≤ c*z) :
    |y^2 * approx β d K y z| ≤ c^2 * tailC β d K c * (1+|z|)^3 := by
  have hb := b_pos
  have ha : 0 < y := by linarith
  have hc' : 0 < c := by linarith
  have hl := log_nonneg hy
  have hl' := log_le_sub_one_of_pos ha
  have hz : 1 ≤ 1+|z| := by simp
  have ht' : y ≤ c*(1+|z|) := ht.trans (mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self z]) hc'.le)
  have h1 : |2*b*(y-log y)| ≤ 2*b*c*(1+|z|) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith)),mul_assoc (2*b)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : |d*(log y/y)| ≤ |d| * (1+|z|) := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hl ha.le)]
    exact mul_le_mul_of_nonneg_left (((div_le_one ha).mpr (by linarith)).trans hz) (abs_nonneg _)
  have h3 : |K/y| ≤ |K| * (1+|z|) := by
    rw [abs_div,abs_of_pos ha]
    exact (div_le_self (abs_nonneg _) hy).trans (le_mul_of_one_le_right (abs_nonneg _) hz)
  have h4 : |(2*b/y-2*b)*z| ≤ 2*b*(1+|z|) := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (div_le_self (by positivity) hy))]
    exact mul_le_mul (by linarith [show 0 < 2*b/y by positivity]) (by linarith) (abs_nonneg _)
      (by positivity)
  have he : |approx β d K y z| ≤ tailC β d K c * (1+|z|) := by
    unfold approx
    have hb' := le_mul_of_one_le_right (abs_nonneg β) hz
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 hb')) h2))
      h3)) h4).trans_eq ?_)
    unfold tailC; ring
  rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
  exact (mul_le_mul (pow_le_pow_left₀ ha.le ht' 2) he (abs_nonneg _) (sq_nonneg _)).trans_eq
    (by ring)

/-- Fraction of the logarithmic span used as a cutoff. -/
def mult (ρ : ℝ) := 2 + (1-ρ)⁻¹

theorem mult_ge (hρ : ρ < 1) : 1 ≤ mult ρ := by
  unfold mult
  linarith [inv_pos.mpr (sub_pos.mpr hρ)]

theorem discarded (hρ : ρ < 1) (hy : 1 ≤ y) (hy' : -2*log r ≤ y)
    (hd : ¬ (y-z > -log r ∧ ρ*y ≤ y-z)) : y ≤ mult ρ * z := by
  have hi := sub_pos.mpr hρ
  unfold mult
  push Not at hd
  by_cases h : y-z > -log r
  · have hq : (1-ρ)*y < z := by linarith [hd h]
    have hz := lt_trans (mul_pos hi (by linarith : 0 < y)) hq
    have he : y < (1-ρ)⁻¹*z := by rwa [lt_inv_mul_iff₀ hi]
    linarith
  · have hz : 0 < z := by linarith
    nlinarith [mul_pos (inv_pos.mpr hi) hz]

theorem tail_exp (hu : 0 < u) (hy : 1 ≤ y) (ht : y ≤ c * log u) :
    y^2 * exp y ≤ u^(3*c) := by
  have hl := add_one_le_exp y
  calc
    _ ≤ (exp y)^2 * exp y := by gcongr; linarith
    _ = exp (3*y) := by rw [sq,← exp_add,← exp_add]; congr 1; ring
    _ ≤ _ := by rw [rpow_def_of_pos hu]; apply exp_le_exp.mpr; linarith
end Farhi.Paper.Laplace
end

/- Major -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def logs (u : ℝ) := u * (1+|log u|)^3

theorem logs_bound (hu : 0 < u) : logs u ≤ 6*exp 1 + 8*u^4 := by
  unfold logs
  rcases le_total u 1 with h|h
  · rw [abs_of_nonpos (log_nonpos hu.le h)]
    have hx := pow_div_factorial_le_exp _ (by linarith [log_nonpos hu.le h] : 0 ≤ 1 + -log u) 3
    rw [exp_add,exp_neg,exp_log hu] at hx
    norm_num [Nat.factorial] at hx
    field_simp at hx
    linarith [show 0 < u^4 by positivity]
  · rw [abs_of_nonneg (log_nonneg h)]
    have ha : 1+log u ≤ 2*u := by linarith [log_le_sub_one_of_pos hu]
    calc
      _ ≤ u*(2*u)^3 := by gcongr; linarith [log_nonneg h]
      _ ≤ _ := by linarith [exp_pos 1]

def major (C c u : ℝ) := exp (-u)*(u^(3*c) + C * logs u)

theorem moment_integrable {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => exp (-u) * u^a) (Ioi 0) := by
  have h := GammaIntegral_convergent (show 0 < a+1 by linarith)
  simpa only [add_sub_cancel_right] using h

theorem logs_integrable : IntegrableOn (fun u : ℝ => exp (-u)*logs u) (Ioi 0) := by
  have hm : IntegrableOn (fun u : ℝ => exp (-u)*u^4) (Ioi 0) := by
    simpa using (moment_integrable (a := 4) (by norm_num))
  have hg := ((integrableOn_exp_neg_Ioi 0).mul_const (6*exp 1)).add (hm.const_mul 8)
  refine Integrable.mono' hg (by unfold logs; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold logs; positivity)]
  exact (mul_le_mul_of_nonneg_left (logs_bound hu') (exp_pos _).le).trans_eq (by simp only [Pi.add_apply]; ring)

theorem major_int (C : ℝ) (hc : 1 ≤ c) : IntegrableOn (major C c) (Ioi 0) := by
  have h := (moment_integrable (show 0 ≤ 3*c by linarith)).add (logs_integrable.const_mul C)
  apply h.congr_fun _ measurableSet_Ioi
  intro u _
  simp only [major,Pi.add_apply]
  ring

theorem exp_moment : (∫ u : ℝ in Ioi 0, exp (-u)*u) = 1 := by
  simpa [show (2:ℝ)-1=1 by norm_num] using (Gamma_eq_integral (s := 2) (by norm_num)).symm

theorem exp_int : IntegrableOn (fun u : ℝ => exp (-u)*u) (Ioi 0) := by
  simpa using (moment_integrable (a := 1) (by norm_num))

theorem log_int : IntegrableOn (fun u : ℝ => u*(log u*exp (-u))) (Ioi 0) := by
  by_contra hn
  have h : (∫ u : ℝ in Ioi 0, u*(log u*exp (-u))) = 0 := integral_undef hn
  rw [moment_one,γ] at h
  linarith [eulerMascheroniConstant_lt_two_thirds]
end Farhi.Paper.Laplace
end

/- Error -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def kept (r ρ y u : ℝ) := y-log u > -log r ∧ ρ*y ≤ y-log u

open Classical in
def scaled (r ρ β d K B y u : ℝ) :=
  if kept r ρ y u then exp (-u) * (exp y + u*target β d K B (y-log u)) else 0

def model (β d K y u : ℝ) := exp (-u) * (exp y + u*approx β d K y (log u))

def err (r ρ β d K B y u : ℝ) :=
  y^2 * (scaled r ρ β d K B y u - model β d K y u)

def bigC (β d K B c : ℝ) := localC d K B + c^2*tailC β d K c

def bound (β d K B ρ : ℝ) := major (bigC β d K B (mult ρ)) (mult ρ)

theorem meas_scaled (r ρ β d K B y : ℝ) : Measurable (scaled r ρ β d K B y) := by
  have hs : MeasurableSet {u | kept r ρ y u} := by
    have h : Measurable (fun u => y-log u) := by fun_prop
    exact (measurableSet_lt measurable_const h).inter (measurableSet_le measurable_const h)
  unfold scaled
  apply Measurable.ite hs
  · unfold target; fun_prop
  · exact measurable_const

theorem err_bound (β d K B : ℝ) (hρ : ρ < 1) (hr : log r ≤ -1)
    (hy : 1 ≤ y) (hy' : -2*log r ≤ y) (hu : 0 < u) :
    |err r ρ β d K B y u| ≤ scale d y * bound β d K B ρ u := by
  let c := mult ρ
  let C := bigC β d K B c
  have hc : 1 ≤ c := mult_ge hρ
  have hs := scale_pos d hy
  have hs' : 0 ≤ scale d y := by linarith
  have hu' : 0 ≤ u^(3*c) := by positivity
  have h1 : localC d K B ≤ C := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (tail_pos β d K hc))
  have h2 : c^2*tailC β d K c ≤ C := le_add_of_nonneg_left (local_pos _ _ _)
  have h3 : 0 ≤ C := (local_pos _ _ _).trans h1
  have hv : 0 ≤ logs u := by unfold logs; positivity
  change _ ≤ scale d y * (exp (-u)*(u^(3*c)+C*logs u))
  by_cases h : kept r ρ y u
  · have hh : 1 ≤ y-log u := by have := h.1; linarith
    have hg := retained β d K B hy hh (z := log u) rfl
    rw [err,scaled,if_pos h,model,
      show y^2 * (exp (-u) * (exp y + u*target β d K B (y-log u)) -
        exp (-u) * (exp y + u*approx β d K y (log u))) =
        (exp (-u)*u) * (y^2*(target β d K B (y-log u)-approx β d K y (log u))) by ring,
      abs_mul,abs_of_pos (by positivity : 0 < exp (-u)*u)]
    calc
      _ ≤ (exp (-u)*u) * (C * scale d y * (1+|log u|)^3) :=
        mul_le_mul_of_nonneg_left (hg.trans (by gcongr)) (by positivity)
      _ = scale d y * (exp (-u)*(C*logs u)) := by unfold logs; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hu'
  · have hd := discarded hρ hy hy' (z := log u) h
    have hg := outside β d K hy hc hd
    have he := tail_exp hu hy hd
    rw [err,scaled,if_neg h,zero_sub,mul_neg,abs_neg,model,
      show y^2 * (exp (-u)*(exp y+u*approx β d K y (log u))) =
        exp (-u)*(y^2*exp y + u*(y^2*approx β d K y (log u))) by ring,
      abs_mul,abs_of_pos (exp_pos _)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hs)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_of_nonneg (by positivity : 0 ≤ y^2*exp y)]
    · rw [abs_mul,abs_of_pos hu,logs,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hg.trans (by gcongr)) hu.le
end Farhi.Paper.Laplace
end

/- Moments -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def prediction (β d K y : ℝ) :=
  2*b*(y-log y)+(β-shift)+d*(log y/y)+(shift-K)/y

theorem integrate_model (β d K y : ℝ) :
    IntegrableOn (model β d K y) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), model β d K y u) = exp y + prediction β d K y := by
  let a := 2*b*(y-log y)+β+d*(log y/y)-K/y
  let l := 2*b/y-2*b
  have hf : model β d K y = fun u =>
      exp (-u)*exp y + exp (-u)*u*a + (u*(log u*exp (-u)))*l := by
    funext u; unfold model approx a l; ring
  have h0 := (integrableOn_exp_neg_Ioi 0).mul_const (exp y)
  have h1 := exp_int.mul_const a
  have h2 := log_int.mul_const l
  rw [hf]
  refine ⟨(h0.add h1).add h2,?_⟩
  have h01 : Integrable (fun u => exp (-u)*exp y + exp (-u)*u*a)
      (volume.restrict (Ioi (0:ℝ))) := h0.add h1
  dsimp only
  rw [integral_add h01 h2,integral_add h0 h1,integral_mul_const,integral_mul_const,
    integral_mul_const,integral_exp_neg_Ioi,exp_moment,moment_one,neg_zero,exp_zero]
  unfold prediction a l shift; ring

def majorIntegral (β d K B ρ : ℝ) := ∫ u in Ioi (0:ℝ), bound β d K B ρ u

theorem integrate_error (β d K B : ℝ) (hρ : ρ < 1) (hr : log r ≤ -1)
    (hy : 1 ≤ y) (hy' : -2*log r ≤ y) :
    IntegrableOn (scaled r ρ β d K B y) (Ioi 0) ∧
    |y^2*((∫ u in Ioi (0:ℝ), scaled r ρ β d K B y u) - (exp y + prediction β d K y))| ≤
      scale d y * majorIntegral β d K B ρ := by
  have hg : IntegrableOn (bound β d K B ρ) (Ioi 0) := major_int _ (mult_ge hρ)
  have he : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖err r ρ β d K B y u‖ ≤
      scale d y * bound β d K B ρ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact err_bound β d K B hρ hr hy hy' hu
  obtain ⟨hm,hm'⟩ := integrate_model β d K y
  have hf := (meas_scaled r ρ β d K B y).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
  have hi : IntegrableOn (err r ρ β d K B y) (Ioi 0) :=
    (hg.const_mul _).mono' ((hf.sub hm.aestronglyMeasurable).const_mul _) he
  have hs : IntegrableOn (scaled r ρ β d K B y) (Ioi 0) := by
    have hn : y ≠ 0 := by linarith
    apply ((hi.div_const (y^2)).add hm).congr
    filter_upwards with u
    simp only [Pi.add_apply,err]
    field_simp
    ring
  refine ⟨hs,?_⟩
  have h := norm_integral_le_of_norm_le (hg.const_mul _) he
  rw [Real.norm_eq_abs] at h
  rw [← hm']
  simpa only [err,integral_const_mul,integral_sub hs hm,majorIntegral] using h
end Farhi.Paper.Laplace
end

/- Substitution -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def raw (ρ β d K B : ℝ) (n : ℕ) (t : ℝ) :=
  if ρ*Y n ≤ Odd.H t then exp (-L n*t)*(1+t*target β d K B (Odd.H t)) else 0

def transform (r ρ β d K B : ℝ) (n : ℕ) :=
  (∫ t in Ioo (0:ℝ) r, raw ρ β d K B n t) / n

theorem changing (ρ β d K B : ℝ) (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    (∫ u in Ioi (0:ℝ), scaled r ρ β d K B (Y n) u) =
    L n ^ 2 * (∫ t in Ioo (0:ℝ) r, raw ρ β d K B n t) := by
  have hl : 0 < L n := Farhi.log_pos hn
  have he : exp (Y n) = L n := exp_log hl
  let f := scaled r ρ β d K B (Y n)
  have hs := integral_comp_mul_left_Ioi f 0 hl
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at hs
  change (∫ u in Ioi (0:ℝ), f u) = _
  rw [← (eq_div_iff hl.ne').mp hs,show L n ^ 2 = L n * L n by ring,
    mul_assoc,mul_comm (L n) (L n * _),mul_comm (L n) (∫ t in Ioo (0:ℝ) r, raw ρ β d K B n t)]
  have hh : Ioi (0:ℝ) ∩ Iio r = Ioo 0 r := by ext; rfl
  rw [← hh,← setIntegral_indicator measurableSet_Iio]
  apply congrArg (· * L n)
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hx : Y n-log (L n*t) = Odd.H t := by
    rw [Y,log_mul hl.ne' ht'.ne',Odd.H]; ring
  have hy : Odd.H t > -log r ↔ t < r := by
    rw [Odd.H,gt_iff_lt,neg_lt_neg_iff,log_lt_log_iff ht' hr]
  dsimp only [f,scaled,kept]
  simp only [hx,hy,he,← neg_mul]
  by_cases ht'' : t < r
  · simp only [indicator_of_mem (show t ∈ Iio r from ht''),raw, and_iff_right ht'']
    split <;> ring
  · rw [indicator_of_notMem (show t ∉ Iio r from ht''),if_neg (fun h => ht'' h.1),zero_mul]

theorem normalized_error (ρ β d K B : ℝ) (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    normalized (transform r ρ β d K B) n =
    (∫ u in Ioi (0:ℝ), scaled r ρ β d K B (Y n) u) - exp (Y n) := by
  have hl : 0 < L n := Farhi.log_pos hn
  have hn' : 0 < n := by omega
  rw [changing _ _ _ _ _ hr hn,show exp (Y n) = L n from exp_log hl,normalized,transform]
  field_simp

theorem expansion (β d K B : ℝ) (hρ : ρ < 1) (hr : 0 < r) (hr' : log r ≤ -1) :
    ∀ᶠ n in atTop,
      |(Y n)^2*(normalized (transform r ρ β d K B) n - prediction β d K (Y n))| ≤
      scale d (Y n) * majorIntegral β d K B ρ := by
  filter_upwards [eventually_ge_atTop 2,Y_top.eventually (eventually_ge_atTop 1),
    Y_top.eventually (eventually_ge_atTop (-2*log r))] with n hn hy hy'
  rw [normalized_error _ _ _ _ _ hr hn,sub_sub]
  exact (integrate_error β d K B hρ hr' hy hy').2
end Farhi.Paper.Laplace
end

/- Scalar -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

theorem scale_small (d : ℝ) :
    Tendsto (fun n => scale d (Y n)/Y n) atTop (𝓝 0) := by
  have ha := (tendsto_const_nhds (x := (1:ℝ))).div_atTop Y_top
  have hb := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Y_top).const_mul |d|
  simpa only [scale,add_div,← mul_div_assoc,Function.comp_apply,id_eq,mul_zero,add_zero] using ha.add hb

theorem residual (β d K B : ℝ) (hρ : ρ < 1) (hr : 0 < r) (hr' : log r ≤ -1) :
    Tendsto (fun n => Y n * (normalized (transform r ρ β d K B) n -
      coeff (β-shift) d n)) atTop (𝓝 (shift-K)) := by
  let f := fun n => Y n * (normalized (transform r ρ β d K B) n - coeff (β-shift) d n)
  let M := majorIntegral β d K B ρ
  have ht : Tendsto (fun n => f n - (shift-K)) atTop (𝓝 0) := by
    have hl : Tendsto (fun n => scale d (Y n)/Y n*M) atTop (𝓝 0) := by
      simpa using (scale_small d).mul_const M
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [expansion β d K B hρ hr hr',Y_top.eventually (eventually_gt_atTop 0)]
      with n he hy
    have hi : Y n * (f n - (shift-K)) =
        Y n^2*(normalized (transform r ρ β d K B) n - prediction β d K (Y n)) := by
      unfold f prediction coeff; field_simp; ring
    rw [← hi,abs_mul,abs_of_pos hy] at he
    rw [Real.norm_eq_abs,div_mul_eq_mul_div,le_div_iff₀ hy,mul_comm]
    exact he
  simpa only [sub_add_cancel,zero_add] using ht.add_const (shift-K)

theorem test_eq (β d K : ℝ) (_hr : 0 < r) (hr' : log r ≤ -1) :
    test r β d K = transform r 0 β d K 0 := by
  funext n
  unfold test transform
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : 0 ≤ Odd.H t := by
    unfold Odd.H; linarith [log_lt_log ht.1 ht.2]
  simp [raw,target,ht']

theorem test_residual (β d K : ℝ) (hr : 0 < r) (hr' : log r ≤ -1) :
    Tendsto (fun n => Y n * (normalized (test r β d K) n -
      coeff (β-shift) d n)) atTop (𝓝 (shift-K)) := by
  rw [test_eq β d K hr hr']
  exact residual β d K 0 zero_lt_one hr hr'

theorem laplace (β : ℝ) (hr : 0 < r) (hr' : log r ≤ -1) :
    (fun n => normalized (test r β 0 0) n -
      (2*b*(Y n-log (Y n)) + β - shift + shift/Y n)) =O[atTop] (fun n => 1/(Y n)^2) := by
  rw [test_eq β 0 0 hr hr']
  apply IsBigO.of_bound (majorIntegral β 0 0 0 0)
  filter_upwards [expansion β 0 0 0 zero_lt_one hr hr',Y_top.eventually (eventually_gt_atTop 0)]
    with n he hy
  simp only [scale,abs_zero,zero_mul,add_zero,one_mul,prediction,sub_zero,← add_sub_assoc,
    abs_mul,abs_of_nonneg (sq_nonneg (Y n))] at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/Y n^2),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact he

theorem abel_comparison (β : ℝ) (hr : 0 < r) (hr' : log r ≤ -1) :
    Tendsto (fun n => normalized (test r β 0 0) n -
      2*b*(Y n-log (Y n))) atTop (𝓝 (β-shift)) := by
  have h := ((test_residual β 0 0 hr hr').div_atTop Y_top).add_const (β-shift)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [Y_top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [coeff,zero_mul,add_zero,mul_div_cancel_left₀ _ hn.ne']
  ring
end Farhi.Paper.Laplace
end

/- Truncate -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

variable {α K σ δ : ℝ}
theorem cutoff_iff (hs : 1 < σ) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    L n ≤ exp (σ * Odd.H t) ↔ σ⁻¹ * Y n ≤ Odd.H t := by
  rw [inv_mul_le_iff₀ (by linarith : 0 < σ),Y,log_le_iff_le_exp (show 0 < L n from Farhi.log_pos hn)]

theorem nonnegative (ha : 0 ≤ α) (hk : 0 ≤ K) (hs : 1 < σ) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 < t → 0 ≤ truncated α K σ n t := by
  have hp : 0 < σ := by linarith
  have hb := b_pos
  filter_upwards [eventually_ge_atTop 2,Y_top.eventually (eventually_ge_atTop σ),
    Y_top.eventually (eventually_ge_atTop (σ*((K-betaStar)/b)))] with n hn h1 h2 t ht
  rw [truncated]
  split
  next he =>
    have he' := (log_le_iff_le_exp (show 0 < L n from Farhi.log_pos hn)).mpr he
    change Y n ≤ _ at he'
    have hh : 1 ≤ Odd.H t := le_of_mul_le_mul_left (by rw [mul_one]; exact h1.trans he') hp
    have hy : 0 < Odd.H t := by linarith
    have hz : K-betaStar ≤ Odd.H t * b := (div_le_iff₀ hb).mp
      (le_of_mul_le_mul_left (h2.trans he') hp)
    have hl : log (Odd.H t) ≤ Odd.H t/2 := by
      have hx := log_le_sub_one_of_pos (half_pos hy)
      rw [log_div hy.ne' (by norm_num)] at hx
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hd := div_le_self hk (show 1 ≤ (Odd.H t)^2 by nlinarith)
    have he'' : 0 ≤ 2*b*(Odd.H t-log (Odd.H t))+betaStar+2*b*α*(log (Odd.H t)/Odd.H t)-
        K/(Odd.H t)^2 := by
      have hw := log_nonneg hh
      have hw' : 0 ≤ 2*b*α*(log (Odd.H t)/Odd.H t) := by positivity
      nlinarith
    unfold profile
    dsimp only
    positivity
  next => exact le_rfl

theorem trunc_eq (ha : 0 ≤ α) (hk : 0 ≤ K) (hs : 1 < σ) (δ : ℝ) :
    integralMass (truncated α K σ) δ =ᶠ[atTop]
      transform δ σ⁻¹ betaStar (2*b*α) 0 K := by
  filter_upwards [nonnegative ha hk hs,eventually_ge_atTop 2] with n h hn
  have hm : Measurable (truncated α K σ n) := by
    unfold truncated
    apply Measurable.ite
    · unfold Odd.H; apply measurableSet_le <;> fun_prop
    · unfold profile Odd.H; fun_prop
    · exact measurable_const
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 δ)] truncated α K σ n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using h t ht.1
  unfold integralMass weight transform
  rw [← integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  simp only [truncated,cutoff_iff hs hn,raw,profile,target,sub_zero]
  split
  · ring
  · simp

theorem scalar_estimate (ha : 0 ≤ α) (hk : 0 ≤ K) (hs : 1 < σ) (hd : 0 < δ)
    (hr : δ ≤ exp (-10000)) : ScalarEstimate α K σ δ := by
  have hr' : log δ ≤ -1 := by linarith [(log_le_iff_le_exp hd).mpr hr]
  have hc : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hl := residual betaStar (2*b*α) 0 K hc hd hr'
  rw [sub_zero,← constants] at hl
  refine hl.congr' ?_
  filter_upwards [trunc_eq ha hk hs δ] with n hn
  simp only [normalized,hn]
end Farhi.Paper.Laplace
end

/- Reduced -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
open scoped ENNReal
namespace Farhi.Paper.Laplace
variable {y z h u r c ρ : ℝ}

def ExitBound (α : ℝ) := ∃ K σ δ : ℝ, 0 ≤ K ∧ 1 < σ ∧ 0 < δ ∧ δ ≤ exp (-10000) ∧
    LocalEstimate α K σ δ

def Pole (β : ℝ) := ∃ r : ℝ, 0 < r ∧ log r ≤ -1 ∧
    Tendsto (fun z : ℝ => (2-z)^2 * abelSum (sequence (test r β 0 0)) z)
      (𝓝[<] 2) (𝓝 (2*P2*(β-betaStar)))

def LastTerms := ∃ r K : ℝ, 0 < r ∧ log r ≤ -1 ∧ shift < K ∧ Remainders r K

theorem upper {α : ℝ} (ha : 0 ≤ α) (he : ExitBound α) : UpperInput α := by
  obtain ⟨K,σ,δ,hk,hs,hd,hr,hl⟩ := he
  exact ⟨K,σ,δ,hk,hs,hd,hr,hl,scalar_estimate ha hk hs hd hr⟩

theorem lower {β : ℝ} (h : Pole β) : AbelInput β := by
  obtain ⟨r,hr,hr',hp⟩ := h
  exact ⟨r,hr,(log_neg_iff hr).mp (by linarith),abel_comparison β hr hr',hp⟩

theorem boundary (h : LastTerms) : BoundaryInput := by
  obtain ⟨r,K,hr,hr',hk,hp⟩ := h
  refine ⟨r,K,hr,(log_neg_iff hr).mp (by linarith),hk,?_,hp⟩
  rw [constants]
  exact test_residual betaStar (4*b) K hr hr'

theorem theorem2 (hu : ExitBound 0) (hl : ∀ β > betaStar, Pole β) :
    Theorem2 ∧ WeightedCorollary3 :=
  claim2 (upper le_rfl hu) (fun β hb => lower (hl β hb))

theorem theorem15 (hu : ∀ α : ℝ, 0 < α → α < 2 → ExitBound α)
    (hl : LastTerms) : Theorem15 :=
  claim15 (fun α ha ha' => upper ha.le (hu α ha ha')) (boundary hl)
end Farhi.Paper.Laplace
end

#print axioms Farhi.Paper.Laplace.scale_pos
#print axioms Farhi.Paper.Laplace.taylor_log
#print axioms Farhi.Paper.Laplace.log_diff
#print axioms Farhi.Paper.Laplace.taylor_ratio
#print axioms Farhi.Paper.Laplace.local_pos
#print axioms Farhi.Paper.Laplace.retained
#print axioms Farhi.Paper.Laplace.tail_pos
#print axioms Farhi.Paper.Laplace.outside
#print axioms Farhi.Paper.Laplace.mult_ge
#print axioms Farhi.Paper.Laplace.discarded
#print axioms Farhi.Paper.Laplace.tail_exp
#print axioms Farhi.Paper.Laplace.logs_bound
#print axioms Farhi.Paper.Laplace.moment_integrable
#print axioms Farhi.Paper.Laplace.logs_integrable
#print axioms Farhi.Paper.Laplace.major_int
#print axioms Farhi.Paper.Laplace.exp_moment
#print axioms Farhi.Paper.Laplace.exp_int
#print axioms Farhi.Paper.Laplace.log_int
#print axioms Farhi.Paper.Laplace.meas_scaled
#print axioms Farhi.Paper.Laplace.err_bound
#print axioms Farhi.Paper.Laplace.integrate_model
#print axioms Farhi.Paper.Laplace.integrate_error
#print axioms Farhi.Paper.Laplace.changing
#print axioms Farhi.Paper.Laplace.normalized_error
#print axioms Farhi.Paper.Laplace.expansion
#print axioms Farhi.Paper.Laplace.scale_small
#print axioms Farhi.Paper.Laplace.residual
#print axioms Farhi.Paper.Laplace.test_eq
#print axioms Farhi.Paper.Laplace.test_residual
#print axioms Farhi.Paper.Laplace.laplace
#print axioms Farhi.Paper.Laplace.abel_comparison
#print axioms Farhi.Paper.Laplace.cutoff_iff
#print axioms Farhi.Paper.Laplace.nonnegative
#print axioms Farhi.Paper.Laplace.trunc_eq
#print axioms Farhi.Paper.Laplace.scalar_estimate
#print axioms Farhi.Paper.Laplace.upper
#print axioms Farhi.Paper.Laplace.lower
#print axioms Farhi.Paper.Laplace.boundary
#print axioms Farhi.Paper.Laplace.theorem2
#print axioms Farhi.Paper.Laplace.theorem15
