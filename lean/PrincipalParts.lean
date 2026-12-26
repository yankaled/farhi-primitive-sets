import CauchyTransfer

/- LogJet -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

def l (z : ℂ) := -Complex.log (2-z)
def jet (m : ℕ) (A B C : ℝ) (z : ℂ) := ((A:ℂ)+B*l z+C*l z^2)/(2-z)^m

theorem jet_deriv (m : ℕ) (A B C : ℝ) (hz : 2-z ∈ Complex.slitPlane) :
    HasDerivAt (jet m A B C) (jet (m+1) (m*A+B) (m*B+2*C) (m*C) z) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have he := (hasDerivAt_id' z).const_sub 2
  have hl : HasDerivAt l (1/(2-z)) z := by
    convert (he.clog hz).neg using 1
    rw [neg_div,neg_neg]
  have h := (((hl.const_mul (B:ℂ)).const_add (A:ℂ)).add
    ((hl.pow 2).const_mul (C:ℂ))).div (he.pow m) (pow_ne_zero m hn)
  convert h using 1
  simp only [jet,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Pi.pow_apply,Pi.add_apply,pow_succ (2-z) m]
  cases m with
  | zero => norm_num; field_simp
  | succ n =>
    simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ (2-z) n]
    field_simp
    ring

theorem jet_diff (m : ℕ) (A B C : ℝ) (ρ : ℝ) :
    DifferentiableOn ℂ (jet m A B C) (slit ρ) :=
  fun _ hz => (jet_deriv m A B C hz.2).differentiableAt.differentiableWithinAt
end Farhi.Paper.Principal
end

/- JetDeriv -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

def Step (m : ℕ) (A B C : ℕ → ℝ) :=
  ∀ k : ℕ, (k+1:ℝ)*A (k+1) = (k+m:ℝ)*A k+B k ∧
    (k+1:ℝ)*B (k+1) = (k+m:ℝ)*B k+2*C k ∧
    (k+1:ℝ)*C (k+1) = (k+m:ℝ)*C k

theorem all_deriv {A B C : ℕ → ℝ} (h : Step m A B C) (k : ℕ) (hz : 2-z ∈ Complex.slitPlane) :
    iteratedDeriv k (jet m (A 0) (B 0) (C 0)) z =
      (k.factorial:ℂ)*jet (k+m) (A k) (B k) (C k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (jet m (A 0) (B 0) (C 0)) =ᶠ[𝓝 z]
        fun y => (k.factorial:ℂ)*jet (k+m) (A k) (B k) (C k) y := by
      filter_upwards [((continuous_const.sub continuous_id).continuousAt
        (x := z)).eventually (Complex.isOpen_slitPlane.mem_nhds hz)] with y hy
      exact ih hy
    have hd := (jet_deriv (k+m) (A k) (B k) (C k) hz).const_mul (k.factorial:ℂ)
    rw [iteratedDeriv_succ,he.deriv_eq,hd.deriv,Nat.factorial_succ,Nat.succ_add,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
    obtain ⟨ha,hb,hc⟩ := h k
    rw [← ha,← hb,← hc]
    unfold jet
    simp only [Nat.succ_eq_add_one]
    push_cast
    ring

theorem unit_mem (hz : z ∈ closedBall (0:ℂ) 1) : 2-z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.sub_re,Complex.re_ofNat]
  rw [mem_closedBall,dist_zero_right] at hz
  linarith [Complex.re_le_norm z]
end Farhi.Paper.Principal
end

/- JetExpansion -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

open scoped NNReal

def Scaled (f : ℂ → ℂ) (u : ℕ → ℝ) := expansion f (fun k => (u k:ℂ)/2^k)

theorem jet_expansion {A B C : ℕ → ℝ} (h : Step m A B C) :
    Scaled (jet m (A 0) (B 0) (C 0)) (fun k => (A k-B k*b+C k*b^2)/2^m) := by
  let f := jet m (A 0) (B 0) (C 0)
  have hd : DifferentiableOn ℂ f (closedBall 0 ((1:ℝ≥0):ℝ)) :=
    fun _ hz => (jet_deriv _ _ _ _ (unit_mem hz)).differentiableAt.differentiableWithinAt
  have hh := hd.hasFPowerSeriesOnBall (show 0 < (1:ℝ≥0) by norm_num)
  let p := cauchyPowerSeries f 0 1
  intro x hx
  have hm : (x:ℂ) ∈ eball (0:ℂ) ((1:ℝ≥0):ENNReal) := by
    rw [Metric.eball_coe,mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]
    exact hx.2
  have hi := hh.hasSum_sub hm
  rw [sub_zero] at hi
  apply hi.congr_fun
  intro n
  have he := (p n).map_smul_univ (fun _ => (x:ℂ)) (fun _ => (1:ℂ))
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  have hk : (p n) (fun _ => (1:ℂ)) = jet (n+m) (A n) (B n) (C n) 0 := by
    apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
    have hv := hh.factorial_smul 1 n
    rw [← iteratedDeriv_eq_iteratedFDeriv,nsmul_eq_mul] at hv
    exact hv.trans (all_deriv h n (unit_mem (by simp)))
  rw [hk,jet,l,sub_zero,show Complex.log 2 = (b:ℂ) by
    rw [b,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]] at he
  symm
  apply he.trans
  push_cast
  rw [pow_add,mul_comm ((2:ℂ)^n)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end Farhi.Paper.Principal
end

/- JetRecurrence -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

theorem recurrence (k : ℕ) (x : ℝ) : (k+1:ℝ)*c (k+1) x = (k+x)*c k x := by
  unfold c
  rw [Finset.prod_range_succ]
  field_simp

theorem first_der (k : ℕ) (x : ℝ) :
    (k+1:ℝ)*deriv (c (k+1)) x = (k+x)*deriv (c k) x+c k x := by
  have he : (fun x => (k+1:ℝ)*c (k+1) x) = (fun x : ℝ => (k+x))*c k := funext (recurrence k)
  have h1 : DifferentiableAt ℝ (c (k+1)) x := by unfold c; fun_prop
  have h2 : DifferentiableAt ℝ (c k) x := by unfold c; fun_prop
  have h := (h1.hasDerivAt.const_mul (k+1:ℝ)).deriv
  rw [he,(((hasDerivAt_id' x).const_add (k:ℝ)).mul h2.hasDerivAt).deriv,one_mul,add_comm] at h
  exact h.symm

theorem second_der (k : ℕ) :
    (k+1:ℝ)*deriv (deriv (c (k+1))) 1 =
      (k+1:ℝ)*deriv (deriv (c k)) 1+2*deriv (c k) 1 := by
  have he : (fun x => (k+1:ℝ)*deriv (c (k+1)) x) =
    (fun x : ℝ => (k+x))*deriv (c k)+c k := funext (first_der k)
  have h2 : DifferentiableAt ℝ (c k) 1 := by unfold c; fun_prop
  have h := ((ddc1 (k+1)).const_mul (k+1:ℝ)).deriv
  rw [he,((((hasDerivAt_id' 1).const_add (k:ℝ)).mul (ddc1 k)).add h2.hasDerivAt).deriv] at h
  rw [(ddc1 k).deriv,(ddc1 (k+1)).deriv]
  linarith

theorem at_zero : c 0 = (fun _ => 1) ∧ deriv (c 0) = (fun _ => 0) ∧
    deriv (deriv (c 0)) = (fun _ => 0) := by
  have h : c 0 = (fun _ => 1) := by ext; simp [c]
  simp [h]
end Farhi.Paper.Principal
end

/- LogScaled -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

theorem simple (m : ℕ) :
    Scaled (jet m 1 0 0) (fun k => c k m/2^m) := by
  have hs : Step m (fun k => c k m) (fun _ => 0) (fun _ => 0) :=
    fun k => by simp [recurrence k (m:ℝ)]
  simpa only [at_zero.1,zero_mul,sub_zero,add_zero] using jet_expansion hs

theorem one_log :
    Scaled (jet 2 0 1 0) (fun k => deriv (coef k) 2) := by
  have hs : Step 2 (fun k => deriv (c k) 2) (fun k => c k 2) (fun _ => 0) := by
    intro k
    simp only [Nat.cast_ofNat,mul_zero,add_zero]
    exact ⟨first_der k 2,recurrence k 2,trivial⟩
  have hh := jet_expansion hs
  simp only [at_zero.1,deriv_const',zero_mul,add_zero] at hh
  convert hh using 1
  funext k
  rw [← neg_inj,log_over_square,dc2,c2]
  ring

theorem two_log :
    Scaled (jet 1 0 0 1) (fun k => deriv (deriv (coef k)) 1) := by
  have hs : Step 1 (fun k => deriv (deriv (c k)) 1)
      (fun k => 2*deriv (c k) 1) (fun k => c k 1) := by
    intro k
    simp only [Nat.cast_one]
    refine ⟨second_der k,?_,recurrence k 1⟩
    linarith [first_der k 1]
  have hh := jet_expansion hs
  simp only [at_zero.1,deriv_const',mul_zero] at hh
  convert hh using 1
  funext k
  rw [square_log_over_linear,(ddc1 k).deriv,dc1,c1]
  ring
end Farhi.Paper.Principal
end

/- ExactJets -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

variable {u v : ℕ → ℝ} {f g : ℂ → ℂ}

theorem Scaled.add (hf : Scaled f u) (hg : Scaled g v) :
    Scaled (fun z => f z+g z) (fun n => u n+v n) := by
  intro x hx
  apply ((hf x hx).add (hg x hx)).congr_fun
  intro n
  simp [add_div,add_mul]

theorem Scaled.sub (hf : Scaled f u) (hg : Scaled g v) :
    Scaled (fun z => f z-g z) (fun n => u n-v n) := by
  intro x hx
  apply ((hf x hx).sub (hg x hx)).congr_fun
  intro n
  simp [sub_div,sub_mul]

theorem Scaled.mul (c : ℝ) (hf : Scaled f u) :
    Scaled (fun z => (c:ℂ)*f z) (fun n => c*u n) := by
  intro x hx
  apply ((hf x hx).mul_left (c:ℂ)).congr_fun
  intro n
  push_cast
  ring

def K (s : ℝ) := 2*b+4*b*log (2*b)+2*Xi2+4*b*s
def ordinary (s : ℝ) (z : ℂ) :=
  ((-4*b:ℝ):ℂ)*jet 3 1 0 0 z+K s*jet 2 1 0 0 z+
    ((4*b:ℝ):ℂ)*jet 2 0 1 0 z-((2*b:ℝ):ℂ)*jet 1 0 0 1 z
def weightedPart (C : ℝ) (z : ℂ) :=
  ((2*(C-Cstar):ℝ):ℂ)*jet 2 1 0 0 z-((4*b:ℝ):ℂ)*jet 1 0 0 1 z

theorem ordinary_scaled (s : ℝ) : Scaled (ordinary s) (jetPlain s) := by
  have he := ((((simple 3).mul (-4*b)).add ((simple 2).mul (K s))).add
    (one_log.mul (4*b))).sub (two_log.mul (2*b))
  convert he using 1
  funext k
  norm_num [jetPlain,K,c2,c3]
  ring

theorem weighted_scaled (C : ℝ) : Scaled (weightedPart C) (jetWeight C) := by
  have he := ((simple 2).mul (2*(C-Cstar))).sub (two_log.mul (4*b))
  convert he using 1
  funext k
  norm_num [jetWeight,c2]
  ring
end Farhi.Paper.Principal
end

/- Reduced14 -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics Metric
namespace Farhi.Paper.Principal
open Transfer Cauchy Layers
variable {z w : ℂ} {a δ ρ t r θ : ℝ} {m k : ℕ}

theorem ordinary_diff (s ρ : ℝ) : DifferentiableOn ℂ (ordinary s) (slit ρ) := by
  unfold ordinary
  exact (((differentiableOn_const _).mul (jet_diff _ _ _ _ _)).add
    ((differentiableOn_const _).mul (jet_diff _ _ _ _ _)) |>.add
    ((differentiableOn_const _).mul (jet_diff _ _ _ _ _))).sub
    ((differentiableOn_const _).mul (jet_diff _ _ _ _ _))

theorem weighted_diff (C ρ : ℝ) : DifferentiableOn ℂ (weightedPart C) (slit ρ) := by
  unfold weightedPart
  exact ((differentiableOn_const _).mul (jet_diff _ _ _ _ _)).sub
    ((differentiableOn_const _).mul (jet_diff _ _ _ _ _))

/-- The generating function divided by P₂ and the explicit principal part. -/
def Continued (a : ℕ → ℝ) (p : ℂ → ℂ) (τ : ℝ) :=
  ∃ (f : ℂ → ℂ) (ρ δ M : ℝ), 0 < δ ∧ log δ ≤ -1 ∧ 2+δ < ρ ∧ 0 ≤ M ∧
    DifferentiableOn ℂ f (slit ρ) ∧ Scaled f a ∧
    Sector (fun w => f (2-w)-p (2-w)) τ δ M

theorem remainder {a u : ℕ → ℝ} {p : ℂ → ℂ} (h : Continued a p t)
    (hd : ∀ ρ, DifferentiableOn ℂ p (slit ρ)) (hp : Scaled p u) :
    Cauchy.Continuation (fun k => a k-u k) t := by
  obtain ⟨f,ρ,δ,M,h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨fun z => f z-p z,ρ,δ,M,h1,h2,h3,h4,h5.sub (hd _),h6.sub hp,h7⟩

theorem theorem14 (h : 0 < δ) (hδ : log δ ≤ -1)
    (hp : Continued (truncatedPlain δ) (ordinary (deriv P 2/P2)) 0)
    (hw : ∀ C, Continued (truncatedWeight δ C) (weightedPart C) 1)
    (hv : Cauchy.Continuation (auxiliary δ) 0) : Theorem14 :=
  Cauchy.theorem14 h hδ (remainder hp (ordinary_diff _) (ordinary_scaled _))
    (fun C => remainder (hw C) (weighted_diff C) (weighted_scaled C)) hv
end Farhi.Paper.Principal
end

#print axioms Farhi.Paper.Principal.jet_deriv
#print axioms Farhi.Paper.Principal.jet_diff
#print axioms Farhi.Paper.Principal.all_deriv
#print axioms Farhi.Paper.Principal.unit_mem
#print axioms Farhi.Paper.Principal.jet_expansion
#print axioms Farhi.Paper.Principal.recurrence
#print axioms Farhi.Paper.Principal.first_der
#print axioms Farhi.Paper.Principal.second_der
#print axioms Farhi.Paper.Principal.at_zero
#print axioms Farhi.Paper.Principal.simple
#print axioms Farhi.Paper.Principal.one_log
#print axioms Farhi.Paper.Principal.two_log
#print axioms Farhi.Paper.Principal.Scaled.add
#print axioms Farhi.Paper.Principal.Scaled.sub
#print axioms Farhi.Paper.Principal.Scaled.mul
#print axioms Farhi.Paper.Principal.ordinary_scaled
#print axioms Farhi.Paper.Principal.weighted_scaled
#print axioms Farhi.Paper.Principal.ordinary_diff
#print axioms Farhi.Paper.Principal.weighted_diff
#print axioms Farhi.Paper.Principal.remainder
#print axioms Farhi.Paper.Principal.theorem14
