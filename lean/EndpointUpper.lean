import BinaryEstimate
import LaplaceProof

/- Absorb -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem rho_size (hx : 0 ≤ x) (hh : 1 ≤ H) :
    rho x ≤ (min x 1 + 1/H^4)*(1+4*log H) := by
  have hp : 0 < H := by linarith
  have hl := log_nonneg hh
  have hy : 0 < 1/H^4 := by positivity
  by_cases hx' : 1 ≤ x
  · rw [min_eq_right hx']
    exact (min_le_left _ _).trans (by nlinarith)
  rw [min_eq_left (le_of_not_ge hx')]
  apply (min_le_right _ _).trans
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  rw [abs_of_nonpos (log_nonpos h.le (le_of_not_ge hx'))]
  have ha := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne',one_div,log_inv,log_pow] at ha
  norm_num at ha
  have hb := mul_le_mul_of_nonneg_right ha h.le
  rw [add_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hb
  rw [one_div]
  nlinarith [mul_nonneg (inv_pos.mpr (pow_pos hp 4)).le hl]

theorem rho_absorb (hx : 0 ≤ x) (hh : 1 ≤ H) (hc : 0 < c)
    (hm : 0 ≤ m) (hs : 2*(1+4*log H)*m*log H ≤ min c 1*H)
    (hv : |V| ≤ m*H*log H) :
    rho x*|V| ≤ c*allowance x H + 1/H^2 := by
  have hp : 0 < H := by linarith
  have hl := log_nonneg hh
  have hn : 0 ≤ min x 1 := le_min hx zero_le_one
  have hr : 0 ≤ rho x := le_min zero_le_one (by positivity)
  have h0 : 0 < 1/H^4 := by positivity
  apply (mul_le_mul (rho_size hx hh) hv (abs_nonneg _) (by positivity)).trans
  have he : 1/H^4*H^2 = 1/H^2 := by field_simp
  have ha := hs.trans (mul_le_mul_of_nonneg_right (min_le_right c 1) hp.le)
  have hb := hs.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) hp.le)
  unfold allowance
  split
  next h =>
    nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1/H^4*H by positivity),
      mul_le_mul_of_nonneg_left hb (mul_nonneg hn hp.le),he,
      show 0 ≤ c*min x 1*H^2 by positivity,show 0 < 1/H^2 by positivity]
  next h =>
    have hq := mul_le_mul_of_nonneg_right ((min_le_left x 1).trans (le_of_not_ge h))
      (show 0 ≤ (1+4*log H)*m*H*log H by positivity)
    nlinarith only [hq,he,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1/H^4*H by positivity)]

theorem log_limit (m : ℝ) (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, 2*(1+4*log H)*m*log H ≤ min c 1 * H := by
  have h := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2*m)).add
    (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_log_atTop).const_mul (8*m)))
  simp only [mul_zero,add_zero,id_eq,Function.comp_apply] at h
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (lt_min hc zero_lt_one))] with H hp ha
  rw [exp_neg,exp_log hp] at ha
  convert (mul_le_mul_of_nonneg_right (le_of_lt ha) hp.le) using 1
  field_simp
  ring
end Farhi.Paper.Endpoint
end

/- RateError -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem scale (hh : 2 ≤ H) (ht : 0 < t) (ht' : t < 1) (hx : 0 ≤ x)
    (hk : κ+Normalizer.errorC ≤ H) (hs : 14*t*H^8 ≤ 1)
    (hl : 1-rho x ≤ u) (hu : u ≤ 1+14*t*H^2) :
    let Z := Normalizer.W t/t*u
    0 ≤ Z ∧ Z ≤ 2 ∧ |Z-1| ≤ rho x + 1/H^6 := by
  obtain ⟨hl',hu',_⟩ := Normalizer.W_bounds ⟨ht,ht'⟩
  have hp : 0 < H := by linarith
  have he : 14*t*H^2 ≤ 1/H^6 := by rw [le_div_iff₀ (by positivity)]; linarith
  have he' : 1/H^6 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have ha : κ*t+Normalizer.errorC*t^2 ≤ 1/H^6 := by
    have hi := mul_le_mul_of_nonneg_right hk ht.le
    have hb := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) Normalizer.error_pos.le
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (show H ≤ H^2 by nlinarith) ht.le] :
      κ*t+Normalizer.errorC*t^2 ≤ 14*t*H^2) he
  have hr : 0 ≤ rho x := le_min zero_le_one (by positivity)
  have hr' : 0 ≤ 1-rho x := sub_nonneg.mpr (min_le_left _ _)
  have hw : 0 ≤ Normalizer.W t/t := by linarith
  have hw' := mul_le_mul_of_nonneg_right hu' (hr'.trans hl)
  refine ⟨mul_nonneg hw (hr'.trans hl),by linarith,abs_le.mpr ⟨?_,by linarith⟩⟩
  have h' := mul_le_mul (show 1-1/H^6 ≤ Normalizer.W t/t by linarith) hl hr' hw
  nlinarith [mul_nonneg hr (by positivity : 0 ≤ 1/H^6)]

theorem rate_error (hh : 1 ≤ H) (hv : |V| ≤ H^3)
    (hρ : rho x*|V| ≤ c*allowance x H + 1/H^2)
    (hz : 0 ≤ z) (hz' : z ≤ 2) (hd : |z-1| ≤ rho x + 1/H^6)
    (hr : V-1/H^2 ≤ r) :
    V - c*allowance x H - 4/H^2 ≤ z*r := by
  have hp : 0 < H := by linarith
  have he : 1/H^6*|V| ≤ 1/H^2 := by
    apply (mul_le_mul_of_nonneg_left hv (show 0 ≤ 1/H^6 by positivity)).trans
    field_simp
    exact hh
  have hi := neg_le_abs ((z-1)*V)
  rw [abs_mul] at hi
  have ha := mul_le_mul_of_nonneg_right hd (abs_nonneg V)
  have hf := mul_le_mul_of_nonneg_left hr hz
  have hb := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ 1/H^2)
  rw [show (4:ℝ)/H^2 = 4*(1/H^2) by ring]
  linarith only [hi,ha,hf,hb,hρ,he]
end Farhi.Paper.Endpoint
end

/- Cross -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem term_bound (hh : 10000 ≤ H) (he : |beta0| ≤ H) (ha : 0 ≤ α) (ha' : α ≤ 2) :
    |binaryTerm α H| ≤ H^3 := by
  have hp : 0 < H := by linarith
  have hl := log_nonneg (show 1 ≤ H by linarith)
  have hb := b_pos
  have hu := mul_le_mul_of_nonneg_left (lead_upper ha ha' hh) hb.le
  have hw : 4*H ≤ H^3 := by nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 4 ≤ H^2) hp.le]
  apply abs_le.mpr
  constructor
  · unfold binaryTerm
    have h0 : 0 ≤ 2*b*α*(log H/H) := by positivity
    have h1 := mul_nonneg (by positivity : 0 ≤ 2*b)
      (show 0 ≤ H-log H by linarith [log_le_sub_one_of_pos hp])
    linarith [(abs_le.mp he).1]
  · linarith [lead_id α hp,Normalizer.kappa_pos,mul_le_mul_of_nonneg_right b_one hp.le]

theorem cross {a P Q : ℝ} (hh : 2 ≤ H) (ht : 0 < t) (hs : 14*t*H^8 ≤ 1)
    (ha : |a| ≤ H^3) (hv : |V| ≤ H^3) (hA : |A| ≤ H^3) (hl : loss+4 ≤ H)
    (hg : 2*So - 1/H^2 ≤ V-A)
    (hp : |P-(1-t*A)| ≤ t*(1/H^2))
    (hq : 1+t*(a+V-(loss+4)/H^2) ≤ Q) :
    1+t*(a+2*So-(loss+7)/H^2) ≤ P*Q := by
  have h : 0 < H := by linarith
  have hh' : 1 ≤ H := by linarith
  have h3 : 1 ≤ H^3 := one_le_pow₀ hh'
  have hx : 1/H^2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hh')
  have hy : (loss+4)/H^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have ht' := loss_pos
  have h0 : 0 ≤ (loss+4)/H^2 := by positivity
  let d := a+V-(loss+4)/H^2
  have hd : |d| ≤ 3*H^3 := by
    unfold d
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith [abs_add_le a V])
  have hP : |P-1| ≤ 2*t*H^3 := by
    have hi : P-1 = P-(1-t*A)-t*A := by ring
    rw [hi]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos ht]
    linarith only [hp,mul_le_mul_of_nonneg_left hA ht.le,
      mul_le_mul_of_nonneg_left (hx.trans h3) ht.le]
  have hP' : 0 ≤ P := by
    have h8 : H^3 ≤ H^8 := pow_le_pow_right₀ hh' (by decide)
    nlinarith [(abs_le.mp hP).1,mul_le_mul_of_nonneg_left h8 ht.le,show 0 < t*H^8 by positivity]
  have hpd : |(P-1)*d| ≤ 1/H^2 := by
    rw [abs_mul]
    apply (mul_le_mul hP hd (abs_nonneg _) (by positivity)).trans
    rw [le_div_iff₀ (by positivity)]
    linarith [show 0 < t*H^8 by positivity]
  apply le_trans _ (mul_le_mul_of_nonneg_left hq hP')
  have hi := (abs_le.mp hp).1
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp hpd).1 ht.le
  have hk := mul_le_mul_of_nonneg_left hg ht.le
  unfold d at hj
  rw [show (loss+7)/H^2 = (loss+4)/H^2+3*(1/H^2) by ring]
  linarith only [hi,hj,hk]
end Farhi.Paper.Endpoint
end

/- Local -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

def prod (n : ℕ) (t : ℝ) :=
  ∏' p : OddPrime, Odd.cp p.val (n.factorization p.val) t
def rates (n : ℕ) (t : ℝ) :=
  ∑' p : OddPrime, Odd.out p.val (n.factorization p.val+1) t / Odd.q p.val (n.factorization p.val) t
def extra (n : ℕ) (t : ℝ) := rates n t - deriv Normalizer.W t / Normalizer.W t
def Ao (n : ℕ) (t : ℝ) := ∑' p, Odd.A n (Odd.H t) p
def Vo (n : ℕ) (t : ℝ) := ∑' p, Odd.V n (Odd.H t) p

def factor (α : ℝ) (n : ℕ) (t : ℝ) :=
  let j := n.factorization 2
  let x := b*j*t
  n * exp (L n*t) * actual α n t =
    prod n t * (exp x*D α j t + t*(Normalizer.W t/t*(exp x*C α j t))*extra n t)

def Bounds (m : ℝ) (n : ℕ) (t : ℝ) :=
  let H := Odd.H t
  |Ao n t| ≤ m*H*log H ∧ |Vo n t| ≤ m*H*log H ∧
  |prod n t-(1-t*Ao n t)| ≤ m*t^2*H^5 ∧ Vo n t-m*t*H^5 ≤ extra n t

def OddBounds := ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, 2 ≤ n →
  L n ≤ exp (2*Odd.H t) → Bounds m n t

theorem exponent {n : ℕ} {y : ℝ} (hn : 2 ≤ n) (h : L n ≤ y) :
    (n.factorization 2 : ℝ) ≤ y/b := by
  have hle : (2:ℝ)^n.factorization 2 ≤ n := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (Nat.ordProj_dvd n 2)
  have hl := log_le_log (by positivity : (0:ℝ) < 2^n.factorization 2) hle
  rw [log_pow] at hl
  exact (le_div_iff₀ b_pos).mpr (hl.trans h)

theorem profile_le {n : ℕ} {K : ℝ} (hn : 2 ≤ n)
    (h : 1+t*(binaryTerm α (Odd.H t)+2*So-K/(Odd.H t)^2) ≤
      n*exp (L n*t)*actual α n t) :
    profile α K n t ≤ actual α n t := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold profile
  dsimp only
  rw [div_le_iff₀ hp,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  unfold betaStar
  unfold binaryTerm at h
  linarith only [h]

theorem size_bound (hh : 1 ≤ H) (_hm : 0 ≤ m) (hm' : m ≤ H) :
    m*H*log H ≤ H^3 := by
  have hp : 0 < H := by linarith
  calc
    _ ≤ H*H*H := mul_le_mul (by gcongr) (by linarith [log_le_sub_one_of_pos hp])
      (log_nonneg hh) (by positivity)
    _ = _ := by ring

theorem from_bounds {n : ℕ} {j : ℕ}
    (hn : 2 ≤ n) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (ht : t ∈ Ioc 0 (exp (-10000))) (hh : H = Odd.H t)
    (hc : 0 < c) (hm : 0 ≤ m) (hm' : m ≤ H)
    (hk : κ+Normalizer.errorC ≤ H) (hb : |beta0| ≤ H) (hl : loss+4 ≤ H) (ho : 4*So ≤ H)
    (hs : 14*t*H^8 ≤ 1) (hs' : 2*(1+4*log H)*m*log H ≤ min c 1*H)
    (hf : factor α n t) (he : Bounds m n t) (hj : j = n.factorization 2)
    (hx : x = b*j*t) (hlow : 1-rho x ≤ exp x*C α j t) (hu : exp x*C α j t ≤ 1+14*t*H^2)
    (hd : 1+t*(binaryTerm α H+c*allowance x H-loss/H^2) ≤ exp x*D α j t) :
    profile α (loss+7) n t ≤ actual α n t := by
  have hp := ht.1
  have hh' : 10000 ≤ H := hh.symm ▸ largeH hp ht.2
  have h1 : 1 ≤ H := by linarith
  have h0 : 0 < H := by linarith
  have ht' : t < 1 := ht.2.trans_lt (exp_lt_one_iff.mpr (by norm_num))
  have hx' : 0 ≤ x := by rw [hx]; have := b_pos; positivity
  unfold Bounds at he
  dsimp only at he
  rw [← hh] at he
  obtain ⟨hA,hV,hP,hr⟩ := he
  have hsize := size_bound h1 hm hm'
  have hs0 : m*t*H^5 ≤ 1/H^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_right hm' (show 0 ≤ t*H^7 by positivity),
      show 0 < t*H^8 by positivity]
  have haz := rho_absorb hx' h1 hc hm hs' hV
  obtain ⟨hz,hz',hzz⟩ := scale (by linarith : 2 ≤ H) hp ht' hx' hk hs hlow hu
  have her := rate_error h1 (hV.trans hsize) haz hz hz' hzz ((sub_le_sub_left hs0 _).trans hr)
  have hg := Odd.gain n (by linarith : 100 ≤ H)
  have hgo : 4/H^3*So ≤ 1/H^2 := by field_simp; linarith
  apply profile_le hn
  unfold factor at hf
  dsimp only at hf
  rw [← hj,← hx] at hf
  rw [hf,← hh]
  apply cross (by linarith) hp hs (term_bound hh' hb ha ha') (hV.trans hsize)
    (hA.trans hsize) hl _ _ _
  · unfold Vo Ao
    rw [← hh]
    exact (sub_le_sub_left hgo _).trans hg
  · exact hP.trans (by linarith only [mul_le_mul_of_nonneg_left hs0 hp.le])
  · rw [show (loss+4)/H^2 = loss/H^2+4/H^2 by ring]
    linarith only [hd,mul_le_mul_of_nonneg_left her hp.le]
end Farhi.Paper.Endpoint
end

/- Exit -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem H_top : Tendsto Odd.H (𝓝[>] (0:ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem tiny (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t*(Odd.H t)^k ≤ a := by
  filter_upwards [self_mem_nhdsWithin,((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    H_top).eventually (gt_mem_nhds ha)] with t ht h
  change (Odd.H t)^k * exp (-Odd.H t) < a at h
  rw [show exp (-Odd.H t) = t by rw [Odd.H,neg_neg,exp_log (show 0 < t from ht)],mul_comm] at h
  exact h.le

def Factorization (α : ℝ) := ∀ n : ℕ, 2 ≤ n → ∀ᵐ t : ℝ,
  t ∈ Ioc 0 (exp (-10000)) → factor α n t

theorem bound {σ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (hs : 1 < σ) (hs' : σ ≤ 2)
    (hs'' : α*σ < 2) (ho : OddBounds) (hf : Factorization α) : Laplace.ExitBound α := by
  obtain ⟨m,hm,he⟩ := ho
  obtain ⟨c,hc,hmarg⟩ := margin_eventual ha hs hs''
  have hc' := lt_min hc zero_lt_one
  have hw : 0 < min c 1 / 4 := by positivity
  have hlim : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, 2 ≤ n → L n ≤ exp (σ*Odd.H t) →
      factor α n t → profile α (loss+7) n t ≤ actual α n t := by
    filter_upwards [he,H_top.eventually hmarg,H_top.eventually (log_limit m hw),
      self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-10000))),
      H_top.eventually (eventually_ge_atTop m),
      H_top.eventually (eventually_ge_atTop (κ+Normalizer.errorC)),
      H_top.eventually (eventually_ge_atTop |beta0|),
      H_top.eventually (eventually_ge_atTop (loss+4)),
      H_top.eventually (eventually_ge_atTop (4*So)),tiny 8 (by norm_num : (0:ℝ)<1/14)]
      with t hbound hmargin hlog ht1 ht2 hm' hk hb hl hso hsmall n hn hL hfactor
    have ht : t ∈ Ioc (0:ℝ) (exp (-10000)) := ⟨ht1,(show t < exp (-10000) from ht2).le⟩
    have hp : 0 ≤ Odd.H t := by linarith [largeH ht.1 ht.2]
    have hL' := hL.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs' hp))
    have hej := exponent hn hL'
    have hmj := (mul_le_mul_of_nonneg_right (min_le_left c 1) hp).trans
      (hmargin _ (exponent hn hL))
    exact from_bounds hn ha ha' ht rfl hw hm hm' hk hb hl hso (by linarith) hlog
      hfactor (hbound n hn hL') rfl rfl (C_lower ha ha' ht _) (C_upper ha ht hej)
      (D_lower hc' (min_le_right c 1) ha ha' ht hej hmj)
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlim
  have hδ' : 0 < δ := hδ
  refine ⟨loss+7,σ,min δ (exp (-10000)),by linarith [loss_pos],hs,by positivity,min_le_right _ _,?_⟩
  intro n hn
  filter_upwards [hf n hn] with t ht hmem hL
  have h1 := (lt_min_iff.mp hmem.2)
  exact h ⟨hmem.1,h1.1⟩ n hn hL (ht ⟨hmem.1,h1.2.le⟩)

theorem first (ho : OddBounds) (hf : Factorization 0) : Laplace.ExitBound 0 :=
  bound le_rfl (by norm_num) (by norm_num : (1:ℝ)<2) le_rfl (by norm_num) ho hf

theorem second (ha : 0 < α) (ha' : α < 2) (ho : OddBounds) (hf : Factorization α) :
    Laplace.ExitBound α := by
  obtain ⟨h1,h2,h3⟩ := Binary.range ha ha'
  exact bound ha.le ha'.le h1 h2 h3 ho hf
end Farhi.Paper.Endpoint
end

/- EulerBase -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

open Finset
def op (p : ℕ) := p.Prime ∧ 2 < p
instance (p : ℕ) : Decidable (op p) := by unfold op; infer_instance

def base (t : ℝ) (p : ℕ) := if op p then 1 - Odd.r p t else 1

theorem base_prod (ht : 0 < t) : HasProd (base t) (oddZ t)⁻¹ := by
  have hm : Summable (fun p : ℕ => ‖base t p - 1‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _
      (summable_nat_rpow.mpr (by linarith : -(1+t) < -1))
    intro p
    rw [base]
    split
    next h =>
      rw [sub_sub_cancel_left,norm_neg,Real.norm_eq_abs,abs_of_pos (show 0 < Odd.r p t from exp_pos _)]
      exact (Odd.majorants (p3 ⟨p,h⟩) ht).1.le
    next => simp only [sub_self,norm_zero]; positivity
  have hu : Multipliable (base t) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hm
  have he : Tendsto (fun N => ∏ p ∈ Finset.range N, base t p) atTop (𝓝 (oddZ t)⁻¹) := by
    refine ((oddZ_product ht).inv₀ (oddZ_pos ht).ne').congr' (Eventually.of_forall fun N => ?_)
    have hs : (Finset.range N).filter op = N.primesBelow.erase 2 := by
      ext p
      simp only [mem_filter,Finset.mem_range,op,mem_erase,Nat.mem_primesBelow]
      by_cases hp : p.Prime
      · have := hp.two_le
        simp only [hp,true_and,and_true]
        omega
      · simp [hp]
    simp only [base,← prod_filter,hs,← prod_inv_distrib,inv_inv]
    exact prod_congr rfl fun p hp => by
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      have hprime := (Nat.mem_primesBelow.mp hm).2
      have := hprime.two_le
      rw [(Odd.majorants (p3 ⟨p,hprime,by omega⟩) ht).1]
  exact (tendsto_nhds_unique hu.hasProd.tendsto_prod_nat he) ▸ hu.hasProd

theorem base_odd (ht : 0 < t) :
    HasProd (fun p : OddPrime => 1 - Odd.r p.val t) (oddZ t)⁻¹ := by
  have h : Function.mulSupport (base t) ⊆ {p | op p} := by
    intro p hp
    by_contra hn
    exact hp (if_neg (show ¬op p from hn))
  apply ((hasProd_subtype_iff_of_mulSupport_subset h).mpr (base_prod ht)).congr_fun
  intro p
  simp [base,show op p.val from p.property]

theorem factor_logs {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = L n := by
  have he : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod,Nat.support_factorization] at h
    exact_mod_cast h
  have h := Real.log_prod (s := n.primeFactors)
    (f := fun p => (p : ℝ) ^ n.factorization p) (fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))
  rw [he] at h
  simpa only [Real.log_pow,L] using h.symm

theorem euler_powers {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    HasProd (fun p : ℕ => Odd.r p t ^ n.factorization p) (exp (-(1+t)*L n)) := by
  rw [← factor_logs hn,Finset.mul_sum,Real.exp_sum]
  refine (hasProd_prod_of_ne_finset_one (f := fun p => exp (-(1+t)*((n.factorization p:ℝ)*log p)))
    (s := n.primeFactors) ?_).congr_fun ?_
  · intro p hp
    have h : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
    simp [h]
  · intro p
    rw [Odd.r,← exp_nat_mul]
    congr 1
    ring
end Farhi.Paper.Endpoint
end

/- Cancel -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem cancel {f g : ℕ → ℝ} {a : ℝ} (hf : Multipliable f) (hg : HasProd g a)
    (ha : a ≠ 0) (hs : ∀ p : ℕ, ¬op p → f p = g p)
    (hn : ∀ p : ℕ, g p ≠ 0) :
    (∏' p, f p) = a * ∏' p : OddPrime, (f p.val / g p.val) := by
  have h : HasProd (fun p => f p/g p) ((∏' p, f p)/a) := by
    have h1 : Tendsto (fun s : Finset ℕ => ∏ p ∈ s, f p) atTop (𝓝 (∏' p, f p)) := hf.hasProd
    have h2 : Tendsto (fun s : Finset ℕ => ∏ p ∈ s, g p) atTop (𝓝 a) := hg
    exact (h1.div h2 ha).congr' (Eventually.of_forall fun s => (Finset.prod_div_distrib _ _).symm)
  have hm : Function.mulSupport (fun p => f p/g p) ⊆ {p | op p} := by
    intro p hp
    by_contra h'
    apply hp
    change f p / g p = 1
    rw [hs p h',div_self (hn p)]
  rw [mul_comm a]
  exact (div_eq_iff ha).mp ((hasProd_subtype_iff_of_mulSupport_subset hm).mpr h).tprod_eq.symm

theorem separate {f : ℕ → ℝ} (hf : Summable f) (hs : ∀ p : ℕ, ¬p.Prime → f p = 0) :
    (∑' p, f p) = f 2 + ∑' p : OddPrime, f p.val := by
  let g := fun p => f p - if p = 2 then f 2 else 0
  have hg : HasSum g ((∑' p, f p)-f 2) := hf.hasSum.sub (hasSum_ite_eq 2 (f 2))
  have hm : Function.support g ⊆ {p | op p} := by
    intro p hp
    by_cases h : p = 2
    · exact (hp (by simp [g,h])).elim
    by_cases h' : p.Prime
    · have := h'.two_le
      exact ⟨h',by omega⟩
    · exact (hp (by simp [g,h,hs p h'])).elim
  have h : HasSum (fun p : OddPrime => f p.val) ((∑' p, f p)-f 2) := by
    apply ((hasSum_subtype_iff_of_support_subset hm).mpr hg).congr_fun
    intro p
    simp [g,ne_of_gt p.property.2]
  linarith only [h.tsum_eq]

theorem two_cell (α t : ℝ) (j : ℕ) :
    cell (combine (B α)) 2 j t = C α j t / 2^(j+1) := by
  simp only [cell,combine,if_true,C,pow_succ]
  field_simp

theorem two_factor (t : ℝ) (j : ℕ) :
    Odd.r 2 t ^ j * exp (b*j*t) = 1/2^j := by
  rw [Odd.r,← exp_nat_mul,← exp_add,show (j:ℝ)*(-(1+t)*log 2)+b*j*t = -(j*log 2) by unfold b; ring,
    exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div]
end Farhi.Paper.Endpoint
end

/- Mass -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

variable {n : ℕ}

theorem mass (hn : 2 ≤ n) (ht : 0 < t) (hC : 0 < C α (n.factorization 2) t)
    (hm : Multipliable (prob (combine (B α)) n t)) :
    let j := n.factorization 2
    (∏' p, prob (combine (B α)) n t p) =
      (oddZ t)⁻¹ * exp (-(1+t)*L n) * (exp (b*j*t)*C α j t/2) * prod n t := by
  let j := n.factorization 2
  let f := prob (combine (B α)) n t
  let u := exp (b*j*t)*C α j t/2
  have hu : 0 < u := by unfold u j; positivity
  have hz := oddZ_pos ht
  let g := fun p : ℕ => base t p * (Odd.r p t ^ n.factorization p) * (if p = 2 then u else 1)
  have hg : HasProd g ((oddZ t)⁻¹ * exp (-(1+t)*L n) * u) :=
    ((base_prod ht).mul (euler_powers (by omega : n ≠ 0) t)).mul (hasProd_ite_eq 2 u)
  have hg' (p : ℕ) : 0 < g p := by
    have h : 0 < base t p := by
      unfold base
      split
      next h => linarith [Odd.r_lt (p3 ⟨p,h⟩) ht]
      next => norm_num
    have : 0 < Odd.r p t := exp_pos _
    unfold g
    split <;> positivity
  have hs : ∀ p : ℕ, ¬op p → f p = g p := by
    intro p hp
    by_cases h : p = 2
    · subst p
      simp only [g,base,if_neg hp,if_true,f,prob,if_pos Nat.prime_two,two_cell,one_mul,
        u,pow_succ,Nat.cast_ofNat]
      change C α j t / (2^j*2) = Odd.r 2 t^j * (exp (b*j*t)*C α j t/2)
      rw [← mul_div_assoc,← mul_assoc,two_factor]
      ring
    · have hn' : ¬p.Prime := by
        intro h'
        have := h'.two_le
        exact hp ⟨h',by omega⟩
      simp [f,prob,hn',g,base,hp,h,Nat.factorization_eq_zero_of_not_prime n hn']
  dsimp only
  rw [cancel hm hg (by positivity) hs (fun p => (hg' p).ne')]
  congr 1
  apply tprod_congr
  intro p
  have h : op p.val := p.property
  have hp := ne_of_gt p.property.2
  have he : f p.val = Odd.q p.val (n.factorization p.val) t := by
    simp [f,prob,p.property.1,cell,combine,hp,Odd.q]
  change f p.val / g p.val = _
  rw [div_eq_iff (hg' _).ne',he,Odd.cell_factor (p3 p) ht]
  simp only [g,base,if_pos h,if_neg hp,mul_one]
  ring

theorem speeds (hs : Summable (velocity (combine (B α)) n t))
    (hd : ∀ p : OddPrime, HasDerivAt (Odd.tail p.val (n.factorization p.val+1))
      (-Odd.out p.val (n.factorization p.val+1) t) t) :
    let j := n.factorization 2
    (∑' p, velocity (combine (B α)) n t p) =
      -deriv (B α (j+1)) t / C α j t + rates n t := by
  dsimp only
  rw [separate hs (fun p hp => by simp [velocity,hp])]
  congr 1
  · simp only [velocity,if_pos Nat.prime_two,two_cell,Paper.rate,
      show combine (B α) 2 (n.factorization 2+1) =
        (fun x => B α (n.factorization 2+1) x / 2^(n.factorization 2+1)) by
          ext x; simp [combine],deriv_div_const]
    rw [← neg_div,div_div_div_cancel_right₀ (by positivity)]
  · apply tsum_congr
    intro p
    have hp := ne_of_gt p.property.2
    have hu : combine (B α) p.val (n.factorization p.val+1) = Odd.tail p.val (n.factorization p.val+1) := by
      ext x; simp [combine,hp]
    simp only [velocity,if_pos p.property.1,Paper.rate,hu,(hd p).deriv,neg_neg]
    simp [cell,combine,hp,Odd.q]
end Farhi.Paper.Endpoint
end

/- Factor -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Farhi.Paper.Endpoint
open Binary
variable {H x α t c m V A z r u w : ℝ}

theorem factorization (ha : 0 ≤ α) (ha' : α ≤ 2) : Factorization α := by
  intro n hn
  have hd : ∀ᵐ t : ℝ, ∀ p : OddPrime, t ∈ Ioc 0 (exp (-1000)) →
      HasDerivAt (Odd.tail p.val (n.factorization p.val+1))
        (-Odd.out p.val (n.factorization p.val+1) t) t :=
    ae_all_iff.mpr fun p => Odd.tail_ae (p3 p) _
  filter_upwards [hd,convergence (B α) hn] with t hd' hc ht
  have ht' : t ∈ Ioc (0:ℝ) (exp (-1000)) :=
    ⟨ht.1,ht.2.trans (exp_le_exp.mpr (by norm_num))⟩
  have h0 := ht.1
  have hC : 0 < C α (n.factorization 2) t :=
    sub_pos.mpr ((binary_law ha ha' le_rfl).step _ t ht)
  obtain ⟨hm,hs⟩ := hc ht'
  have he : n*(exp (L n*t)*exp (-(1+t)*L n)) = 1 := by
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [← exp_add,show L n*t+ -(1+t)*L n = -L n by ring,exp_neg,L,exp_log hp,mul_inv_cancel₀ hp.ne']
  have hw : 0 < Normalizer.W t := by unfold Normalizer.W; have := oddZ_pos h0; positivity
  unfold factor actual Jlaw
  dsimp only
  rw [mass hn h0 hC hm,speeds hs (fun p => hd' p ht')]
  have hz : (oddZ t)⁻¹ = 2*Normalizer.W t := by
    unfold Normalizer.W
    have := oddZ_pos h0
    field_simp
  rw [hz]
  unfold D extra
  rw [show (n:ℝ)*exp (L n*t) = (exp (-(1+t)*L n))⁻¹ by
    rw [← one_div,eq_div_iff (exp_pos _).ne',mul_assoc]; exact he]
  field_simp
  ring

theorem first_bound (h : OddBounds) : Laplace.ExitBound 0 :=
  first h (factorization le_rfl (by norm_num))

theorem second_bound (h : OddBounds) (ha : 0 < α) (ha' : α < 2) : Laplace.ExitBound α :=
  second ha ha' h (factorization ha.le ha'.le)
end Farhi.Paper.Endpoint
end

#print axioms Farhi.Paper.Endpoint.rho_size
#print axioms Farhi.Paper.Endpoint.rho_absorb
#print axioms Farhi.Paper.Endpoint.log_limit
#print axioms Farhi.Paper.Endpoint.scale
#print axioms Farhi.Paper.Endpoint.rate_error
#print axioms Farhi.Paper.Endpoint.term_bound
#print axioms Farhi.Paper.Endpoint.cross
#print axioms Farhi.Paper.Endpoint.exponent
#print axioms Farhi.Paper.Endpoint.profile_le
#print axioms Farhi.Paper.Endpoint.size_bound
#print axioms Farhi.Paper.Endpoint.from_bounds
#print axioms Farhi.Paper.Endpoint.H_top
#print axioms Farhi.Paper.Endpoint.tiny
#print axioms Farhi.Paper.Endpoint.bound
#print axioms Farhi.Paper.Endpoint.first
#print axioms Farhi.Paper.Endpoint.second
#print axioms Farhi.Paper.Endpoint.base_prod
#print axioms Farhi.Paper.Endpoint.base_odd
#print axioms Farhi.Paper.Endpoint.factor_logs
#print axioms Farhi.Paper.Endpoint.euler_powers
#print axioms Farhi.Paper.Endpoint.cancel
#print axioms Farhi.Paper.Endpoint.separate
#print axioms Farhi.Paper.Endpoint.two_cell
#print axioms Farhi.Paper.Endpoint.two_factor
#print axioms Farhi.Paper.Endpoint.mass
#print axioms Farhi.Paper.Endpoint.speeds
#print axioms Farhi.Paper.Endpoint.factorization
#print axioms Farhi.Paper.Endpoint.first_bound
#print axioms Farhi.Paper.Endpoint.second_bound
