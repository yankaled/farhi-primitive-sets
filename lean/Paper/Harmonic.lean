import Paper.Constants

/-! §9 coefficient extraction. The normalized binomial factor
c_k(a)=∏ (i+a)/(i+1), 0 ≤ i < k, satisfies a first-order recurrence.
We differentiate this finite recurrence; no limit interchange occurs. -/
noncomputable section
open Real Finset
namespace Farhi.Paper.Layers

def H (k : ℕ) : ℝ := harmonic k
def H2 (k : ℕ) : ℝ := ∑ i ∈ range k, (1 / ((i:ℝ)+1)) ^ 2
def c (k : ℕ) (a : ℝ) := ∏ i ∈ range k, ((i:ℝ)+a)/(i+1)
def coef (k : ℕ) (a : ℝ) := exp (-a*b) * c k a

lemma Hstep (k : ℕ) : H (k+1) = H k + 1/((k:ℝ)+1) := by
  simp [H,harmonic_succ,one_div]

lemma H2step (k : ℕ) : H2 (k+1) = H2 k + (1/((k:ℝ)+1))^2 := sum_range_succ _ _

lemma h2_bounds (k : ℕ) : 0 ≤ H2 k ∧ H2 k ≤ H k := by
  induction k with
  | zero => simp [H2,H]
  | succ k ih =>
    rw [H2step,Hstep]
    exact ⟨add_nonneg ih.1 (sq_nonneg _),add_le_add ih.2
      (sq_le (by positivity) (by rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)]; linarith))⟩

lemma cstep (k : ℕ) (a : ℝ) : c (k+1) a = c k a * (((k:ℝ)+a)/(k+1)) := prod_range_succ _ _

theorem c1 (k : ℕ) : c k 1 = 1 := by
  unfold c
  exact prod_eq_one fun i _ => div_self (by positivity)
theorem c2 (k : ℕ) : c k 2 = k+1 := by
  induction k with
  | zero => simp [c]
  | succ k ih => rw [cstep,ih]; push_cast; field_simp; ring
theorem c3 (k : ℕ) : c k 3 = ((k:ℝ)+1)*(k+2)/2 := by
  induction k with
  | zero => norm_num [c]
  | succ k ih => rw [cstep,ih]; push_cast; field_simp; ring

theorem dc (k : ℕ) (x : ℝ) :
    HasDerivAt (c (k+1))
      (deriv (c k) x * (((k:ℝ)+x)/(k+1)) + c k x * (1/(k+1:ℝ))) x := by
  have hd : DifferentiableAt ℝ (c k) x := by unfold c; fun_prop
  have h := hd.hasDerivAt.mul (((hasDerivAt_id' x).const_add (k:ℝ)).div_const ((k:ℝ)+1))
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (cstep k))

lemma c0 : c 0 = fun _ => (1:ℝ) := by ext; simp [c]

theorem dc1 (k : ℕ) : deriv (c k) 1 = H k := by
  induction k with
  | zero => simp [c0,H]
  | succ k ih =>
    rw [(dc k 1).deriv,ih,c1,Hstep,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
    ring

theorem dc2 (k : ℕ) : deriv (c k) 2 = ((k:ℝ)+1)*(H (k+1)-1) := by
  induction k with
  | zero => norm_num [c0,Hstep,H]
  | succ k ih =>
    rw [(dc k 2).deriv,ih,c2,Hstep (k+1)]
    push_cast
    field_simp
    ring

theorem ddc1 (k : ℕ) : HasDerivAt (deriv (c k)) (H k ^ 2 - H2 k) 1 := by
  induction k with
  | zero =>
    rw [c0,deriv_const']
    simpa [H,H2] using (hasDerivAt_const (1:ℝ) (0:ℝ))
  | succ k ih =>
    have h1 : HasDerivAt (c k) (H k) 1 := by
      rw [← dc1]
      exact DifferentiableAt.hasDerivAt (by unfold c; fun_prop)
    have hx := (ih.mul (((hasDerivAt_id' (1:ℝ)).const_add (k:ℝ)).div_const ((k:ℝ)+1))).add
      (h1.mul_const (1/((k:ℝ)+1)))
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x => deriv (c k) x * (((k:ℝ)+x)/(k+1)) +
      c k x * (1/(k+1:ℝ))) ?_ (Filter.Eventually.of_forall fun x => (dc k x).deriv)
    convert hx using 1
    rw [dc1,Hstep,H2step,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
    ring

theorem hc {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ H k - log k - γ ∧ (H k - log k - γ)*k ≤ 1 := by
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  have hl := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  simp only [eulerMascheroniSeq',if_neg (show k ≠ 0 by omega)] at hl
  have hu := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  unfold eulerMascheroniSeq at hu
  have hh := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
  rw [log_div (by positivity) hpos.ne',le_sub_iff_add_le,le_div_iff₀ hpos] at hh
  unfold H γ
  constructor
  · linarith
  · nlinarith
end Farhi.Paper.Layers
