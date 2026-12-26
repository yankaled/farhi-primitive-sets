import Paper.Weights
import Paper.Flux
import Paper.OddRegular

/-! §7: the strict upper bound and exact supremum, given integrated
estimates. The choice at two is still a parameter. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
open scoped ENNReal
namespace Farhi.Paper

def combine (B : ℕ → ℝ → ℝ) : Law :=
  fun p j t => if p = 2 then B j t / 2^j else Odd.tail p j t

structure Two (B : ℕ → ℝ → ℝ) (δ : ℝ) : Prop where
  one : ∀ t ∈ Set.Ioc 0 δ, B 0 t = 1
  nn : ∀ j, ∀ t ∈ Set.Ioc 0 δ, 0 ≤ B j t
  step : ∀ j, ∀ t ∈ Set.Ioc 0 δ, B (j+1) t < 2 * B j t
  anti : ∀ j, AntitoneOn (B j) (Set.Ioc 0 δ)
  ac : ∀ j, ∀ a ∈ Set.Ioc 0 δ, AbsolutelyContinuousOnInterval (B j) a δ

variable {δ : ℝ} {B : ℕ → ℝ → ℝ} {J : ℕ → ℝ → ℝ} {T : Law}

theorem realize (hd : 0 < δ) (hd' : δ ≤ exp (-1000)) (hb : Two B δ) :
    Laws (combine B) δ := by
  have pp (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : (3:ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · intro p hp t ht
    by_cases he : p = 2
    · simp [combine,he,hb.one _ ht]
    · simpa only [combine,if_neg he] using Odd.tail_zero (pp p hp he) ht.1 (ht.2.trans hd')
  · intro p hp j t ht
    by_cases he : p = 2
    · simp only [combine,if_pos he]
      exact div_nonneg (hb.nn _ _ ht) (by positivity)
    · simpa only [combine,if_neg he] using Odd.tail_nn (pp p hp he) ht.1 (ht.2.trans hd') j
  · intro p hp j t ht
    unfold cell combine
    by_cases he : p = 2
    · rw [if_pos he,if_pos he,sub_pos,pow_succ]
      field_simp
      linarith [hb.step j t ht]
    · rw [if_neg he,if_neg he]
      exact Odd.tail_cell (pp p hp he) ht.1 (ht.2.trans hd') j
  · intro p hp j x hx y hy hxy
    by_cases he : p = 2
    · simp only [combine,if_pos he]
      exact div_le_div_of_nonneg_right (hb.anti j hx hy hxy) (by positivity)
    · simp only [combine,if_neg he]
      exact Odd.tail_anti (pp p hp he) j ⟨hx.1,hx.2.trans hd'⟩ ⟨hy.1,hy.2.trans hd'⟩ hxy
  · intro p hp j t ht
    unfold combine
    by_cases he : p = 2
    · simp only [ if_pos he,div_eq_mul_inv]
      exact (hb.ac j t ht).fun_mul ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
    · simp only [ if_neg he]
      exact Odd.tail_ac ht.1 ht.2 hd' _ _

def integralMass (J : ℕ → ℝ → ℝ) (δ : ℝ) (n : ℕ) := (weight J δ n).toReal

theorem integral_bound (h : Laws T δ) (lim : FluxLimit T δ J)
    {A : Set ℕ} (ha : Primitive A) :
    converges (integralMass J δ) A ∧ value (integralMass J δ) A ≤ 1 := by
  refine finite_to_infinite ha (fun _ _ => ENNReal.toReal_nonneg) ?_
  intro S hs
  have he := flux_fin h lim S (primitive_subset ha hs)
  have hf (n : ℕ) (hn : n ∈ S) : weight J δ n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((single_le_sum (f := weight J δ)
      (fun _ _ => bot_le) hn).trans he)
  simpa only [integralMass, ENNReal.toReal_sum hf, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top he

theorem upper_of_local {C D : ℝ} (h : Laws T δ) (lim : FluxLimit T δ J)
    (hl : ∀ᶠ n in atTop, W C D n < integralMass J δ n) :
    ∀ᶠ X in atTop, sharpTail (W C D) X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  filter_upwards [eventually_ge_atTop N] with X hX
  apply sharp_of_strict
  intro A ha hx
  have hs := W_summable C D ha
  refine ⟨hs,?_⟩
  obtain ⟨hv,hb⟩ := integral_bound h lim ha
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
  · simp [value]
  have hw (n : A) := hN n (hX.trans (hx n n.property))
  exact (Summable.tsum_lt_tsum (i := (⟨a,ha'⟩ : A)) (fun n => (hw n).le) (hw _) hs hv).trans_le hb
end Farhi.Paper
