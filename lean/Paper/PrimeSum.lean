import Paper.Constants
/-! The V_o - A_o gain in (AB). The proof keeps all infinitely many
nondividing primes and is uniform in the integer n. -/
noncomputable section
open Real Filter Topology
namespace Farhi.Paper.Odd

def A (n : ℕ) (H : ℝ) (p : OddPrime) :=
  let j := n.factorization p.val
  (p.val * d p.val j H - d p.val (j+1) H) / (p.val-1:ℝ)
def V (n : ℕ) (H : ℝ) (p : OddPrime) :=
  let j := n.factorization p.val
  (↑(min j (M H))*log p.val + d p.val (j+1) H - dot p.val (j+1) H) / (p.val-1:ℝ)

variable {H : ℝ}

theorem av_bounds (n : ℕ) (hH : 100 ≤ H) :
    ∀ᶠ p : OddPrime in cofinite, ‖A n H p‖ ≤ term p ∧ ‖V n H p‖ ≤ term p := by
  have hz : ∀ᶠ p : OddPrime in cofinite, n.factorization p.val = 0 := by
    have ht : Tendsto (fun p : OddPrime => p.val) cofinite cofinite := Subtype.val_injective.tendsto_cofinite
    refine ht.eventually (p := fun q => n.factorization q = 0) ?_
    rw [eventually_cofinite]
    simpa only [← ne_eq, ← Finsupp.mem_support_iff] using n.factorization.support.finite_toSet
  filter_upwards [hz] with p hp
  have h3 := p3 p
  have hpos : 0 < (p.val:ℝ)-1 := by linarith
  have h0 : d p.val 0 H = 0 := by simp [d, (apos h3 hH 0).le]
  have h1 := first h3 hH
  have h2 := apos h3 hH 1
  have he : d p.val 1 H = δ p.val - a p.val 1 H := by simp [d, max_eq_left (sub_nonneg.mpr h1.le)]
  have hdot : dot p.val 1 H ≤ a p.val 1 H := by
    simp only [dot,Nat.cast_one,one_mul,if_pos h1]
    rw [div_le_iff₀ (by linarith : 0 < H+1+1)]
    nlinarith
  have hd0 : 0 ≤ dot p.val 1 H := by
    have hH' : 0 < H := by linarith
    unfold dot
    split <;> positivity
  have ht : term p = δ p.val / (p.val-1:ℝ) := by
    unfold term δ
    rw [div_div, mul_comm]
  simp only [A,V,hp,h0, min_eq_left (Nat.zero_le _), Nat.cast_zero, zero_mul,
    mul_zero, zero_add, he, ht, Real.norm_eq_abs,abs_div,abs_of_pos hpos]
  constructor <;> apply div_le_div_of_nonneg_right _ hpos.le <;> rw [abs_le] <;> constructor <;> linarith

theorem av_summable (n : ℕ) (hH : 100 ≤ H) : Summable (A n H) ∧ Summable (V n H) :=
  ⟨So_summable.of_norm_bounded_eventually ((av_bounds n hH).mono fun _ h => h.1),
   So_summable.of_norm_bounded_eventually ((av_bounds n hH).mono fun _ h => h.2)⟩

theorem gain (n : ℕ) (hH : 100 ≤ H) :
    2*So - (4/H^3)*So ≤ (∑' p, V n H p) - ∑' p, A n H p := by
  obtain ⟨ha,hv⟩ := av_summable n hH
  unfold So
  rw [← hv.tsum_sub ha, ← tsum_mul_left, ← tsum_mul_left,
    ← (So_summable.mul_left 2).tsum_sub (So_summable.mul_left _)]
  refine Summable.tsum_le_tsum ?_ ((So_summable.mul_left _).sub (So_summable.mul_left _)) (hv.sub ha)
  intro p
  have h3 := p3 p
  have hp := p.property.1.eq_two_or_odd
  have hn := p.property.2
  have hg : (p.val:ℝ) = 3 ∨ 5 ≤ (p.val:ℝ) := by
    exact_mod_cast (show p.val = 3 ∨ 5 ≤ p.val by omega)
  have hH' : 0 < H := by linarith
  have hl := mul_le_mul_of_nonneg_left (term_bounds p).2.1 (by positivity : 0 ≤ 4/H^3)
  apply (sub_le_sub_left hl _).trans
  unfold V A term
  simp only [← sub_div]
  convert rec_all h3 hg hH (n.factorization p.val) using 1 <;> ring
end Farhi.Paper.Odd
