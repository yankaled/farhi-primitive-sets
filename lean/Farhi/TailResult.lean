import Farhi.Tail

/-! Pass from a strict pointwise majorant to a sharp, unattained supremum.
This step also applies to negative shifts on a sufficiently high tail. -/

noncomputable section
namespace Farhi
open Finset

def Above (X : ℕ) (A : Set ℕ) : Prop := ∀ n ∈ A, X ≤ n

def TailSharp (X : ℕ) (h : ℝ) : Prop :=
  (∀ A : Set ℕ, Primitive A → Above X A →
    Summable (fun n : A => w h n.val) ∧ F h A < 1) ∧
  IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ Above X A ∧ F h A = y} 1

theorem tail_sharp_of_certificate {M : ℕ} {u : ℝ} {v : ℕ → ℝ}
    (hlog : ∀ n : ℕ, M ≤ n → 0 < Real.log n + u)
    (hcut : ∀ S : Finset ℕ, Primitive ↑S → ∑ n ∈ S, v n ≤ 1)
    (hv : ∀ n : ℕ, M ≤ n → w u n < v n)
    {X : ℕ} (hX : M ≤ X) {h : ℝ} (hh : u ≤ h) : TailSharp X h := by
  have hw (n : ℕ) (hn : 2 ≤ n) (hx : X ≤ n) : 0 < w h n ∧ w h n < v n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hu := hlog n (hX.trans hx)
    have hh' : 0 < Real.log n + h := by linarith
    refine ⟨by unfold w; positivity, lt_of_le_of_lt ?_ (hv n (hX.trans hx))⟩
    unfold w
    gcongr
  have hu (A : Set ℕ) (ha : Primitive A) (hx : Above X A) :
      Summable (fun n : A => w h n.val) ∧ F h A < 1 := by
    have he (S : Finset A) : ∑ n ∈ S, v n.val ≤ 1 := by
      rw [← sum_image (f := v) (g := fun n : A => n.val) Subtype.val_injective.injOn]
      apply hcut
      apply primitive_subset ha
      intro n hn
      obtain ⟨m,_,rfl⟩ := mem_image.mp hn
      exact m.property
    have h₁ (n : A) := hw n (ha.1 n n.property) (hx n n.property)
    have h₂ := summable_of_sum_le (fun n : A => (h₁ n).1.le.trans (h₁ n).2.le) he
    have hw' := h₂.of_nonneg_of_le (g := fun n : A => w h n.val)
      (fun n => (h₁ n).1.le) (fun n => (h₁ n).2.le)
    refine ⟨hw', ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a,ha'⟩
    · simp [F]
    exact (hw'.tsum_lt_tsum (i := ⟨a,ha'⟩) (fun n => (h₁ n).2.le)
      (h₁ ⟨a,ha'⟩).2 h₂).trans_le (h₂.tsum_le_of_sum_le he)
  refine ⟨hu, ⟨?_, ?_⟩⟩
  · rintro _ ⟨A,ha,hx,rfl⟩
    exact (hu A ha hx).2.le
  · intro c hc
    by_contra! hlt
    obtain ⟨S,hS,hM,hs⟩ := high_challenger (le_max_left 0 h) hlt X
    have he : ∑ n ∈ S, w h n ≤ c := by
      have hy := hc (show F h ↑S ∈ {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ Above X A ∧ F h A = y}
        from ⟨S,hS,hM,rfl⟩)
      rwa [F, Finset.tsum_subtype'] at hy
    refine hs.not_ge (le_trans (sum_le_sum ?_) he)
    intro n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (hS.1 n hn)
    have hpos : 0 < Real.log n + h := by linarith [hlog n (hX.trans (hM n hn))]
    unfold w
    gcongr
    exact le_max_right _ _

end Farhi
