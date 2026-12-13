import Farhi.Cancellation
import Farhi.Transfer
import Farhi.Prime
import Farhi.Interval

/-! Sharp upper bounds and the equality cases from local flow estimates. -/
noncomputable section
open Finset
namespace Farhi
open Interval

theorem prime_finite_le {h : ℝ} (hh : 0 ≤ h) {S : Finset ℕ} (hS : ∀ n ∈ S, Nat.Prime n) :
    ∑ n ∈ S, w h n ≤ piSum h := by
  let f : S ↪ primes := ⟨fun n => ⟨n.val, hS n.val n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun p : primes => p.val) he)⟩
  have hb := (prime_summable hh).sum_le_tsum (S.attach.map f)
    (fun p _ => (w_pos hh (primes_primitive.1 p p.property)).le)
  rw [sum_map] at hb
  simpa only [f, Function.Embedding.coeFn_mk, Finset.sum_attach] using hb

theorem primitive_subset {A B : Set ℕ} (hA : Primitive A) (hs : B ⊆ A) :
    Primitive B :=
  ⟨fun n hn => hA.1 n (hs hn), fun m hm n hn => hA.2 m (hs hm) n (hs hn)⟩

theorem finite_to_infinite {A : Set ℕ} (hA : Primitive A)
    {V : ℕ → ℝ} {c : ℝ} (hv : ∀ n, 2 ≤ n → 0 ≤ V n)
    (hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ c) :
    Summable (fun n : A => V n.val) ∧ (∑' n : A, V n.val) ≤ c := by
  have hm : ∀ S : Finset A, ∑ n ∈ S, V n.val ≤ c := by
    intro S
    rw [← sum_image (f := V) (g := fun n : A => n.val) Subtype.val_injective.injOn]
    apply hb
    intro n hn
    obtain ⟨a, _, rfl⟩ := mem_image.mp hn
    exact a.property
  have hs := summable_of_sum_le (fun n : A => hv n (hA.1 _ n.property)) hm
  exact ⟨hs, hs.tsum_le_of_sum_le hm⟩

theorem proper_primes {A : Set ℕ} (hs : A ⊆ primes) (hne : A ≠ primes)
    {h : ℝ} (hh : 0 ≤ h) : F h A < piSum h := by
  obtain ⟨p, hp, hpa⟩ := Set.not_subset.mp (fun h => hne (Set.Subset.antisymm hs h))
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, w h n ≤ piSum h - w h p := by
    intro S hS
    have hc := prime_finite_le hh (S := insert p S) (by
      intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · exact hp
      · exact hs (hS hn))
    rw [sum_insert (fun h => hpa (hS h))] at hc
    linarith
  exact (finite_to_infinite (primitive_subset primes_primitive hs)
    (fun _ hn => (w_pos hh hn).le) hb).2.trans_lt
    (sub_lt_self _ (w_pos hh (primes_primitive.1 p hp)))

theorem ratio_decreases {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t)
    (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) : ratio t h n ≤ ratio t h m := by
  have h1 := log_pos hm
  have h2 := log_pos (hm.trans hmn)
  have h3 : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h3)]

theorem ratio_positive {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) : 0 < ratio t h n :=
  div_pos (add_pos_of_pos_of_nonneg (log_pos hn) ht)
    (add_pos_of_pos_of_nonneg (log_pos hn) hh)

theorem rescale {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) : ratio t h n * w t n = w h n := by
  have := log_pos hn
  have hn' : 0 < n := by omega
  unfold ratio w
  field_simp

/-- Strictness is retained for infinite sets by summing the larger capacity
function first. This also proves convergence rather than relying on the
default value of a divergent real series. -/
theorem upper_at_or_below {t h : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n)
    (hh : 0 ≤ h) (ht : h ≤ t) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A ≤ piSum h ∧
    (F h A = piSum h ↔ A = primes) := by
  have ht0 := hh.trans ht
  let V := fun n => ratio t h n * capacity e (w t) n
  have hvlt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w h n < V n := by
    intro n hn hp
    simp only [V, capacity, if_neg hp]
    rw [← rescale hh ht0 hn]
    exact mul_lt_mul_of_pos_left (hcomp n hn hp) (ratio_positive hh ht0 hn)
  have hv : ∀ n, 2 ≤ n → w h n ≤ V n := by
    intro n hn
    by_cases hp : n.Prime
    · simp only [V, capacity, if_pos hp, rescale hh ht0 hn, le_refl]
    exact (hvlt n hn hp).le
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ piSum h := by
    intro S hS
    refine (flow.cut (primitive_subset ha hS)
      (fun _ hn => (ratio_positive hh ht0 hn).le) (ratio_decreases hh ht)).trans ?_
    let Q := (down S).filter Nat.Prime
    have hq : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
    refine le_trans (sum_le_sum ?_) (prime_finite_le hh hq)
    exact fun p hp => (rescale hh ht0 (hq p hp).two_le).le
  obtain ⟨hs, hm⟩ := finite_to_infinite ha
    (fun n hn => (w_pos hh hn).le.trans (hv n hn)) hb
  have hle : (fun n : A => w h n.val) ≤ (fun n => V n.val) :=
    fun n => hv n (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le (fun n : A => (w_pos hh (ha.1 _ n.property)).le) hle
  refine ⟨hw, (hw.tsum_le_tsum hle hs).trans hm, ?_, fun h => by rw [h]; rfl⟩
  intro heq
  have hsub : A ⊆ primes := by
    intro n hn
    by_contra hp
    have hlt := hw.tsum_lt_tsum (i := ⟨n, hn⟩) hle (hvlt n (ha.1 n hn) hp) hs
    exact (hlt.trans_le hm).ne heq
  exact by_contra fun hne => (proper_primes hsub hne hh).ne heq

theorem upper_above {t h : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n)
    (ht : 0 ≤ t) (hr : piSum t = 1) (hh : t < h) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A < 1 := by
  obtain ⟨hs, hu, _⟩ := upper_at_or_below flow hcomp ht le_rfl ha
  rw [hr] at hu
  have he : (fun n : A => w h n.val) ≤ (fun n => w t n.val) :=
    fun n => w_anti ht hh.le (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le
    (fun n : A => (w_pos (ht.trans hh.le) (ha.1 _ n.property)).le) he
  refine ⟨hw, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha'⟩
  · simp [F]
  exact (hw.tsum_lt_tsum (i := ⟨a, ha'⟩) he (w_strictAnti ht hh (ha.1 a ha')) hs).trans_le hu

end Farhi
