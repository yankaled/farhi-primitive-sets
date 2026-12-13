import Farhi.Prime
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# A fixed set that beats the primes for all large shifts

Take disjoint finite blocks of primes with large reciprocal sums. Replace
the primes in the two blocks by all products of a prime from each block.
The new reciprocal sum on this finite part is the product of the two old
sums. Multiplication by the shift recovers this gain in the limit.
-/

noncomputable section
open Finset Filter Topology

namespace Farhi
namespace Witness

def mass (S : Finset ℕ) : ℝ := ∑ n ∈ S, 1 / (n : ℝ)

theorem large_mass (x : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ x < mass S := by
  by_contra hn
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := x) (fun p => by change 0 ≤ 1 / (p.val : ℝ); positivity) ?_
  intro T
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  by_contra! ht
  apply hn
  refine ⟨T.map e, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.property
  unfold mass
  rw [Finset.sum_map]
  exact ht

structure Blocks where
  P : Finset ℕ
  Q : Finset ℕ
  left : ∀ p ∈ P, Nat.Prime p
  right : ∀ q ∈ Q, Nat.Prime q
  disj : Disjoint P Q

theorem large_blocks (x : ℝ) :
    ∃ b : Blocks, x < mass b.P ∧ x < mass b.Q := by
  obtain ⟨P, hP, hp⟩ := large_mass x
  obtain ⟨T, hT, ht⟩ := large_mass (x + mass P)
  refine ⟨⟨P, T \ P, hP, fun q hq => hT q (Finset.mem_sdiff.mp hq).1, disjoint_sdiff_self_right⟩,
    hp, ?_⟩
  have hle : mass T ≤ mass (T \ P) + mass P := by
    unfold mass
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_self_eq_union]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity
  exact lt_of_add_lt_add_right (ht.trans_le hle)

namespace Blocks

variable (b : Blocks)

def products := (b.P ×ˢ b.Q).image (fun pq => pq.1 * pq.2)
def rest := primes \ (↑(b.P ∪ b.Q) : Set ℕ)
def challenger := (↑b.products : Set ℕ) ∪ b.rest

theorem factors {n : ℕ} (hn : n ∈ b.products) :
    ∃ p ∈ b.P, ∃ q ∈ b.Q, n = p * q := by
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  exact ⟨p, hp, q, hq, rfl⟩

theorem pair_unique {p q r s : ℕ} (hp : p ∈ b.P) (hq : q ∈ b.Q)
    (hr : r ∈ b.P) (hs : s ∈ b.Q) (hd : p*q ∣ r*s) : p = r ∧ q = s := by
  have hp' := b.left p hp
  have hq' := b.right q hq
  have hpr : p = r := by
    rcases hp'.dvd_mul.mp ((dvd_mul_right p q).trans hd) with h | h
    · exact ((b.left r hr).dvd_iff_eq hp'.ne_one |>.mp h).symm
    · have hsp := ((b.right s hs).dvd_iff_eq hp'.ne_one).mp h
      exact False.elim (Finset.disjoint_left.mp b.disj hp (hsp ▸ hs))
  subst r
  exact ⟨rfl, (((b.right s hs).dvd_iff_eq hq'.ne_one).mp
    (Nat.dvd_of_mul_dvd_mul_left hp'.pos hd)).symm⟩

theorem products_mass : mass b.products = mass b.P * mass b.Q := by
  have hi : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2) (↑(b.P ×ˢ b.Q) : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ hpq ⟨r,s⟩ hrs heq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
    obtain ⟨h₁,h₂⟩ := b.pair_unique hp hq hr hs (dvd_of_eq heq)
    exact Prod.ext h₁ h₂
  unfold mass products
  rw [Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [Nat.cast_mul, div_mul_div_comm, one_mul]

theorem products_two {n : ℕ} (hn : n ∈ b.products) : 2 ≤ n := by
  obtain ⟨p, hp, q, hq, rfl⟩ := b.factors hn
  exact (b.left p hp).two_le.trans (Nat.le_mul_of_pos_right p (b.right q hq).pos)

theorem rest_no_dvd {m n : ℕ} (hm : m ∈ b.rest) (hn : n ∈ b.products) : ¬ m ∣ n := by
  obtain ⟨p, hp, q, hq, rfl⟩ := b.factors hn
  have hpm : Nat.Prime m := hm.1
  intro hd
  apply hm.2
  rcases hpm.dvd_mul.mp hd with h | h
  · exact Finset.mem_union_left _ (((b.left p hp).dvd_iff_eq hpm.ne_one).mp h ▸ hp)
  · exact Finset.mem_union_right _ (((b.right q hq).dvd_iff_eq hpm.ne_one).mp h ▸ hq)

theorem challenger_primitive : Primitive b.challenger := by
  constructor
  · intro n hn
    rcases hn with h | h
    · exact b.products_two h
    · exact primes_primitive.1 n h.1
  intro m hm n hn hd
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · obtain ⟨p, hp, q, hq, rfl⟩ := b.factors hm
    obtain ⟨r, hr, s, hs, rfl⟩ := b.factors hn
    obtain ⟨rfl, rfl⟩ := b.pair_unique hp hq hr hs hd
    rfl
  · have hm2 := b.products_two hm
    exact ((Nat.Prime.dvd_iff_eq hn.1 (show m ≠ 1 by omega)).mp hd).symm
  · exact False.elim (b.rest_no_dvd hm hn hd)
  · exact primes_primitive.2 m hm.1 n hn.1 hd

private theorem split_sum {h : ℝ} {R : Set ℕ} (S : Finset ℕ)
    (hd : Disjoint (↑S : Set ℕ) R)
    (hs : Summable (fun n : R => w h n.val)) :
    F h ((S : Set ℕ) ∪ R) = (∑ n ∈ S, w h n) + F h R := by
  have hs₀ : Summable (fun n : (S : Set ℕ) => w h n.val) := (hasSum_fintype _).summable
  exact (Summable.tsum_union_disjoint (f := w h) hd hs₀ hs).trans
    (congrArg (fun x => x + F h R) (Finset.tsum_subtype' S (w h)))

private theorem subsum (f : ℕ → ℝ) (R : Set ℕ) (ht : R ⊆ primes)
    (hs : Summable (fun p : primes => f p.val)) :
    Summable (fun n : R => f n.val) := by
  let i : R → primes := fun n => ⟨n.val, ht n.property⟩
  have hi : Function.Injective i :=
    fun _ _ h => Subtype.ext (congrArg (fun p : primes => p.val) h)
  exact hs.comp_injective hi

private theorem exchange (h : ℝ) (S T : Finset ℕ) (R : Set ℕ)
    (hs : Summable (fun p : primes => w h p.val))
    (hdis : Disjoint (↑S : Set ℕ) R) (hdis' : Disjoint (↑T : Set ℕ) R)
    (hpi : primes = (T : Set ℕ) ∪ R) :
    F h ((S : Set ℕ) ∪ R) - piSum h = (∑ n ∈ S, w h n) - ∑ p ∈ T, w h p := by
  have ht : R ⊆ primes := by rw [hpi]; exact Set.subset_union_right
  have hs' := subsum (w h) R ht hs
  have hprime : piSum h = (∑ p ∈ T, w h p) + F h R :=
    (congrArg (F h) hpi).trans (split_sum T hdis' hs')
  have hS := split_sum S hdis hs'
  exact (congrArg₂ (fun x y : ℝ => x - y) hS hprime).trans (add_sub_add_right_eq_sub _ _ _)

private theorem split_primes : primes = (↑(b.P ∪ b.Q) : Set ℕ) ∪ b.rest := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    by_cases hin : p ∈ b.P ∪ b.Q
    · exact Or.inl hin
    · exact Or.inr ⟨hp, hin⟩
  · rintro (hp | hp)
    · exact (Finset.mem_union.mp hp).elim (b.left p) (b.right p)
    · exact hp.1

theorem gap {h : ℝ} (hs : Summable (fun p : primes => w h p.val)) :
    F h b.challenger - piSum h =
      (∑ n ∈ b.products, w h n) - ∑ p ∈ b.P ∪ b.Q, w h p := by
  refine exchange h b.products (b.P ∪ b.Q) b.rest hs ?_ ?_ b.split_primes
  · exact Set.disjoint_left.mpr fun _ hm hn => b.rest_no_dvd hn hm (dvd_refl _)
  · exact Set.disjoint_left.mpr fun _ hp hn => hn.2 hp

end Blocks

theorem scaled_sum (S : Finset ℕ) :
    Tendsto (fun h : ℝ => h * ∑ n ∈ S, w h n) atTop (𝓝 (mass S)) := by
  unfold mass
  simp_rw [Finset.mul_sum]
  refine tendsto_finset_sum _ fun n _ => ?_
  have hg : Tendsto (fun h : ℝ => Real.log n / (Real.log n + h)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have hl : Tendsto (fun h : ℝ => (1 - Real.log n / (Real.log n + h)) * (1 / n : ℝ))
      atTop (𝓝 (1 / n : ℝ)) := by
    simpa using (hg.const_sub 1).mul_const (1 / n : ℝ)
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (-Real.log n)] with h hh
  have hne : Real.log n + h ≠ 0 := by linarith
  unfold w
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

end Witness

open Witness

/-- For any requested gain in the scaled sum, a single primitive set achieves it
for every sufficiently large shift. The set differs from the primes only finitely. -/
theorem eventually_large_gap (C : ℝ) :
    ∃ A : Set ℕ, Primitive A ∧ ∀ᶠ h : ℝ in atTop, C < h * (F h A - piSum h) := by
  obtain ⟨b, hp, hq⟩ := large_blocks (max (C + 2) 2)
  have hmass : mass (b.P ∪ b.Q) = mass b.P + mass b.Q := Finset.sum_union b.disj
  have hp' : C + 2 < mass b.P := lt_of_le_of_lt (le_max_left _ _) hp
  have h₁ : 2 < mass b.P := lt_of_le_of_lt (le_max_right _ _) hp
  have h₂ : 2 < mass b.Q := lt_of_le_of_lt (le_max_right _ _) hq
  have hg : C < mass b.products - mass (b.P ∪ b.Q) := by
    rw [b.products_mass, hmass]
    linarith [mul_pos (show 0 < mass b.P - 1 by linarith) (sub_pos.mpr h₂)]
  have ht := (scaled_sum b.products).sub (scaled_sum (b.P ∪ b.Q))
  refine ⟨b.challenger, b.challenger_primitive, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually (lt_mem_nhds hg)] with h hh hlt
  rw [b.gap (prime_summable hh), mul_sub]
  exact hlt

end Farhi
