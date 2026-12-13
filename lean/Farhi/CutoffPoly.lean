import Farhi.CutoffDefs

/-!
# An integer certificate for positivity on a half-line

The update multiplies the common denominator by `x + a`. It multiplies
the old numerator by the same factor and adds `u * (x + b)` times the old
denominator. Keep positive and negative contributions to every numerator
coefficient in separate vectors of natural numbers.

To evaluate the test efficiently in the kernel, use Kronecker substitution.
Evaluate the two numerator vectors at one and at `2^3072`. The values at one
bound all the coefficients. If both are below the radix, the digits of each
large value are exactly its coefficients, with no carries. Comparing digits
then checks all the coefficient inequalities.
-/

namespace Farhi.Cutoff

def cutoff (e : ℕ) : ℕ := 6900 - 694*e

structure Triple where
  pos : ℕ
  neg : ℕ
  base : ℕ

def start : Triple := ⟨0,1000000,1⟩

def packStep (x e : ℕ) (T : Triple) (p : ℕ × ℤ) : Triple :=
  let a := x + (cutoff e + 1000*p.1)
  let b := x + (cutoff e + 693*e - 10)
  ⟨a*T.pos + p.2.toNat*b*T.base,
    a*T.neg + (-p.2).toNat*b*T.base,
    a*T.base⟩

def pack (x e : ℕ) (L : List (ℕ × ℤ)) : Triple := L.foldl (packStep x e) start

def radix : ℕ := 2^3072

def dominates : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, n => decide (n % radix ≤ p % radix) && dominates k (p / radix) (n / radix)

def passes (e : ℕ) (L : List (ℕ × ℤ)) : Bool :=
  let size := pack 1 e L
  let big := pack radix e L
  L.all (fun p => decide (0 < p.1)) &&
  decide (size.pos < radix) &&
  decide (size.neg < radix) &&
  decide (big.neg % radix < big.pos % radix) &&
  dominates (L.length+1) big.pos big.neg

abbrev PolyPair := List Triple

/-- The three columns store nonnegative coefficients, in ascending degree. -/
def update (a b u v : ℕ) : ℕ → ℕ → ℕ → PolyPair → PolyPair
  | p, q, r, [] => [⟨p,q,r⟩]
  | p, q, r, ⟨f,g,h⟩ :: L =>
      ⟨p + a*f + u*b*h, q + a*g + v*b*h, r + a*h⟩ ::
        update a b u v (f + u*h) (g + v*h) h L

def step (e : ℕ) (L : PolyPair) (t : ℕ × ℤ) : PolyPair :=
  update (cutoff e + 1000*t.1) (cutoff e + 693*e - 10) t.2.toNat (-t.2).toNat 0 0 0 L

def run (e : ℕ) (L : List (ℕ × ℤ)) : PolyPair := L.foldl (step e) [start]

def horner {R : Type} [CommSemiring R] (f : Triple → ℕ) (x : R) : PolyPair → R
  | [] => 0
  | t :: L => (f t : R) + x * horner f x L

open Triple

private theorem eval_update {R : Type} [CommSemiring R] (x : R)
    (a b u v p q r : ℕ) (L : PolyPair) :
    horner pos x (update a b u v p q r L) =
      p + (x+a)*horner pos x L + u*(x+b)*horner base x L ∧
    horner neg x (update a b u v p q r L) =
      q + (x+a)*horner neg x L + v*(x+b)*horner base x L ∧
    horner base x (update a b u v p q r L) =
      r + (x+a)*horner base x L := by
  induction L generalizing p q r with
  | nil => simp [update, horner]
  | cons t L ih =>
    rcases t with ⟨f,g,h⟩
    obtain ⟨hp,hq,hr⟩ := ih (f+u*h) (g+v*h) h
    simp only [update, horner, hp, hq, hr, Nat.cast_add, Nat.cast_mul]
    exact ⟨by ring, by ring, by ring⟩

private theorem update_length (a b u v p q r : ℕ) (L : PolyPair) :
    (update a b u v p q r L).length = L.length + 1 := by
  induction L generalizing p q r with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨f,g,h⟩
    simp [update, ih]

private theorem fold_length (e : ℕ) (C : PolyPair) (L : List (ℕ × ℤ)) :
    (L.foldl (step e) C).length = L.length + C.length := by
  induction L generalizing C with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons, ih, step, update_length, List.length_cons]
    omega

def asNat (x : ℕ) (L : PolyPair) : Triple :=
  ⟨horner pos x L, horner neg x L, horner base x L⟩

private theorem step_pack (x e : ℕ) (C : PolyPair) (p : ℕ × ℤ) :
    asNat x (step e C p) = packStep x e (asNat x C) p := by
  obtain ⟨hp,hn,hd⟩ := eval_update x (cutoff e + 1000*p.1) (cutoff e + 693*e - 10)
    p.2.toNat (-p.2).toNat 0 0 0 C
  simp only [asNat, step, packStep, hp, hn, hd, Nat.cast_id, zero_add]

private theorem fold_pack (x e : ℕ) (C : PolyPair) (L : List (ℕ × ℤ)) :
    asNat x (L.foldl (step e) C) = L.foldl (packStep x e) (asNat x C) := by
  induction L generalizing C with
  | nil => rfl
  | cons p L ih => rw [List.foldl_cons, ih, step_pack, List.foldl_cons]

private theorem pack_eq (x e : ℕ) (L : List (ℕ × ℤ)) :
    pack x e L = asNat x (run e L) := by
  rw [run, fold_pack, pack]
  simp [asNat, horner, start]

noncomputable section

def num (x : ℝ) (C : PolyPair) : ℝ := horner pos x C - horner neg x C
def den (x : ℝ) (C : PolyPair) : ℝ := horner base x C

private theorem digit {a : ℕ} (ha : a < radix) (b : ℕ) :
    (a + radix*b) % radix = a ∧ (a + radix*b) / radix = b := by
  have hpos : 0 < radix := (Nat.zero_le a).trans_lt ha
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add]
  exact ⟨rfl,rfl⟩

private theorem digits_sound (L : PolyPair)
    (h₁ : horner pos (1:ℕ) L < radix) (h₂ : horner neg (1:ℕ) L < radix)
    (hd : dominates L.length (horner pos radix L) (horner neg radix L) = true)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ num x L ∧
      (horner neg radix L % radix < horner pos radix L % radix → 0 < num x L) := by
  induction L with
  | nil => simp [num, horner]
  | cons t L ih =>
    simp only [horner, Nat.cast_id, one_mul] at h₁ h₂
    have hp : t.pos < radix := lt_of_le_of_lt (Nat.le_add_right _ _) h₁
    have hn : t.neg < radix := lt_of_le_of_lt (Nat.le_add_right _ _) h₂
    obtain ⟨hp₁,hp₂⟩ := digit hp (horner pos radix L)
    obtain ⟨hn₁,hn₂⟩ := digit hn (horner neg radix L)
    simp only [List.length_cons, dominates, horner, Nat.cast_id, hp₁, hp₂, hn₁, hn₂,
      Bool.and_eq_true, decide_eq_true_eq] at hd
    have htail := (ih (lt_of_le_of_lt (Nat.le_add_left _ _) h₁)
      (lt_of_le_of_lt (Nat.le_add_left _ _) h₂) hd.2).1
    have he : num x (t::L) = ((t.pos:ℝ)-t.neg) + x * num x L := by
      simp only [num,horner]
      ring
    rw [he]
    simp only [horner, Nat.cast_id, hp₁, hn₁]
    exact ⟨add_nonneg (sub_nonneg.mpr (by exact_mod_cast hd.1)) (mul_nonneg hx htail),
      fun he => add_pos_of_pos_of_nonneg (sub_pos.mpr (by exact_mod_cast he)) (mul_nonneg hx htail)⟩

private theorem num_of_passes {e : ℕ} {L : List (ℕ × ℤ)} (h : passes e L = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < num x (run e L) := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, pack_eq, asNat] at h
  obtain ⟨⟨⟨⟨_,hp⟩,hn⟩,hstrict⟩,hd⟩ := h
  have hlen : (run e L).length = L.length + 1 := fold_length e [start] L
  rw [← hlen] at hd
  exact (digits_sound _ hp hn hd hx).2 hstrict

private theorem step_formula (e : ℕ) (C : PolyPair) (p : ℕ × ℤ) (x : ℝ) :
    num x (step e C p) =
      (x + ((cutoff e:ℝ) + 1000*p.1)) * num x C +
        p.2 * (x + ((cutoff e:ℝ) + 693*e - 10)) * den x C ∧
    den x (step e C p) = (x + ((cutoff e:ℝ) + 1000*p.1)) * den x C := by
  obtain ⟨hp,hn,hd⟩ := eval_update x (cutoff e + 1000*p.1) (cutoff e + 693*e - 10)
    p.2.toNat (-p.2).toNat 0 0 0 C
  have hm : 10 ≤ cutoff e + 693*e := by unfold cutoff; omega
  have hcast : (p.2.toNat:ℝ) - ((-p.2).toNat:ℝ) = (p.2:ℝ) := by
    exact_mod_cast (show (p.2.toNat:ℤ) - ((-p.2).toNat:ℤ) = p.2 by omega)
  simp only [num, den, step, hp, hn, hd, Nat.cast_sub hm, Nat.cast_zero, zero_add]
  push_cast
  refine ⟨?_, rfl⟩
  rw [← hcast]
  ring

private theorem step_eval (e : ℕ) (C : PolyPair) (p : ℕ × ℤ) (hp : 0 < p.1)
    (l x y : ℝ) (hl : 0 ≤ l) (hx : x = 1000*l - cutoff e)
    (hden : 0 < den x C) (hnum : num x C = den x C * y) :
    0 < den x (step e C p) ∧ num x (step e C p) =
      den x (step e C p) * (y + (l + 0.693*e - 0.01) * (p.2 / (l + p.1))) := by
  have h₁ : x + ((cutoff e : ℝ) + 1000*p.1) = 1000*(l + p.1) := by rw [hx]; ring
  have h₂ : x + ((cutoff e : ℝ) + 693*e - 10) = 1000*(l + 0.693*e - 0.01) := by rw [hx]; ring
  have hp' : 0 < l + (p.1:ℝ) := by positivity
  obtain ⟨hn, hd⟩ := step_formula e C p x
  rw [hn, hd, hnum, h₁, h₂]
  constructor
  · positivity
  · field_simp

private theorem fold_eval (e : ℕ) (C : PolyPair) (L : List (ℕ × ℤ))
    (hL : ∀ p ∈ L, 0 < p.1)
    (l x y : ℝ) (hl : 0 ≤ l) (hx : x = 1000*l - cutoff e)
    (hden : 0 < den x C) (hnum : num x C = den x C * y) :
    0 < den x (L.foldl (step e) C) ∧ num x (L.foldl (step e) C) =
      den x (L.foldl (step e) C) * (y + (l + 0.693*e - 0.01) * value L l) := by
  induction L generalizing C y with
  | nil => simpa [value] using And.intro hden hnum
  | cons p L ih =>
    obtain ⟨hd,hn⟩ := step_eval e C p (hL _ (by simp)) l x y hl hx hden hnum
    have hv : value (p :: L) l = (p.2:ℝ) / (l+p.1) + value L l := by simp [value]
    rw [List.foldl_cons, hv, mul_add (l+0.693*e-0.01), ← add_assoc y]
    exact ih _ (fun p hp => hL p (by simp [hp])) _ hd hn

/-- A fully evaluated Boolean check implies the inequality for the entire
half-line of real parameters. No sampling of real values is involved. -/
theorem passes_sound {e : ℕ} {L : List (ℕ × ℤ)} (h : passes e L = true)
    {l : ℝ} (hl : 0 ≤ l) (hlo : 6.9 - 0.694*e ≤ l) :
    20*50000 < (l + 0.693*e - 0.01) * value L l := by
  have hL : ∀ p ∈ L, 0 < p.1 := by
    simp only [passes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  let x := 1000*l - cutoff e
  have hx : 0 ≤ x := by
    unfold x cutoff
    by_cases he : 694*e ≤ 6900
    · rw [Nat.cast_sub he]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he), Nat.cast_zero]
      linarith
  obtain ⟨hd,hn⟩ := fold_eval e [start] L hL l x (-1000000) hl rfl
    (by norm_num [den, horner, start]) (by norm_num [num, den, horner, start])
  have hpos := num_of_passes h hx
  unfold run at hpos
  rw [hn] at hpos
  have hg := pos_of_mul_pos_right hpos hd.le
  linarith

end
end Farhi.Cutoff

