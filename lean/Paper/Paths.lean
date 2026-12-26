import Paper.Row

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi.Paper.Chain

structure State (k : ℕ) where
  X : ℝ → ℕ
  meas : Measurable X
  lower : ∀ m : ℕ, 0 < m → Ω m = k → budget m ≤ μ.real (X ⁻¹' {m})

def start : State 0 where
  X := fun _ => 1
  meas := measurable_const
  lower m hm he := by
    have h := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp he).resolve_left hm.ne'
    subst m
    simp [budget]

variable {k : ℕ}
def Advances (s : State k) (u : State (k+1)) :=
  (∀ x, legal (s.X x) (u.X x)) ∧
  ∀ m : ℕ, 0 < m → Ω m = k → ∀ n, f m n ≤ μ.real (s.X ⁻¹' {m} ∩ u.X ⁻¹' {n})

theorem advance (s : State k) : ∃ u : State (k+1), Advances s u := by
  have hr (m : ℕ) : ∃ Y : ℝ → ℕ, Measurable Y ∧ (∀ x, legal m (Y x)) ∧
      (0 < m → Ω m = k → ∀ n, f m n ≤ μ.real (s.X ⁻¹' {m} ∩ Y ⁻¹' {n})) := by
    by_cases h : 0 < m ∧ Ω m = k
    · obtain ⟨Y,hY,hstep,hv⟩ := row (s.meas (measurableSet_singleton m)) m (nn m) (supports m)
        (fun S => (bounded h.1 S).trans (s.lower m h.1 h.2))
      exact ⟨Y,hY,hstep,fun _ _ => hv⟩
    · exact ⟨fun _ => m*2,measurable_const, fun _ => ⟨2,Nat.prime_two,rfl⟩,
        fun hm hk => (h ⟨hm,hk⟩).elim⟩
  choose Y hY hs hv using hr
  let Z := fun x => Y (s.X x) x
  have hm : Measurable Z := by
    apply measurable_to_countable
    intro x
    have he : Z ⁻¹' {Z x} = ⋃ m, s.X ⁻¹' {m} ∩ (Y m) ⁻¹' {Z x} := by
      ext y
      simp [Z]
    rw [he]
    exact MeasurableSet.iUnion fun m =>
      (s.meas (measurableSet_singleton _)).inter (hY m (measurableSet_singleton _))
  have hrow (m : ℕ) (hp : 0 < m) (hk : Ω m = k) (n : ℕ) :
      f m n ≤ μ.real (s.X ⁻¹' {m} ∩ Z ⁻¹' {n}) := by
    refine (hv m hp hk n).trans (measureReal_mono ?_)
    intro x hx
    exact ⟨hx.1, by change Y (s.X x) x = n; rw [show s.X x = m from hx.1]; exact hx.2⟩
  have hlo (n : ℕ) (hn : 0 < n) (hk : Ω n = k+1) : budget n ≤ μ.real (Z ⁻¹' {n}) := by
    have hn' : 2 ≤ n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    let E := fun m => s.X ⁻¹' {m} ∩ Z ⁻¹' {n}
    have hd : (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint E := by
      intro a _ b _ hab
      exact disjoint_left.mpr fun x hx hy =>
        hab ((show s.X x = a from hx.1).symm.trans hy.1)
    have hme (m : ℕ) : MeasurableSet (E m) :=
      (s.meas (measurableSet_singleton _)).inter (hm (measurableSet_singleton _))
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 n, f m n := supplies hn'
      _ ≤ ∑ m ∈ Finset.Icc 1 n, μ.real (E m) := by
        apply Finset.sum_le_sum
        intro m hmem
        have hpos : 0 < m := (Finset.mem_Icc.mp hmem).1
        rcases (nn m n).eq_or_lt with he|he
        · exact he.symm.trans_le measureReal_nonneg
        obtain ⟨p,hp,heq⟩ := supports m n he
        rw [heq, ArithmeticFunction.cardFactors_mul hpos.ne' hp.ne_zero,
            ArithmeticFunction.cardFactors_apply_prime hp] at hk
        exact hrow m hpos (Nat.succ.inj hk) n
      _ = μ.real (⋃ m ∈ Finset.Icc 1 n, E m) :=
        (measureReal_biUnion_finset hd (fun m _ => hme m)).symm
      _ ≤ _ := measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  exact ⟨⟨Z,hm,hlo⟩,fun x => hs _ x,hrow⟩

def state : (k : ℕ) → State k := Nat.rec start (fun _ s => (advance s).choose)
theorem next_step (k : ℕ) : Advances (state k) (state (k+1)) := (advance (state k)).choose_spec

def path (k : ℕ) := (state k).X
theorem saturated (x : ℝ) : path 0 x = 1 ∧ ∀ k, legal (path k x) (path (k+1) x) :=
  ⟨rfl,fun k => (next_step k).1 x⟩
end Farhi.Paper.Chain
