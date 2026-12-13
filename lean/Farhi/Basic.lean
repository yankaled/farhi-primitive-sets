import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset Set Filter Topology
namespace Farhi

def Primitive (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 2 ≤ n) ∧ ∀ m ∈ A, ∀ n ∈ A, m ∣ n → m = n

def primes : Set ℕ := {p | Nat.Prime p}

def w (h : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) * (Real.log (n : ℝ) + h))

def F (h : ℝ) (A : Set ℕ) : ℝ := ∑' n : A, w h n.val

def piSum (h : ℝ) : ℝ := F h primes

theorem primes_primitive : Primitive primes :=
  ⟨fun _ hp => Nat.Prime.two_le hp, fun _ hp _ hq hd =>
    ((Nat.Prime.dvd_iff_eq hq (Nat.Prime.ne_one hp)).mp hd).symm⟩

theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)

theorem w_pos {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 2 ≤ n) : 0 < w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  positivity

theorem w_anti {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) {n : ℕ} (hn : 2 ≤ n) :
    w u n ≤ w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  gcongr

theorem w_strictAnti {h u : ℝ} (hh : 0 ≤ h) (hu : h < u) {n : ℕ} (hn : 2 ≤ n) :
    w u n < w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  gcongr

end Farhi
