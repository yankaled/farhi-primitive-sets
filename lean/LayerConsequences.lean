import LayerLimits
import Farhi.Cutoff

/- Signs -/
noncomputable section
open Filter Topology Real Asymptotics
namespace Farhi.Paper.ViaLayers

def scaled (C : ℝ) (k : ℕ) := 2^k / P2 * (value (W C 0) (layer k) - 1)

theorem next_scale (C : ℝ) :
    Tendsto (fun k : ℕ => (scaled C k - (C-Cstar)/2*k) / (log k)^2) atTop (𝓝 (-2*b)) := by
  have ho : (fun k : ℕ => log k * log (log k)) =o[atTop] (fun k : ℕ => (log k)^2) := by
    have ht : Tendsto (fun k : ℕ => log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,id_eq,sq] using
      (isBigO_refl (fun k : ℕ => log k) atTop).mul_isLittleO
        (Real.isLittleO_log_id_atTop.comp_tendsto ht)
  have hv := ((Final.theorem14.1 C).trans_isLittleO ho).tendsto_div_nhds_zero
  have hu := hv.add_const (-2*b)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hp := Farhi.log_pos (n:=k) hk
  unfold scaled
  field_simp
  ring

theorem endpoint_deficit :
    Tendsto (fun k : ℕ => 2^k/P2*(1-value (W Cstar 0) (layer k)) / (log k)^2)
      atTop (𝓝 (2*b)) := by
  have he := (next_scale Cstar).neg
  simp only [sub_self,zero_div,zero_mul,sub_zero,neg_mul,neg_neg] at he
  apply he.congr'
  exact Eventually.of_forall fun k => by unfold scaled; ring

theorem leading (C : ℝ) :
    Tendsto (fun k : ℕ => scaled C k / k) atTop (𝓝 ((C-Cstar)/2)) := by
  have hv : Tendsto (fun k : ℕ => (log k)^2/k) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n:=2)).comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have hu := ((next_scale C).mul hv).add_const ((C-Cstar)/2)
  rw [mul_zero,zero_add] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hp := Farhi.log_pos (n:=k) hk
  have hn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  field_simp
  ring

theorem all_high {C : ℝ} (hc : Cstar < C) :
    ∀ᶠ k in atTop, 1 < value (W C 0) (layer k) := by
  filter_upwards [(leading C).eventually (lt_mem_nhds
    (show 0 < (C-Cstar)/2 by linarith)),eventually_gt_atTop 0] with k hk hn
  have hp := euler_two.2
  change 0 < 2^k/P2*(value (W C 0) (layer k)-1)/(k:ℝ) at hk
  have hn' : (0:ℝ) < k := by exact_mod_cast hn
  field_simp at hk
  simp only [zero_mul] at hk
  exact sub_pos.mp (pos_of_mul_pos_right hk (by positivity))
end Farhi.Paper.ViaLayers
end

/- TailSharp -/
noncomputable section
open Filter Topology Real Asymptotics
namespace Farhi.Paper.ViaLayers

theorem lower_from_layers (f : ℕ → ℝ) (X : ℕ)
    (hs : ∀ A : Set ℕ, Primitive A → Above X A → converges f A)
    (hl : ∀ᶠ n in atTop, w 0 n ≤ f n)
    {c : ℝ} (hc : ∀ A, Primitive A → Above X A → value f A ≤ c) : 1 ≤ c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  apply le_of_tendsto plain_limit
  filter_upwards [layers_above X,layers_above N,eventually_gt_atTop 0] with k hx hn hk
  have ha := layer_primitive hk
  apply le_trans _ (hc _ ha hx)
  have hsum : Summable (fun n : layer k => f n.val) := hs (layer k) ha hx
  exact ((theorem1 (h:=(0:ℝ)) le_rfl).1 (layer k) ha).tsum_le_tsum
    (fun n : layer k => hN n.val (hn n.val n.property)) hsum

theorem corollary3 :
    (∀ X : ℕ, 1000 ≤ X → ∀ h : ℝ, -0.01 ≤ h → h ≤ 0 → TailSharp X h) ∧
    WeightedCorollary3 := by
  constructor
  · intro X hx h hh hu
    have hs := (exact_tail (by omega : 993 ≤ X) hh).1
    refine ⟨hs,?_,?_⟩
    · rintro _ ⟨A,ha,he,rfl⟩
      exact (hs _ ha he).2.le
    intro c hc
    refine lower_from_layers (w h) X (fun A ha he => (hs A ha he).1) ?_
      (fun A ha he => hc ⟨A,ha,he,rfl⟩)
    filter_upwards [eventually_ge_atTop 1000] with n hn
    have hv := Farhi.log_pos (n:=n) (by omega)
    have hp := Cutoff.log_large (n:=n) (by omega)
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < log n + h := by linarith
    unfold w
    gcongr
  · intro C hC
    filter_upwards [Disk.theorem2.1.1] with X hx
    have hs : strictTail (W C 0) X := by
      intro A ha he
      refine ⟨W_summable _ _ ha,lt_of_le_of_lt ?_ (hx A ha he).2⟩
      apply (show Summable _ from W_summable C 0 ha).tsum_le_tsum _ (hx A ha he).1
      intro n
      change W C 0 n.val ≤ W Cstar 0 n.val
      unfold W coeff
      gcongr
    refine ⟨hs,?_,?_⟩
    · rintro _ ⟨A,ha,he,rfl⟩
      exact (hs _ ha he).2.le
    intro c hc
    exact lower_from_layers _ X (fun A ha he => (hs A ha he).1)
      ((W_bounds C 0).mono fun _ hn => hn.1) (fun A ha he => hc ⟨A,ha,he,rfl⟩)

theorem plain_below : ∀ᶠ k in atTop, F 0 (layer k) < 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Disk.theorem2.1.1
  obtain ⟨M,hM⟩ := eventually_atTop.mp (W_bounds Cstar 0)
  filter_upwards [layers_above N,layers_above M,eventually_gt_atTop 0] with k hx hn hk
  have ha := layer_primitive hk
  have hs := hN _ le_rfl _ ha hx
  exact lt_of_le_of_lt (((theorem1 le_rfl).1 _ ha).tsum_le_tsum
    (fun n => (hM _ (hn n.val n.property)).1) hs.1) hs.2
end Farhi.Paper.ViaLayers
end

/- Witness -/
noncomputable section
open Filter Topology Real Asymptotics
namespace Farhi.Paper.ViaLayers

theorem witnesses {C D : ℝ} (hc : Cstar < C ∧ D = 0 ∨ C = Cstar ∧ 4*b ≤ D) (X : ℕ) :
    ∃ k : ℕ, ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ layer k ∧ Primitive (↑S : Set ℕ) ∧
      Above X (↑S : Set ℕ) ∧ 1 < ∑ n ∈ S, W C D n := by
  apply finite_witness
  rcases hc with ⟨h,rfl⟩|⟨rfl,h⟩
  · exact Disk.theorem2.1.2 _ h
  have hb := RegularEuler.B_pos
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), Disk.admissible r ∧ RegularEuler.B*r ≤ 1 := by
    filter_upwards [Disk.eventually_admissible,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : 0 < 1/RegularEuler.B))] with r hr hh
    exact ⟨hr,by linarith [(le_div_iff₀ hb).mp (show r < 1/RegularEuler.B from hh).le]⟩
  obtain ⟨r,hr,hs⟩ := he.exists
  have hi := Laplace.boundary ⟨r,shift+1,hr.1,hr.2.1,by linarith,
    AtEquality.remainders hr.2.1 AtEquality.regular (Finer.base hr hs) (Finer.added _ hr)⟩
  obtain ⟨r,K,_,_,hk,lap,pole⟩ := hi
  exact boundary_failure h hk lap (last_cancellation pole)
end Farhi.Paper.ViaLayers
end

#print axioms Farhi.Paper.ViaLayers.next_scale
#print axioms Farhi.Paper.ViaLayers.endpoint_deficit
#print axioms Farhi.Paper.ViaLayers.leading
#print axioms Farhi.Paper.ViaLayers.all_high
#print axioms Farhi.Paper.ViaLayers.lower_from_layers
#print axioms Farhi.Paper.ViaLayers.corollary3
#print axioms Farhi.Paper.ViaLayers.plain_below
#print axioms Farhi.Paper.ViaLayers.witnesses
