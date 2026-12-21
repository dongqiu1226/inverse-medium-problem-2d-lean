import P1S5OpticalField
import P1S5FixedFlight

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642, 1665–1672.
A sequence of unit-speed rays remaining in the observation disk for
arbitrarily long times would have a trapped limit ray. This argument
also covers a limit tangent to the boundary.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
variable {S : Set Medium} {n : Medium} {b R t : ℝ}

abbrev PhaseState := Plane × Plane

def unitEnergy (n : Medium) (z : PhaseState) := n.n z.1 * ‖z.2‖^2

def resides (n : Medium) (b T : ℝ) (x : ℝ → PhaseState) :=
  (∀ s, HasDerivAt x (geodesicField n (x s)) s) ∧
  ∀ s ∈ Icc 0 T, ‖(x s).1‖ ≤ b ∧ unitEnergy n (x s) = 1

theorem residence_bound {c : ℝ} (hc : 0 < c) (hn : ∀ y, c ≤ n.n y)
    {z : PhaseState} (hz : ‖z.1‖ ≤ b ∧ unitEnergy n z = 1) :
    z ∈ closedBall (0:PhaseState) (max b (Real.sqrt (1/c))) := by
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le_max hz.1 (Real.le_sqrt_of_sq_le ?_)
  rw [le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hn z.1) (sq_nonneg _)).trans_eq hz.2

theorem energy_joint (hs : SimpleFamily S) :
    Continuous (fun p : Param S × PhaseState => unitEnergy (media hs p.1) p.2) := by
  have hp : Continuous (fun p : Param S × PhaseState => (p.1,p.2.1)) := by fun_prop
  exact ((evaluation hs).comp hp).mul ((continuous_snd.comp continuous_snd).norm.pow 2)

theorem escaping_solution (hs : SimpleDisc n b) {z : PhaseState}
    (hz : ‖z.1‖ ≤ b) (he : unitEnergy n z = 1) :
    ∃ (x : ℝ → PhaseState) (t : ℝ), x 0 = z ∧
      (∀ s, HasDerivAt x (geodesicField n (x s)) s) ∧ 0 < t ∧ b < ‖(x t).1‖ := by
  obtain ⟨flow,_,h₁,h₂,_⟩ := hs.2.2 _ (mem_closedBall_zero_iff.mpr hz)
  have hn : z.2 ≠ 0 := by
    intro h
    simp [unitEnergy,h] at he
  obtain ⟨t,ht,h⟩ := h₂ _ hn
  have hx := (h₁ z.2).1
  exact ⟨flow z.2,t,hx.1,hx.2,ht,h⟩

theorem long_flights_impossible (hs : SimpleFamily S) {A : ℕ → Param S} {a : Param S}
    {x : ℕ → ℝ → PhaseState} {z : PhaseState} (ha : Tendsto A atTop (𝓝 a))
    (hz : Tendsto (fun i => x i 0) atTop (𝓝 z)) (hd : SimpleDisc (media hs a) b)
    {d : ℕ → ℝ} (hd₀ : ∀ i, 0 ≤ d i) (hd' : Tendsto d atTop atTop)
    (hx : ∀ i, resides (media hs (A i)) b (d i) (x i))
    (hr : ∀ i, ∀ t ∈ Icc 0 (d i), x i t ∈ closedBall 0 R) : False := by
  have h₀ (i : ℕ) := (hx i).2 0 ⟨le_rfl,hd₀ i⟩
  have hl : ‖z.1‖ ≤ b := le_of_tendsto hz.fst_nhds.norm (Eventually.of_forall fun i => (h₀ i).1)
  have he : unitEnergy (media hs a) z = 1 :=
    tendsto_nhds_unique ((energy_joint hs).continuousAt.tendsto.comp (ha.prodMk_nhds hz))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h₀ i).2.symm))
  obtain ⟨y,s,hy₀,hy,hs',hout⟩ := escaping_solution hd hl he
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=s)).exists_bound_of_continuousOn hyc.continuousOn
  obtain ⟨K,hK⟩ := (field_c1 hd.2.1).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:PhaseState) (max R M)) (isCompact_closedBall _ _)
  have ht : Tendsto (fun i => x i s) atTop (𝓝 (y s)) := by
    refine fixed_flight hs'.le (field_uniform hs ha (max R M)) hK
      (fun i => (hx i).1) hy ?_ ?_ (by rwa [hy₀])
    · filter_upwards [hd'.eventually (eventually_ge_atTop s)] with i hi
      exact fun t h => closedBall_subset_closedBall (le_max_left _ _)
        (hr i t ⟨h.1,h.2.trans hi⟩)
    intro t ht
    exact mem_closedBall_zero_iff.mpr ((hM t ht).trans (le_max_right _ _))
  apply hout.not_ge
  apply le_of_tendsto ht.fst_nhds.norm
  filter_upwards [hd'.eventually (eventually_ge_atTop s)] with i hi
  exact ((hx i).2 s ⟨hs'.le,hi⟩).1

theorem uniform_escape (hs : SimpleFamily S) (hne : S.Nonempty)
    (hb : ∀ a, SimpleDisc (media hs a) b) :
    ∃ T : ℝ, 0 < T ∧ ∀ a, ∀ x, ¬ resides (media hs a) b T x := by
  by_contra! h
  obtain ⟨c,hc,_,hm⟩ := uniform_positive hs hne
  let R := max b (Real.sqrt (1/c))
  have hseq (i : ℕ) := h (i+1) (by positivity)
  choose A x hx using hseq
  have hr (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 ((i:ℝ)+1)) :
      x i t ∈ closedBall (0:PhaseState) R :=
    residence_bound hc (hm (A i)) ((hx i).2 t ht)
  let : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hk := (isCompact_univ (X:=Param S)).prod (isCompact_closedBall (0:PhaseState) R)
  obtain ⟨p,_,φ,hφ,ht⟩ := hk.tendsto_subseq (x:=fun i => (A i,x i 0))
    (fun i => ⟨mem_univ _,hr i 0 ⟨le_rfl,by positivity⟩⟩)
  refine long_flights_impossible (A:=A ∘ φ) (x:=x ∘ φ) (z:=p.2)
    (d:=fun i => (φ i:ℝ)+1) hs ht.fst_nhds ht.snd_nhds (hb p.1)
    (fun _ => by positivity) ?_ (fun i => hx (φ i)) (fun i => hr (φ i))
  exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

#print axioms residence_bound
#print axioms energy_joint
#print axioms escaping_solution
#print axioms long_flights_impossible
#print axioms uniform_escape
end Helmholtz.Interfaces.RayForms
end
