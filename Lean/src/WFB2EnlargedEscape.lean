import P1S5UniformFlight

/-! Lemma 5.5, lines 1629–1642, 1665–1668. Preserve a fixed escape
time on a strictly larger disk by passing to a limiting trajectory.
No enlarged-disk simplicity or flow continuity in the exterior is
assumed. The endpoint uniqueness and exponential derivative conditions
of SimpleDisc are separate from this nontrapping conclusion. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1800000
variable {S : Set Medium} {T R : ℝ}

theorem limiting_residence (hs : SimpleFamily S) (hT : 0 ≤ T)
    {A : ℕ → Param S} {a : Param S} {x : ℕ → ℝ → PhaseState}
    {z : PhaseState} {b : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hz : Tendsto (fun i => x i 0) atTop (𝓝 z))
    (hb : Tendsto b atTop (𝓝 1))
    (hx : ∀ i, resides (media hs (A i)) (b i) T (x i))
    (hr : ∀ i, ∀ t ∈ Icc 0 T, x i t ∈ closedBall 0 R) :
    ∃ y, resides (media hs a) 1 T y := by
  have h₀ (i : ℕ) := (hx i).2 0 ⟨le_rfl,hT⟩
  have hl : ‖z.1‖ ≤ 1 :=
    le_of_tendsto_of_tendsto hz.fst_nhds.norm hb (Eventually.of_forall fun i => (h₀ i).1)
  have he : unitEnergy (media hs a) z = 1 :=
    tendsto_nhds_unique ((energy_joint hs).continuousAt.tendsto.comp (ha.prodMk_nhds hz))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h₀ i).2.symm))
  have hd := (media_spec hs a).2.1
  obtain ⟨y,_,hy₀,hy,_,_⟩ := escaping_solution hd hl he
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn hyc.continuousOn
  obtain ⟨K,hK⟩ := (field_c1 hd.2.1).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:PhaseState) (max R M)) (isCompact_closedBall _ _)
  refine ⟨y,hy,?_⟩
  intro s hs'
  have ht : Tendsto (fun i => x i s) atTop (𝓝 (y s)) := by
    refine fixed_flight hs'.1 (field_uniform hs ha (max R M)) hK
      (fun i => (hx i).1) hy ?_ ?_ (by rwa [hy₀])
    · exact Eventually.of_forall fun i t h => closedBall_subset_closedBall (le_max_left _ _)
        (hr i t ⟨h.1,h.2.trans hs'.2⟩)
    intro t ht
    exact mem_closedBall_zero_iff.mpr ((hM t ⟨ht.1,ht.2.trans hs'.2⟩).trans (le_max_right _ _))
  exact ⟨le_of_tendsto_of_tendsto ht.fst_nhds.norm hb
      (Eventually.of_forall fun i => ((hx i).2 s hs').1),
    tendsto_nhds_unique ((energy_joint hs).continuousAt.tendsto.comp (ha.prodMk_nhds ht))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((hx i).2 s hs').2.symm))⟩

theorem enlarge_escape_time (hs : SimpleFamily S) (hne : S.Nonempty) (hT : 0 ≤ T)
    (h : ∀ a, ∀ x, ¬ resides (media hs a) 1 T x) :
    ∃ b : ℝ, 1 < b ∧ ∀ a, ∀ x, ¬ resides (media hs a) b T x := by
  by_contra! hbad
  let b := fun i : ℕ => 1 + 1/((i:ℝ)+1)
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hb' (i : ℕ) : b i ≤ 2 := by
    have hh : 1 / ((i:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    unfold b
    linarith
  choose A x hx using fun i : ℕ => hbad (b i) (by unfold b; exact lt_add_of_pos_right _ (by positivity))
  obtain ⟨c,hc,_,hm⟩ := uniform_positive hs hne
  let R := max 2 (Real.sqrt (1/c))
  have hr (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      x i t ∈ closedBall (0:PhaseState) R := by
    have hu := (hx i).2 t ht
    exact residence_bound (b:=2) hc (hm (A i)) ⟨hu.1.trans (hb' i),hu.2⟩
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hk := (isCompact_univ (X:=Param S)).prod (isCompact_closedBall (0:PhaseState) R)
  obtain ⟨p,_,φ,hφ,ht⟩ := hk.tendsto_subseq (x:=fun i => (A i,x i 0))
    (fun i => ⟨mem_univ _,hr i 0 ⟨le_rfl,hT⟩⟩)
  obtain ⟨y,hy⟩ := limiting_residence (A:=A ∘ φ) (x:=x ∘ φ) (z:=p.2) (b:=b ∘ φ)
    hs hT ht.fst_nhds ht.snd_nhds (hb.comp hφ.tendsto_atTop)
    (fun i => hx (φ i)) (fun i => hr (φ i))
  exact h p.1 y hy

theorem simple_family_enlarged_escape (hs : SimpleFamily S) :
    ∃ b T : ℝ, 1 < b ∧ 0 < T ∧ ∀ a, ∀ x, ¬ resides (media hs a) b T x := by
  by_cases hne : S.Nonempty
  · obtain ⟨t,ht,h⟩ := uniform_escape (b:=1) hs hne (fun a => (media_spec hs a).2.1)
    obtain ⟨b,hb,hb'⟩ := enlarge_escape_time hs hne ht.le h
    exact ⟨b,t,hb,ht,hb'⟩
  refine ⟨2,1,by norm_num,one_pos,?_⟩
  intro a
  obtain ⟨F,hF,_⟩ := approach_of_closure a.property
  exact (hne ⟨_,hF 0⟩).elim

#print axioms limiting_residence
#print axioms enlarge_escape_time
#print axioms simple_family_enlarged_escape
end Helmholtz.Interfaces.RayForms
end
