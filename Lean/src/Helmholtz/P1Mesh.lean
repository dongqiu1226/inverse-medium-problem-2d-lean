import Helmholtz.P1Path

/-!
Lemma 4.2, lines 883–891. Category C.
Proof by compactness of all sample values with uniform chord errors.
The approximating maps need not be continuous. Compactness of the
product over time is enough. The limiting chord inequalities themselves
give the differential equation up to both endpoints.
-/
noncomputable section
open Set Filter Helmholtz.P1Path
open scoped Topology
namespace Helmholtz.P1Mesh

abbrev Trial := ℝ × (ℝ → Phase)
def controls (Y : Phase → Phase) (ω : ℝ → ℝ) (δ : ℝ) : Set Trial :=
  {p | ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    ‖p.2 t - p.2 s - (t-s) • (p.1 • Y (p.2 s))‖ ≤
      ω ‖t-s‖ * ‖t-s‖ + δ}

theorem controls_closed {Y : Phase → Phase} (hy : Continuous Y)
    (ω : ℝ → ℝ) (δ : ℝ) : IsClosed (controls Y ω δ) := by
  unfold controls
  simp only [ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  fun_prop

theorem exact_path {Y : Phase → Phase} {ω : ℝ → ℝ}
    (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {p : Trial} (h : p ∈ controls Y ω 0) :
    ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt p.2 (p.1 • Y (p.2 s)) (Icc 0 1) s := by
  intro s hs
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hn : Tendsto (fun t : ℝ => ‖t-s‖) (𝓝[Icc 0 1] s) (𝓝 0) := by
    simpa using (((continuousAt_id.sub continuousAt_const).norm :
      ContinuousAt (fun t : ℝ => ‖t-s‖) s).continuousWithinAt
      (s:=Icc 0 1)).tendsto
  have hlim : Tendsto (fun t : ℝ => ω ‖t-s‖) (𝓝[Icc 0 1] s) (𝓝 0) := by
    simpa only [Function.comp_def,hz] using ho.tendsto.comp hn
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hc)] with t ht hlt
  have he := h s hs t ht
  rw [add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg _))

/-- The trajectory may have positive, negative or zero total time.
The closed set S records the allowed time, initial and final phase.
The common compact K bounds the endpoints and the entire trial chain. -/
theorem mesh_gap {Y : Phase → Phase} (hy : Continuous Y)
    {ω : ℝ → ℝ} (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Phase} (hk : IsCompact K) (T : ℝ)
    {S : Set (ℝ × Phase × Phase)} (hs : IsClosed S)
    (sep : ∀ (t : ℝ) (u : ℝ → Phase), |t| ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Y (u s)) (Icc 0 1) s) →
      (t,u 0,u 1) ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (u : ℝ → Phase), |t| ≤ T →
      (∀ s, u s ∈ K) → (t,u 0,u 1) ∈ S → (t,u) ∉ controls Y ω δ := by
  let B : Set Trial := Icc (-T) T ×ˢ Set.pi univ (fun _ : ℝ => K)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_univ_pi fun _ => hk)
  let eval : Trial → ℝ × Phase × Phase := fun p => (p.1,p.2 0,p.2 1)
  have hS : IsClosed (eval ⁻¹' S) := hs.preimage (by unfold eval; fun_prop)
  let A := fun r : Set.Ioi (0:ℝ) => B ∩ (eval ⁻¹' S) ∩ controls Y ω r
  have hA (r : Set.Ioi (0:ℝ)) : IsCompact (A r) :=
    (hB.inter_right hS).inter_right (controls_closed hy ω r)
  have mono : Monotone A := by
    intro r q hr p hp
    refine ⟨hp.1,?_⟩
    intro s hs t ht
    exact (hp.2 s hs t ht).trans (add_le_add_right (show r.val ≤ q.val from hr) _)
  have ha : Directed (· ⊇ ·) A :=
    fun r q => ⟨min r q, mono (min_le_left _ _), mono (min_le_right _ _)⟩
  by_contra! bad
  have hn (r : Set.Ioi (0:ℝ)) : (A r).Nonempty := by
    obtain ⟨t,u,ht,hu,hend,hc⟩ := bad r r.2
    exact ⟨(t,u),⟨⟨abs_le.mp ht,fun i _ => hu i⟩,hend⟩,hc⟩
  let _ : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,by simp⟩⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A ha hn hA (fun r => (hA r).isClosed)
  have hm := mem_iInter.mp hp
  have h1 := (hm ⟨1,by simp⟩).1
  have hzero : p ∈ controls Y ω 0 := by
    intro s hs t ht
    rw [add_zero]
    apply le_of_forall_pos_le_add
    intro r hr
    exact (hm ⟨r,hr⟩).2 s hs t ht
  exact sep p.1 p.2 (abs_le.mpr h1.1.1) (fun i _ => h1.1.2 i (mem_univ _))
    (exact_path ho hz hzero) h1.2

#print axioms controls_closed
#print axioms exact_path
#print axioms mesh_gap
end Helmholtz.P1Mesh
end

