import JetIdentification

/- The convergence is uniform on the whole plane. Outside the fixed
support the values and derivatives coincide. On the closed disk a
moving point of bad approximation would have a convergent subsequence. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {f : ℕ → Plane → ℝ} {C R : ℝ} {p : Plane → FirstJet}

theorem jet_moving_point (hm : ∀ i, Coefficient (f i) C)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x)))
    {x : ℕ → Plane} {z : Plane} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => dist (evalJet (f (k i)) (x i)) (p (x i))) atTop (𝓝 0) := by
  have hv := ((ha z).comp hk).dist (show Tendsto (fun _ : ℕ => p z) atTop (𝓝 (p z)) from tendsto_const_nhds)
  rw [dist_self] at hv
  have ht := (hx.dist (show Tendsto (fun _ : ℕ => z) atTop (𝓝 z) from tendsto_const_nhds)).const_mul C
  rw [dist_self,mul_zero] at ht
  have hu := (ht.add hv).add ht
  simp only [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · exact fun i => dist_nonneg
  intro i
  have h₁ := dist_triangle (evalJet (f (k i)) (x i)) (evalJet (f (k i)) z) (p (x i))
  have h₂ := dist_triangle (evalJet (f (k i)) z) (p z) (p (x i))
  have h₃ := jet_limit_lip hm ha (x i) z
  rw [dist_comm (p (x i)) (p z)] at h₃
  change dist (evalJet (f (k i)) (x i)) (p (x i)) ≤
    C*dist (x i) z + dist (evalJet (f (k i)) z) (p z) + C*dist (x i) z
  linarith [(hm (k i)).jet_dist (x i) z]

theorem jet_uniform (hm : ∀ i, Coefficient (f i) C) (hf : ∀ i, flatOutside (f i) R)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ z, dist (evalJet (f i) z) (p z) ≤ δ := by
  rw [eventually_atTop]
  by_contra! h
  choose k hk x hx using h
  have hball (i : ℕ) : x i ∈ closedBall (0:Plane) R := by
    rw [mem_closedBall,dist_zero_right]
    by_contra! hout
    have hbad := hx i
    rw [jet_limit_outside hf ha _ hout,evalJet,(hf (k i)) _ hout,
      (hf (k i)).deriv hout,dist_self] at hbad
    exact (not_lt_of_ge hδ.le) hbad
  obtain ⟨z,_,σ,hσ,hx'⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hball
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hlim := jet_moving_point hm ha (ht.comp hσ.tendsto_atTop) hx'
  obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hx (σ i)).le) hi

theorem jets_converge (hm : ∀ i, Coefficient (f i) C) (hf : ∀ i, flatOutside (f i) R)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x))) :
    convergesC1 f (fun z => (p z).1) := by
  intro δ hδ
  filter_upwards [jet_uniform hm hf ha δ hδ] with i hi
  intro z
  have hu := hi z
  rw [dist_eq_norm,Prod.norm_def,max_le_iff] at hu
  rw [(coordinate_limit hm ha z).fderiv,← Real.norm_eq_abs]
  exact hu

theorem extract_medium (hm : ∀ i, Coefficient (f i) C) (hf : ∀ i, flatOutside (f i) R) :
    ∃ m : Plane → ℝ, Coefficient m C ∧ flatOutside m R ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ convergesC1 (fun i => f (σ i)) m := by
  let d := TopologicalSpace.denseSeq Plane
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨σ,hσ,hs⟩ := sampled_jets hm d
  let a := fun i => f (σ i)
  have hm' (i : ℕ) : Coefficient (a i) C := hm (σ i)
  have hf' (i : ℕ) : flatOutside (a i) R := hf (σ i)
  choose p ha using dense_jet_limit hm' hd hs
  refine ⟨fun z => (p z).1,jet_limit_coeff hm' ha,?_,σ,hσ,jets_converge hm' hf' ha⟩
  intro z hz
  exact congrArg Prod.fst (jet_limit_outside hf' ha z hz)

#print axioms jet_moving_point
#print axioms jet_uniform
#print axioms jets_converge
#print axioms extract_medium
end Helmholtz.Concentration.Virial
end
