import GeMotionForce

/-!
Appendix B.2, lines 2953–2964. Classification C.
At u = 0 the eikonal equation forces the constant metric coefficient
to be one throughout the open ball. Its differential is zero there.
Consequently the zero-parameter momentum on the actual ray is fixed
by the endpoints.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {μ : MetricJet} {J : ℕ} {Φ : PhaseJet} {z z' : Plane} {θ : ℝ}

theorem zero_value (hb : base_phase Φ) (he : Eikonal μ Φ J) (hz : z ∈ U) :
    metricValue μ J z 0 = 1 := by
  unfold metricValue
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos J))]
  · simp [base_metric hb he hz]
  · intro i _ hi
    rw [zero_pow hi, zero_mul]

theorem zero_force (hb : base_phase Φ) (he : Eikonal μ Φ J) (hz : z ∈ U)
    (l : Fin 2) : force μ J z l 0 = 0 := by
  have h : μ 0 =ᶠ[𝓝 z] (fun _ ↦ (1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact base_metric hb he hy
  unfold force
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos J))]
  · rw [h.fderiv_eq]
    simp
  · intro i _ hi
    rw [zero_pow hi, zero_mul]

theorem zero_travel (hm : MetricSmooth J μ) (hb : base_phase Φ)
    (he : Eikonal μ Φ J) (hz : z ∈ K) (hz' : z' ∈ K)
    (hθ : ‖z'-z‖ • direction θ = z'-z) :
    diskDistance μ J z z' 0 = ‖z'-z‖ := by
  have hc : finite_metric μ J := fun j hj ↦ (hm j hj).continuousOn.mono K_sub_U
  have h := distance_near_flat hc hz hz' (direction_unit θ) hθ
    (u := 0) (δ := 0) (fun _ hy ↦ by rw [zero_value hb he (K_sub_U hy)]; simp)
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at h
  exact h

variable {x p : Trajectory} {g : Multiplier}

theorem localSmooth.time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : localSmooth J f) :
    ContinuousOn (fun t ↦ f t 0) seg := by
  intro t ht
  exact ((hf t ht).at_point.continuousAt.comp (f := fun r : ℝ => (r, (0:ℝ))) (x := t)
    ((show Continuous (fun s : ℝ ↦ (s,(0:ℝ))) from continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt

theorem vector_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {c : E} (hc : ContinuousOn f seg)
    (hd : ∀ t ∈ interiorTime, HasDerivAt f c t) {t : ℝ} (ht : t ∈ seg) :
    f t - f 0 = t • c := by
  have hseg : Icc 0 t ⊆ seg := Icc_subset_Icc le_rfl ht.2
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f c s :=
    hd s ⟨hs.1,hs.2.trans_le ht.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono hseg) hder (show IntervalIntegrable (fun _ ↦ c) volume 0 t from
      intervalIntegrable_const)
  simpa only [intervalIntegral.integral_const,sub_zero] using he.symm

theorem flat_momentum (hb : base_phase Φ) (he : Eikonal μ Φ J)
    (hi : positionInside x) (hp : localSmooth J p) (hl : localLaws J μ x p g)
    {t : ℝ} (ht : t ∈ seg) : p t 0 = p 0 0 := by
  ext l
  have hc : ContinuousOn (fun s ↦ p s 0 l) seg := by
    intro s hs
    have h := ((hp s hs).column l).at_point.continuousAt
    exact (h.comp (f := fun r : ℝ => (r, (0:ℝ))) (x := s) ((show Continuous (fun s : ℝ ↦ (s,(0:ℝ))) from continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have hd : ∀ s ∈ interiorTime, HasDerivAt (fun r ↦ p r 0 l) 0 s := by
    intro s hs
    have h := (hl s hs).self_of_nhds.2 l
    change HasDerivAt (fun r ↦ p r 0 l) (g s 0 * force μ J (x s 0) l 0) s at h
    rw [zero_force hb he (hi s (inside hs)),mul_zero] at h
    exact h
  have hs := vector_step hc hd ht
  rw [smul_zero,sub_eq_zero] at hs
  exact hs

def speedLaw (μ : MetricJet) (J : ℕ) (z z' : Plane) (x : Trajectory)
    (g : Multiplier) : Prop :=
  ∀ t ∈ seg, ∀ᶠ u in 𝓝 (0:ℝ), g t u * metricValue μ J (x t u) u = diskDistance μ J z z' u

theorem flat_initial (hm : MetricSmooth J μ) (hb : base_phase Φ)
    (he : Eikonal μ Φ J) (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z')
    (hθ : ‖z'-z‖ • direction θ = z'-z) (hi : positionInside x)
    (hx : localSmooth J x) (hp : localSmooth J p) (hl : localLaws J μ x p g)
    (h₀ : x 0 0 = z) (h₁ : x 1 0 = z') (hs : speedLaw μ J z z' x g) :
    p 0 0 = direction θ := by
  have hd : ∀ s ∈ interiorTime,
      HasDerivAt (fun r ↦ x r 0) (‖z'-z‖ • p 0 0) s := by
    intro s h
    have hds := (hl s h).self_of_nhds.1
    change HasDerivAt (fun r ↦ x r 0) (g s 0 • p s 0) s at hds
    have hgs := (hs s (inside h)).self_of_nhds
    rw [zero_value hb he (hi s (inside h)),mul_one,zero_travel hm hb he hz hz' hθ] at hgs
    rw [hgs,flat_momentum hb he hi hp hl (inside h)] at hds
    exact hds
  have h := vector_step hx.time hd (t := 1) ⟨zero_le_one,le_rfl⟩
  rw [h₀,h₁,one_smul] at h
  have hL : ‖z'-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have heq : ‖z'-z‖ • (p 0 0 - direction θ) = 0 := by rw [smul_sub,← h,hθ,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left hL)

#print axioms zero_value
#print axioms zero_force
#print axioms zero_travel
#print axioms localSmooth.time
#print axioms vector_step
#print axioms flat_momentum
#print axioms flat_initial
end Helmholtz.Concentration.BTwo.Ge
end
