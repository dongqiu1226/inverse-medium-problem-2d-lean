import SphereDegree21

/-! Independence of the harmonic frame, including possible ambient
measure outside the unit sphere. The only classical sphere facts here
are orthogonality of different eigenvalues and the usual multiplicities
for the surface measure. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple}
set_option maxHeartbeats 3000000

def surfaceSet : Set Triple := {z | len2 z = 1}

theorem surface_meas : MeasurableSet surfaceSet :=
  (isClosed_eq (show Continuous len2 by unfold len2; fun_prop) continuous_const).measurableSet

def DistinctEigenvalues (ν : Measure Triple) :=
  ∀ i j : ℕ, i ≠ j → ∀ Y Z : Triple → ℂ, Harmonic i Y → Harmonic j Z →
    (∫ z in surfaceSet, conj (Y z) * Z z ∂ν) = 0

def SurfaceColumns (ν : Measure Triple) :=
  ∀ j : ℕ, ∃ Y : Fin (2*j+1) → Triple → ℂ,
    (∀ m, Harmonic j (Y m) ∧ MemLp (Y m) 2 (ν.restrict surfaceSet)) ∧
    ∀ m n, (∫ z in surfaceSet, conj (Y m z) * Y n z ∂ν) = if m = n then 1 else 0

theorem inner_on_surface {u v : Waves ν} {Y Z : Triple → ℂ}
    (hu : ⇑u =ᵐ[ν] Y) (hv : ⇑v =ᵐ[ν] surfaceSet.indicator Z) :
    inner ℂ u v = ∫ z in surfaceSet, conj (Y z) * Z z ∂ν := by
  rw [L2.inner_def,← integral_indicator surface_meas]
  apply integral_congr_ae
  filter_upwards [hu,hv] with z hz hz'
  rw [hz,hz']
  by_cases h : z ∈ surfaceSet
  · simp [h,RCLike.inner_apply,mul_comm]
  simp [h]

theorem surface_frame (columns : SurfaceColumns ν) (j : ℕ) :
    ∃ w : Fin (2*j+1) → Waves ν, Orthonormal ℂ w ∧
      ∀ m, ∃ Y, Harmonic j Y ∧ ⇑(w m) =ᵐ[ν] surfaceSet.indicator Y := by
  obtain ⟨Y,hY,orth⟩ := columns j
  have hl (m) : MemLp (surfaceSet.indicator (Y m)) 2 ν :=
    (memLp_indicator_iff_restrict surface_meas).mpr (hY m).2
  let w := fun m => (hl m).toLp _
  have hw (m) : ⇑(w m) =ᵐ[ν] surfaceSet.indicator (Y m) := (hl m).coeFn_toLp
  refine ⟨w,orthonormal_iff_ite.mpr ?_,fun m => ⟨Y m,(hY m).1,hw m⟩⟩
  intro m n
  rw [inner_on_surface (hw m) (hw n),← orth m n]
  apply setIntegral_congr_fun surface_meas
  intro z hz
  simp only [indicator_of_mem hz]

theorem surface_in_degree (orth : DistinctEigenvalues ν) (H : HarmonicBasis ν)
    {j : ℕ} {w : Waves ν} {Y : Triple → ℂ} (hy : Harmonic j Y)
    (hw : ⇑w =ᵐ[ν] surfaceSet.indicator Y) : w ∈ H.chart.D j := by
  have vanish (i : ℕ) (hi : i ≠ j) : degreePart H.basis i w = 0 := by
    rw [degree_apply]
    apply Finset.sum_eq_zero
    intro m _
    rw [H.basis.repr_apply_apply,inner_on_surface (H.represents _) hw,
      orth i j hi _ _ (H.harmonic ⟨i,m⟩) hy,zero_smul]
  have eq : w = degreePart H.basis j w := by
    apply (degree_sum H.basis w).unique
    convert! hasSum_ite_eq j (degreePart H.basis j w) using 1
    funext i
    by_cases h : i = j
    · simp [h]
    simp [h,vanish i h]
  exact eq.symm ▸ (show degreePart H.basis j w ∈ H.chart.D j from degree_mem _ _ _)

theorem degree_span (H : HarmonicBasis ν) (j : ℕ) :
    H.chart.D j = Submodule.span ℂ (Set.range (fun m : Fin (2*j+1) => H.basis ⟨j,m⟩)) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change degreePart H.basis j v ∈ _
    rw [degree_apply]
    apply Submodule.sum_mem
    intro m _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  exact harmonic_mem H j m

theorem same_degrees (orth : DistinctEigenvalues ν) (columns : SurfaceColumns ν)
    (H G : HarmonicBasis ν) : H.chart.D = G.chart.D := by
  funext j
  obtain ⟨w,hw,hs⟩ := surface_frame columns j
  have eq (B : HarmonicBasis ν) : Submodule.span ℂ (Set.range w) = B.chart.D j := by
    have hle : Submodule.span ℂ (Set.range w) ≤ B.chart.D j := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      obtain ⟨Y,hY,h⟩ := hs m
      exact surface_in_degree orth B hY h
    rw [degree_span] at hle ⊢
    have ho : Orthonormal ℂ (fun m : Fin (2*j+1) => B.basis ⟨j,m⟩) :=
      B.basis.orthonormal.comp (fun m : Fin (2*j+1) => ⟨j,m⟩) (by
        intro m n he
        simpa using he)
    letI : FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range (fun m : Fin (2*j+1) => B.basis ⟨j,m⟩))) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_eq_card hw.linearIndependent).trans (finrank_span_eq_card ho.linearIndependent).symm)
  exact (eq H).symm.trans (eq G)

theorem chart_extensionality {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S T : SphereChart X} (hd : S.D = T.D) (hu : S.U = T.U) (hp : S.P = T.P) : S = T := by
  cases S
  cases T
  congr

theorem same_harmonic_chart (orth : DistinctEigenvalues ν) (columns : SurfaceColumns ν)
    (H G : HarmonicBasis ν) : H.chart = G.chart := by
  have hd := same_degrees orth columns H G
  apply chart_extensionality hd
  · funext t
    apply H.spectral.resolution.extend
    intro j u hu
    have hg : u ∈ G.chart.D j := by rw [← hd]; exact hu
    exact (H.wave_degree t j u hu).trans (G.wave_degree t j u hg).symm
  ext1 u
  apply Lp.ext
  filter_upwards [H.reflection_ae u,G.reflection_ae u] with z hz hz'
  exact hz.trans hz'.symm

#print axioms same_harmonic_chart
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
