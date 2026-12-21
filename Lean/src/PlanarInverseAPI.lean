import LayerCoordinates

/-!
Appendix A. Isolated library adapter for the real two-dimensional
inverse function theorem. The geometric proof imports LayerCoordinates,
so a version-dependent API error here does not affect its local
statement. This file contains no hypothesis about moving curves.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
open Helmholtz.Concentration
namespace Helmholtz.Concentration.Shortening.Rounding

theorem planar_equivalence (L : (ℝ × ℝ) →L[ℝ] Plane) (hi : Function.Injective L) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, (e : (ℝ × ℝ) →L[ℝ] Plane) = L := by
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Plane := by
    simp [Plane,Module.finrank_prod]
  have hs : Function.Surjective L.toLinearMap := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hd).mp
    exact hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem planar_inverse : LocalInverse := by
  intro G z hG hi
  obtain ⟨e,he⟩ := planar_equivalence _ hi
  have hs : HasStrictFDerivAt G (e : (ℝ × ℝ) →L[ℝ] Plane) z := by
    rw [he]
    exact hG.hasStrictFDerivAt (by norm_num)
  let Φ := hs.toOpenPartialHomeomorph G
  have hz : z ∈ Φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hy : Φ z ∈ Φ.target := Φ.map_source hz
  have hg : ContDiffAt ℝ 2 Φ (Φ.symm (Φ z)) := by
    rw [Φ.left_inv hz]
    exact hG
  have hd : HasFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] Plane) (Φ.symm (Φ z)) := by
    rw [Φ.left_inv hz]
    exact hs.hasFDerivAt
  have hJ : ContDiffAt ℝ 2 Φ.symm (Φ z) := Φ.contDiffAt_symm hy hd hg
  refine ⟨Φ.symm,Φ.left_inv hz,hJ,?_⟩
  change ∀ᶠ x in 𝓝 (Φ z), Φ (Φ.symm x) = x
  filter_upwards [Φ.open_target.mem_nhds hy] with x hx
  exact Φ.right_inv hx

#print axioms planar_equivalence
#print axioms planar_inverse

end Helmholtz.Concentration.Shortening.Rounding
end
