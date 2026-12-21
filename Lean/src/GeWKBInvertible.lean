import GeWKBPlanar

/-!
Lemma 5.2, lines 1499–1502. Classification C.
Check the nonsingularity hypothesis of the local inverse theorem by
writing down the actual two columns of the optical differential.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {n : ScalarField} {X : ChartMap} {s θ : ℝ}

theorem differential_columns (hx : SmoothChart X s θ) (p : Coordinates) :
    fderiv ℝ (Function.uncurry X) (s,θ) p =
      p.1 • radial X s θ + p.2 • angular X s θ := by
  have hh := (horizontal (H := X) hx.1.self_of_nhds).deriv
  have hv := (vertical (H := X) hx.1.self_of_nhds).deriv
  have he : p = p.1 • ((1,0) : Coordinates) + p.2 • ((0,1) : Coordinates) := by
    ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rw [radial,angular,hh,hv]

theorem transverse_zero (x : Plane) : inner ℝ (quarter x) x = 0 := by
  have he := frame_squares x x
  rw [real_inner_self_eq_norm_sq,real_inner_comm (quarter x) x] at he
  nlinarith

theorem polar_injective (h : PolarRays n X s θ) (hv : angular X s θ ≠ 0) :
    Function.Injective (fderiv ℝ (Function.uncurry X) (s,θ)) := by
  have hu : radial X s θ ≠ 0 := by
    intro he
    have hh := h.speed
    simp [he] at hh
  have ho : inner ℝ (angular X s θ) (radial X s θ) = 0 := by
    rw [h.chart.at_point,real_inner_smul_left,transverse_zero,mul_zero]
  have ho' : inner ℝ (radial X s θ) (angular X s θ) = 0 :=
    (real_inner_comm _ _).trans ho
  intro p q he
  rw [differential_columns h.chart.1,differential_columns h.chart.1] at he
  have he₁ := congrArg (fun z ↦ inner ℝ z (radial X s θ)) he
  have he₂ := congrArg (fun z ↦ inner ℝ z (angular X s θ)) he
  simp only [inner_add_left,real_inner_smul_left,ho,ho',real_inner_self_eq_norm_sq,
    mul_zero,zero_add,add_zero] at he₁ he₂
  exact Prod.ext (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) he₁)
    (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) he₂)

theorem polar_equiv (h : PolarRays n X s θ) (hv : angular X s θ ≠ 0) :
    ∃ L : Coordinates ≃L[ℝ] Plane, HasFDerivAt (Function.uncurry X)
      (L : Coordinates →L[ℝ] Plane) (s,θ) := by
  let A := (fderiv ℝ (Function.uncurry X) (s,θ)).toLinearMap
  have hm : Module.finrank ℝ Coordinates = Module.finrank ℝ Plane := by
    simp [Coordinates,Plane,Module.finrank_prod]
  have hi : Function.Injective A := polar_injective h hv
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hi
  let L := LinearEquiv.ofBijective A ⟨hi,hs⟩
  exact ⟨L.toContinuousLinearEquiv,h.chart.1.1.self_of_nhds.hasFDerivAt⟩

#print axioms differential_columns
#print axioms transverse_zero
#print axioms polar_injective
#print axioms polar_equiv
end Helmholtz.Paper.WKB
end
