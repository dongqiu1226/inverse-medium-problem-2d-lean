import GeWKBFlatCone

/-!
Lemma 5.2, lines 1504–1514 and 1526. Classification C.
Equality on the collar implies equality of both optical Laplacians.
The first correction follows from the actual transport integral
on [r,s], including the free initial value at r.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {n : ScalarField} {X : ChartMap} {y : Plane} {j j' : Polar} {r s θ : ℝ}

theorem Coincide.leading_eq (h : Coincide j j' s θ) :
    Coincide (leading j) (leading j') s θ := by
  filter_upwards [h] with z hz
  change j z.1 z.2 = j' z.1 z.2 at hz
  change (Real.sqrt (j z.1 z.2))⁻¹ = (Real.sqrt (j' z.1 z.2))⁻¹
  rw [hz]

theorem Coincide.operator (h : Coincide j j' s θ) (a : Polar) :
    lap j a s θ = lap j' a s θ := by
  simp only [lap,jac,invSq,drift,h.radial_eq,h.angular_eq,h.point]

theorem Coincide.forcing_eq (h : Coincide j j' s θ) :
    forcing j s θ = forcing j' s θ := by
  rw [forcing,forcing,h.operator,h.leading_eq.lap_eq,h.leading_eq.point]

theorem collar_coefficients (hr : 0 < r) (hs : r ≤ s)
    (h : ∀ t ∈ Icc r s, FlatCollar n X y t θ) :
    principal (angularDensity n X) s θ = flatPrincipal s ∧
    secondary (angularDensity n X) r s θ = flatSecondary s := by
  have hh := (h s ⟨hs,le_rfl⟩).agree
  have he : (∫ t in r..s, forcing (angularDensity n X) t θ) =
      ∫ t in r..s, forcing flat t θ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact (h t ht).agree.forcing_eq
  have hd : OpticalWKB.correction (angularDensity n X) (fun _ ↦ r) (fun _ ↦ seed r) s θ =
      OpticalWKB.correction flat (fun _ ↦ r) (fun _ ↦ seed r) s θ := by
    unfold OpticalWKB.correction primitive
    rw [hh.leading_eq.point,he]
  constructor
  · rw [principal,scaleField,hh.leading_eq.point] <;> rfl
  · rw [secondary,scaleField,hd,flat_match hr hs θ] <;> rfl

theorem flat_radius (h : OnCone n X y s θ) (hs : 0 < s) : ‖X s θ-y‖ = s := by
  have he : X s θ = flatCone y s θ := h.1.self_of_nhds
  rw [he,flatCone,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    Helmholtz.Concentration.BTwo.direction_unit,mul_one]

#print axioms Coincide.leading_eq
#print axioms Coincide.operator
#print axioms Coincide.forcing_eq
#print axioms collar_coefficients
#print axioms flat_radius
end Helmholtz.Paper.WKB
end
