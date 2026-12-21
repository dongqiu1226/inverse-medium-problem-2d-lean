import GeWKBGauss

/-!
Lemma 5.2, lines 1478–1514. Classification C.
The signed polar density is constructed from the angular variation.
The identity holds at the source as well as on the open ray.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {X : ChartMap} {n : ScalarField} {s t θ : ℝ}

def angularDensity (n : ScalarField) (X : ChartMap) : Polar :=
  fun t u ↦ n (X t u)*inner ℝ (angular X t u) (quarter (radial X t u))

theorem quarter_norm (u : Plane) : ‖quarter u‖ = ‖u‖ := quarter_isometry u

theorem orthogonal_formula {a : ℝ} {u v : Plane}
    (hs : a*‖u‖^2 = 1) (ho : inner ℝ u v = 0) :
    v = (a*inner ℝ v (quarter u)) • quarter u := by
  have hh : inner ℝ v u = 0 := by rwa [real_inner_comm]
  have ht : inner ℝ (quarter u) v = inner ℝ v (quarter u) := by rw [real_inner_comm]
  have hw := frame_squares v u
  rw [hh,zero_pow (by decide : 2 ≠ 0),zero_add] at hw
  have he : ‖v - (a*inner ℝ v (quarter u)) • quarter u‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      ht,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,quarter_norm]
    linear_combination (a*(inner ℝ v (quarter u))^2 - ‖v‖^2) * hs - a*hw
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem GeodesicSegment.transverse (h : GeodesicSegment n X s θ)
    (ht : t ∈ Icc (0:ℝ) s) :
    angular X t θ = angularDensity n X t θ • quarter (radial X t θ) :=
  orthogonal_formula (h.2 t ht).speed (h.orthogonal ht)

theorem GeodesicAt.density_diff (h : GeodesicAt n X s θ) :
    DifferentiableAt ℝ (Function.uncurry (angularDensity n X)) (s,θ) := by
  have h₁ := h.2.1.comp (s,θ) h.1.1.self_of_nhds
  have h₂ := quarter.differentiableAt.comp (s,θ) h.1.radial.1
  have h₃ := (innerSL ℝ).differentiableAt.comp (s,θ) h.1.angular.1
  exact h₁.mul (h₃.clm_apply h₂)

theorem GeodesicSegment.density_ne (h : GeodesicSegment n X s θ)
    (ht : t ∈ Icc (0:ℝ) s) (ha : angular X t θ ≠ 0) :
    angularDensity n X t θ ≠ 0 := by
  intro he
  exact ha ((h.transverse ht).trans (by rw [he,zero_smul]))

#print axioms quarter_norm
#print axioms orthogonal_formula
#print axioms GeodesicSegment.transverse
#print axioms GeodesicAt.density_diff
#print axioms GeodesicSegment.density_ne
end Helmholtz.Paper.WKB
end
