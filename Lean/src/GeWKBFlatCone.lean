import GeWKBDensity

/-!
Lemma 5.2, lines 1504–1507. Classification C.
The initial Jacobi density is recovered from the Euclidean collar
map X(s,θ)=y+sω(θ). No transport value is prescribed in the patch.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

def flatCone (y : Plane) : ChartMap := fun s θ ↦ y+s • direction θ

theorem direction_tangent (θ : ℝ) : HasDerivAt direction (quarter (direction θ)) θ := by
  have he : direction = fun u ↦ Real.cos u • basisVec 0 + Real.sin u • basisVec 1 := by
    funext u
    exact (basis_expand (direction u)).symm
  have h₁ := (Real.hasDerivAt_cos θ).smul_const (basisVec 0)
  have h₂ := (Real.hasDerivAt_sin θ).smul_const (basisVec 1)
  have hx : quarter (direction θ) =
      (-Real.sin θ) • basisVec 0 + Real.cos θ • basisVec 1 := by
    rw [quarter_formula]
    simp [direction]
  rw [hx,he]
  exact h₁.add h₂

theorem flatCone_radial (y : Plane) (s θ : ℝ) :
    radial (flatCone y) s θ = direction θ := by
  have hh := ((hasDerivAt_id' s).smul_const (direction θ)).const_add y
  simpa only [one_smul] using! hh.deriv

theorem flatCone_angular (y : Plane) (s θ : ℝ) :
    angular (flatCone y) s θ = s • quarter (direction θ) :=
  ((direction_tangent θ).const_smul s).const_add y |>.deriv

def OnCone (n : ScalarField) (X : ChartMap) (y : Plane) (s θ : ℝ) :=
  (∀ᶠ z in 𝓝 (s,θ), X z.1 z.2 = flatCone y z.1 z.2) ∧ n (X s θ) = 1

variable {n : ScalarField} {X : ChartMap} {y : Plane} {s θ : ℝ}

theorem OnCone.density (h : OnCone n X y s θ) : angularDensity n X s θ = s := by
  have hr : radial X s θ = radial (flatCone y) s θ := by
    have he : (fun t ↦ X t θ) =ᶠ[𝓝 s] (fun t ↦ flatCone y t θ) :=
      (show ContinuousAt (fun t ↦ (t,θ)) s by fun_prop).tendsto.eventually h.1
    exact he.deriv_eq
  have ha : angular X s θ = angular (flatCone y) s θ := by
    have he : X s =ᶠ[𝓝 θ] flatCone y s :=
      (show ContinuousAt (fun t ↦ (s,t)) θ by fun_prop).tendsto.eventually h.1
    exact he.deriv_eq
  rw [angularDensity,h.2,ha,hr,flatCone_angular,flatCone_radial,
    real_inner_smul_left,real_inner_self_eq_norm_sq,quarter_norm,direction_unit]
  ring

def FlatCollar (n : ScalarField) (X : ChartMap) (y : Plane) (s θ : ℝ) :=
  ∀ᶠ z in 𝓝 (s,θ), OnCone n X y z.1 z.2

theorem FlatCollar.agree (h : FlatCollar n X y s θ) :
    Coincide (angularDensity n X) flat s θ := by
  filter_upwards [h] with z hz
  exact hz.density

#print axioms direction_tangent
#print axioms flatCone_radial
#print axioms flatCone_angular
#print axioms OnCone.density
#print axioms FlatCollar.agree
end Helmholtz.Paper.WKB
end
