import GeWKBSourcePatch

/-!
Lemma 5.2, line 1513 and Lemma 5.6, lines 1760–1767. Classification C.
The radial and angular derivatives are orthogonal in the optical
metric. This follows from angular differentiation of the energy and
the radial momentum equation, rather than a coordinate assumption.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {X : ChartMap} {n : ScalarField} {s θ : ℝ}

def opticalSpeed (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  n (X s θ)*inner ℝ (radial X s θ) (radial X s θ)

def momentumField (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  n (X s θ) • radial X s θ

def gaussPair (n : ScalarField) (X : ChartMap) (θ s : ℝ) :=
  inner ℝ (momentumField n X s θ) (angular X s θ)

def EulerAt (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  HasDerivAt (fun t ↦ momentumField n X t θ)
    ((1/(2*n (X s θ))) • grad n (X s θ)) s

theorem pair_derivative {f g : ℝ → Plane} {u v : Plane}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) :
    HasDerivAt (fun t ↦ inner ℝ (f t) (g t))
      (inner ℝ u (g s) + inner ℝ (f s) v) s := by
  have h := (innerSL ℝ).hasFDerivAt.comp_hasDerivAt s hf
  have hd := (h.hasFDerivAt.clm_apply hg.hasFDerivAt).hasDerivAt
  simpa only [Function.comp_def,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,one_smul,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.toSpanSingleton_apply,innerSL_apply_apply,add_comm] using! hd

theorem speed_derivative (hx : SmoothChart X s θ)
    (hn : DifferentiableAt ℝ n (X s θ)) (he : opticalSpeed n X s θ = 1)
    (hc : ∀ᶠ u in 𝓝 θ, opticalSpeed n X s u = 1) :
    fderiv ℝ n (X s θ) (angular X s θ) +
      2*n (X s θ)^2*inner ℝ (radial X s θ) (angular (radial X) s θ) = 0 := by
  have hu := (vertical (H := X) hx.1.self_of_nhds).differentiableAt.hasDerivAt
  have hv := (vertical (H := radial X) hx.radial.1).differentiableAt.hasDerivAt
  have hd := (hn.hasFDerivAt.comp_hasDerivAt θ hu).mul (pair_derivative hv hv)
  have hconst : HasDerivAt (opticalSpeed n X s) 0 θ :=
    (hasDerivAt_const θ (1:ℝ)).congr_of_eventuallyEq hc
  have h₁ : fderiv ℝ n (X s θ) (angular X s θ) *
      inner ℝ (radial X s θ) (radial X s θ) + n (X s θ) *
      (inner ℝ (angular (radial X) s θ) (radial X s θ) +
       inner ℝ (radial X s θ) (angular (radial X) s θ)) = 0 := hd.unique hconst
  have hw : inner ℝ (angular (radial X) s θ) (radial X s θ) =
      inner ℝ (radial X s θ) (angular (radial X) s θ) := by rw [real_inner_comm]
  rw [hw] at h₁
  unfold opticalSpeed at he
  linear_combination n (X s θ) * h₁ - fderiv ℝ n (X s θ) (angular X s θ) * he

#print axioms pair_derivative
#print axioms speed_derivative
end Helmholtz.Paper.WKB
end
