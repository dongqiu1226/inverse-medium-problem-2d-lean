import Helmholtz.P1S5Spatial
import Helmholtz.P1S5TurnGraph

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Convert spatial derivatives of a wave into derivatives of its
pointwise representative and its angular derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

variable {z : Plane} {f g : Field} {F G : Plane → Wave}

theorem wave_extensional {x y : Wave} (h : asReal x = asReal y) : x = y := by
  ext t
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
  exact congrFun h s

theorem differentiable_wave (hf : Spatial z (fun y => asReal (F y))) :
    DifferentiableAt ℝ F z := by
  obtain ⟨X,hX,h⟩ := hf
  apply hX.congr_of_eventuallyEq
  filter_upwards [h] with u hu
  exact (wave_extensional hu).symm

theorem wave_derivative (ha : DifferentiableAt ℝ F z)
    (h : ∀ᶠ y in 𝓝 z, asReal (F y) = f y) (v : Plane) :
    Dx z v f = asReal (fderiv ℝ F z v) := by
  funext t
  let L : Wave →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t:P1S5Angular.Angle)
  have he : (fun y => f y t) =ᶠ[𝓝 z] L ∘ F := by
    filter_upwards [h] with u hu
    exact (congrFun hu t).symm
  rw [Dx,he.fderiv_eq,(L.hasFDerivAt.comp z ha.hasFDerivAt).fderiv]
  rfl

theorem Spatial.angle (hf : Spatial z f) (hg : Spatial z g)
    (h : ∀ᶠ y in 𝓝 z, ∀ t, HasDerivAt (f y) (g y t) t) (v : Plane) (t : ℝ) :
    HasDerivAt (Dx z v f) (Dx z v g t) t := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  rw [wave_derivative hF hf,wave_derivative hG hg]
  have he : ∀ᶠ y in 𝓝 z, Graph (F y) (G y) := by
    filter_upwards [hf,hg,h] with u hu hv hw
    unfold P1S5Angular.Graph
    rwa [hu,hv]
  exact graph_derivative hF.hasFDerivAt hG.hasFDerivAt he v t

theorem spatial_project (hf : Spatial z (fun y => asReal (F y)))
    (hg : Spatial z (fun y => asReal (G y)))
    (h : ∀ᶠ u in 𝓝 z, Graph (F u) (G u)) (σ : Bool) :
    Spatial z (fun y => asReal (project σ (F y))) ∧
    ∀ v, Dx z v (fun y => asReal (project σ (F y))) =
      asReal (project σ (fderiv ℝ F z v)) := by
  obtain ⟨L,hL,he⟩ := project_derivative (differentiable_wave hf).hasFDerivAt
    (differentiable_wave hg).hasFDerivAt h σ
  refine ⟨⟨_,hL.differentiableAt,Eventually.of_forall (fun _ => rfl)⟩,?_⟩
  intro v
  rw [wave_derivative hL.differentiableAt (Eventually.of_forall fun _ => rfl),
    hL.fderiv,he]

#print axioms wave_extensional
#print axioms differentiable_wave
#print axioms wave_derivative
#print axioms Spatial.angle
#print axioms spatial_project
end Helmholtz.P1S5Flow
end
