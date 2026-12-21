import Helmholtz.P1S4Domain

/-! Physical graph in a two-dimensional orthonormal frame.
Mathlib frequencies are cycles, hence the two factors of 2π. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open scoped Real LineDeriv SchwartzMap
namespace Helmholtz.WFA1

def traceS (u v : Plane) (f : 𝓢(Plane,ℂ)) : 𝓢(Plane,ℂ) :=
  ∂_{u} (∂_{u} f) + ∂_{v} (∂_{v} f)

def lapS (h : ℝ) (u v : Plane) (f : 𝓢(Plane,ℂ)) : 𝓢(Plane,ℂ) :=
  (-(h:ℂ)^2) • traceS u v f

theorem fourier_direction (u ξ : Plane) (f : 𝓢(Plane,ℂ)) :
    (𝓕 (∂_{u} f)) ξ = (2*π*Complex.I) * (inner ℝ ξ u : ℂ) * (𝓕 f) ξ := by
  have hi : (inner ℝ · u).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourier_lineDerivOp_eq,_root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hi,Complex.real_smul,smul_eq_mul]
  ring

theorem fourier_lap (h : ℝ) (u v ξ : Plane)
    (he : ‖ξ‖^2 = inner ℝ ξ u ^ 2 + inner ℝ ξ v ^ 2) (f : 𝓢(Plane,ℂ)) :
    (𝓕 (lapS h u v f)) ξ = (energy h ξ : ℂ) * (𝓕 f) ξ := by
  rw [lapS,traceS,fourier_smul,FourierTransform.fourier_add,_root_.smul_apply,_root_.add_apply,
    fourier_direction,fourier_direction,fourier_direction,fourier_direction,
    smul_eq_mul,energy,he]
  push_cast
  linear_combination -(2*π*(h:ℂ))^2 * ((inner ℝ ξ u : ℂ)^2 + (inner ℝ ξ v : ℂ)^2) *
      (𝓕 f) ξ * Complex.I_sq

theorem laplacian_schwartz (h : ℝ) (u v : Plane)
    (he : ∀ ξ : Plane, ‖ξ‖^2 = inner ℝ ξ u ^ 2 + inner ℝ ξ v ^ 2)
    (f : 𝓢(Plane,ℂ)) :
    P1S4Resolvent.Laplacian h (f.toLp 2) ((lapS h u v f).toLp 2) := by
  unfold P1S4Resolvent.Laplacian
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 f).coeFn_toLp 2,(𝓕 (lapS h u v f)).coeFn_toLp 2] with ξ h₁ h₂
  rw [h₁,h₂,fourier_lap h u v ξ (he ξ)]

theorem graph_schwartz (a : Plane → ℝ) (h : ℝ) (u v : Plane)
    (he : ∀ ξ : Plane, ‖ξ‖^2 = inner ℝ ξ u ^ 2 + inner ℝ ξ v ^ 2)
    (f : 𝓢(Plane,ℂ)) (w z : State)
    (hw : ∀ᵐ y ∂volume, w y = (Real.sqrt (a y):ℂ) * f y)
    (hz : ∀ᵐ y ∂volume, lapS h u v f y = (Real.sqrt (a y):ℂ) * z y) :
    Graph a h w z := by
  refine ⟨_,_,?_,?_,laplacian_schwartz h u v he f⟩
  · filter_upwards [hw,f.coeFn_toLp 2] with y hy hy' using by rw [hy,hy']
  filter_upwards [hz,(lapS h u v f).coeFn_toLp 2] with y hy hy' using hy'.trans hy

#print axioms fourier_direction
#print axioms fourier_lap
#print axioms laplacian_schwartz
#print axioms graph_schwartz
end Helmholtz.WFA1
end
