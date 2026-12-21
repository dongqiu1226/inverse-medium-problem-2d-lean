import Helmholtz.P1S4PlaneWave

/-! Lemma 4.7, C. The physical mass of the Fourier mask has
no h-loss. Also record its exact Hermitian symmetry. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open scoped Real SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {β : 𝓢(Plane,ℂ)} {h : ℝ}

def maskCost (β : 𝓢(Plane,ℂ)) := ∫ u, ‖𝓕 β u‖

theorem row_mass (hh : 0 < h) (β : 𝓢(Plane,ℂ)) (x : Plane) :
    Integrable (fun y => row (mask β h) x y) ∧
      (∫ y, ‖row (mask β h) x y‖) = maskCost β := by
  let c := 2*π*h
  have hc : 0 < c := by unfold c; positivity
  have hi := ((show Integrable (⇑(𝓕 β : 𝓢(Plane,ℂ))) from (𝓕 β).integrable).comp_smul (inv_ne_zero hc.ne')).comp_sub_right x
  simp_rw [row_exact hh]
  refine ⟨hi.smul ((c^2)⁻¹:ℝ),?_⟩
  simp_rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2*π*h)^2:ℝ)⁻¹)]
  let F := fun y : Plane => ‖𝓕 β y‖
  change (∫ y, (c^2)⁻¹ * F (c⁻¹ • (y-x))) = _
  rw [integral_const_mul,integral_sub_right_eq_self (fun u => F (c⁻¹ • u)),
    Measure.integral_comp_smul_of_nonneg volume F c⁻¹ (hR:=by positivity),
    finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem row_symm (hβ : ∀ ξ, conj (β ξ) = β ξ) (h : ℝ) (x y : Plane) :
    conj (row (mask β h) x y) = row (mask β h) y x := by
  rw [row,← integral_conj,row]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [map_mul,mask,hβ,conjugate,P1S4Centered.phase_eq,neg_sub]

theorem input_conj (hβ : ∀ ξ, conj (β ξ) = β ξ) (h : ℝ) (u : Func) (x : Plane) :
    input (mask β h) (fun y => conj (u y)) x = conj (output (mask β h) u x) := by
  rw [input,output,← integral_conj]
  simp only [map_mul,row_symm hβ]

#print axioms row_mass
#print axioms row_symm
#print axioms input_conj
end Helmholtz.P1S4Actual
end
