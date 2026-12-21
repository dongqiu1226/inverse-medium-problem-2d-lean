import GeWKBRadial
import OpticalMatching
import GeWkbGap

/-!
Lemma 5.2, lines 1481–1514. Classification C.
Convert the internal convention +i c/k into b/(ik). Both the leading
constant and the first transport sign are included in the conversion.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

abbrev Polar := OpticalWKB.Field

def factor : ℝ := (Real.sqrt (8*π))⁻¹

def scaleField (k : ℝ) (f : Polar) : Polar := fun s θ ↦ k*f s θ
def principal (j : Polar) := scaleField factor (leading j)
def secondary (j : Polar) (r : ℝ) :=
  scaleField (-factor) (correction j (fun _ ↦ r) (fun _ ↦ seed r))

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem deriv_scale_real (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    deriv (fun x ↦ c*f x) s = c*deriv f s := by
  by_cases h : DifferentiableAt ℝ f s
  · exact (h.hasDerivAt.const_mul c).deriv
  by_cases hc : c = 0
  · simp [hc]
  have hg : ¬ DifferentiableAt ℝ (fun x ↦ c*f x) s := by
    intro hg
    have he : (fun x ↦ c⁻¹*(c*f x)) = f := by
      funext x
      field_simp
    exact h (he ▸ hg.const_mul c⁻¹)
  rw [deriv_zero_of_not_differentiableAt h,deriv_zero_of_not_differentiableAt hg,mul_zero]

theorem radial_scale (c : ℝ) (f : Polar) :
    radial (scaleField c f) = scaleField c (radial f) := by
  funext s θ
  exact deriv_scale_real c (fun t ↦ f t θ) s

theorem angular_scale (c : ℝ) (f : Polar) :
    angular (scaleField c f) = scaleField c (angular f) := by
  funext s θ
  exact deriv_scale_real c (f s) θ

theorem lap_scale (c : ℝ) (j f : Polar) (s θ : ℝ) :
    lap j (scaleField c f) s θ = c * lap j f s θ := by
  simp only [lap,radial_scale,angular_scale]
  unfold scaleField
  ring

theorem transport_scale (c : ℝ) (j f : Polar) (s θ : ℝ) :
    OpticalWKB.transport j (scaleField c f) s θ = c * OpticalWKB.transport j f s θ := by
  rw [OpticalWKB.transport,radial_scale,OpticalWKB.transport]
  unfold scaleField
  ring

theorem principal_eq {j : Polar} {s θ : ℝ} (h : 0 < j s θ) :
    principal j s θ = (Real.sqrt (8*π*j s θ))⁻¹ := by
  rw [principal,scaleField,factor,leading,Real.sqrt_mul (show 0 ≤ 8*π by positivity) (j s θ),mul_inv_rev,mul_comm]

theorem secondary_flat {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (θ : ℝ) :
    secondary flat r s θ = principal flat s θ/(8*s) := by
  rw [secondary,scaleField,flat_match hr hs θ,principal,scaleField,rayCorrection]
  change -factor * (-(1:ℝ)/8 * s⁻¹ * rayWeight s) = factor*rayWeight s/(8*s)
  ring

#print axioms factor_pos
#print axioms deriv_scale_real
#print axioms radial_scale
#print axioms angular_scale
#print axioms lap_scale
#print axioms transport_scale
#print axioms principal_eq
#print axioms secondary_flat
end Helmholtz.Paper.WKB
end
