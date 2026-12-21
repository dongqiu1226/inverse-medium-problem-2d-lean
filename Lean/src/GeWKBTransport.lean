import GeWKBAmplitude
import GeWKBLaplace

/-!
Lemma 5.2, lines 1483–1488 and 1506–1514. Classification C.
In the paper convention the transported first correction has a minus
sign in front of the optical Laplacian.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {j : Polar} {s θ r k : ℝ}

def InitialForcing (j : Polar) (r s θ : ℝ) :=
  IntervalIntegrable (fun t ↦ forcing j t θ) volume r s ∧
  StronglyMeasurableAtFilter (fun t ↦ forcing j t θ) (𝓝 s) volume ∧
  ContinuousAt (fun t ↦ forcing j t θ) s

theorem normalized_transport (hj : 0 < j s θ)
    (hd : DifferentiableAt ℝ (fun t ↦ j t θ) s) (hf : InitialForcing j r s θ) :
    OpticalWKB.transport j (principal j) s θ = 0 ∧
    OpticalWKB.transport j (secondary j r) s θ = -lap j (principal j) s θ := by
  have h := corrected_transport (j := j) (start := fun _ ↦ r) (fun _ ↦ seed r)
    hj hd hf.1 hf.2.1 hf.2.2
  rw [principal,secondary,transport_scale,transport_scale,lap_scale,
    leading_transport hj hd,h]
  constructor <;> ring

theorem free_two_terms (hr : 0 < r) (hs : r ≤ s) (θ : ℝ) :
    principal flat s θ = (Real.sqrt (8*π*s))⁻¹ ∧
    secondary flat r s θ = (Real.sqrt (8*π*s))⁻¹ / (8*s) := by
  have hp : 0 < flat s θ := hr.trans_le hs
  have ht := principal_eq hp
  exact ⟨ht,by rw [secondary_flat hr hs,ht]; rfl⟩

theorem principal_lower {J : ℝ} (hj : 0 < j s θ) (hJ : j s θ ≤ J) :
    0 < (Real.sqrt (8*π*J))⁻¹ ∧
    (Real.sqrt (8*π*J))⁻¹ ≤ principal j s θ := by
  have hp := hj.trans_le hJ
  rw [principal_eq hj]
  refine ⟨by positivity,?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ (by positivity)))

theorem phase_factor (k s : ℝ) :
    PhaseLift.wave (k*s+π/4) = PhaseLift.wave (π/4) * carrier k s := by
  simp only [carrier,PhaseLift.wave,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem normalized_field (hk : 0 < k) (j : Polar) (r s θ : ℝ) :
    PhaseLift.Single.wkb k s (principal j s θ) (secondary j r s θ) =
      PhaseLift.wave (π/4)*(factor:ℂ)*
        field k (leading j) (correction j (fun _ ↦ r) (fun _ ↦ seed r)) s θ := by
  have hi := Complex.I_ne_zero
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [PhaseLift.Single.wkb,phase_factor,principal,secondary,scaleField,scaleField,
    field,combine]
  push_cast
  field_simp
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

#print axioms normalized_transport
#print axioms free_two_terms
#print axioms principal_lower
#print axioms phase_factor
#print axioms normalized_field
end Helmholtz.Paper.WKB
end
