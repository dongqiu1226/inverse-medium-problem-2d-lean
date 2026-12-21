import Helmholtz.P1S5Singular
import Helmholtz.P1S5ScaleAverage
import Helmholtz.P1S5GaussPair
import Helmholtz.P1RayDensity

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
The exact Riesz pairing on the supported L² space in the original
normal operator formula. The multiplier is 1/‖ξ‖ for Mathlib's Fourier
transform, with no hidden dimensional normalization.
-/
noncomputable section
namespace Helmholtz.P1S5Riesz
open Helmholtz.Data MeasureTheory Filter FourierTransform
open Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1RayFourier (realHat hat_cont hat_ae)
set_option maxHeartbeats 1000000

theorem physical_average {w : Contrast} (hw : Supported w) :
    (∫ p, physical w p ∂(volume.prod volume)) =
      ∫ s, ∫ p : Plane × Plane, w p.1*w p.2 * kernel s (p.1-p.2) ∂(volume.prod volume) := by
  have hm := (Lp.stronglyMeasurable w).measurable
  exact scale_average ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
    (measurable_fst.sub measurable_snd) off_diag (physical_int hw)

theorem spectral_average {w : Contrast} (hw : Supported w) (hi : Integrable (w : Plane → ℝ)) :
    (∫ ξ, riesz w ξ) =
      ∫ s, ∫ ξ, ‖realHat w ξ‖^2 * kernel s ξ := by
  have he : riesz w =ᵐ[volume] (fun ξ => ‖realHat w ξ‖^2 * ‖ξ‖⁻¹) := by
    filter_upwards [hat_ae hw (Filter.EventuallyEq.refl _ _)] with ξ hξ
    rw [riesz,hξ,div_eq_mul_inv]
  rw [integral_congr_ae he]
  exact scale_average (z := id) ((hat_cont hi).norm.pow 2).measurable measurable_id
    (off_point 0) ((supported_riesz_integrable hw).congr he)

theorem riesz_pair {w : Contrast} (hw : Supported w) :
    (∫ p, physical w p ∂(volume.prod volume)) = ∫ ξ, riesz w ξ := by
  obtain ⟨_,he,hi,_⟩ := supported_representative hw
  have hg := hi.congr he.symm
  rw [physical_average hw,spectral_average hw hg]
  let F := fun s => ∫ ξ, ‖realHat w ξ‖^2 * kernel s ξ
  exact (integral_congr_ae (Eventually.of_forall (gaussian_pair hg))).trans
    (integral_neg_eq_self F volume)

#print axioms physical_average
#print axioms spectral_average
#print axioms riesz_pair
end Helmholtz.P1S5Riesz
end
