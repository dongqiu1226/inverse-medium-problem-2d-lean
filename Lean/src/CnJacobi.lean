import CnComparisonTheorem
import AnnulusGraf

/-!
Lemma 3.2, equations (jacobi) and (graf). Use the actual Jacobi–Anger
series obtained from the exponential by the InxIncidence development. This
fixes the integer phase for negative as well as positive angular modes.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


def incoming (k : ℝ) (x : Plane) (θ : ℝ) := inc k θ x

def component (k : ℝ) (x : Plane) (j : ℤ) := Complex.I^j * cylindrical k j x

theorem jacobi_projection {k : ℝ} (hk : 0 < k) (x : Plane) (j : ℤ) :
    (∫ θ, incoming k x θ * phase j θ ∂ν) / ((2*π:ℝ):ℂ) = component k x j := by
  have he : ∀ θ, HasSum (fun i ↦ phase (-i) θ*component k x i) (incoming k x θ) := by
    intro θ
    simpa only [incoming,inc,dual_projection,character_phase,component] using
      incident_series hk.le x θ
  have h := infinite_project he (-j)
  simp only [normalized,raw,exp_negative,neg_neg] at h
  exact h

theorem plane_packet {k : ℝ} (hk : 0 < k) (x : Plane) (s : Finset ℤ) (b : ℤ → ℂ) :
    synthesisValue (incoming k) (partialSum s b) x =
      ∑ j ∈ s, component k x j*b j := by
  have hi (j : ℤ) : Integrable (fun θ ↦ incoming k x θ * phase j θ*b j) ν := by
    apply compact_arc
    have hc : Continuous (incoming k x) :=
      (incident_joint k).comp (continuous_const.prodMk continuous_id)
    exact (hc.mul (phase_cont j)).mul continuous_const
  have he : (∫ θ, incoming k x θ * partialSum s b θ ∂ν) =
      ∫ θ, ∑ j ∈ s, incoming k x θ * phase j θ * b j ∂ν := by
    apply integral_congr_ae
    filter_upwards [SignedGraf.density_ae s b] with θ ht
    rw [ht,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [synthesisValue,he,integral_finsetSum s (fun j _ ↦ hi j),Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_mul_const,← jacobi_projection hk]
  ring

def truncation (H : Profile) (k b θ : ℝ) (x : Plane) (N : ℕ) :=
  ∑ j ∈ band N, phase (-j) θ*freeColumn H k b x j

theorem phase_matching (H : Profile) (k b θ : ℝ) (x : Plane) (j : ℤ) :
    phase (-j) θ*freeColumn H k b x j =
      component k x j * (sourceMode H k b θ j * (Complex.I/4)) := by
  have hi := zpow_ne_zero j Complex.I_ne_zero
  change _ = Complex.I^j*cylindrical k j x *
    ((Complex.I^j)⁻¹ * SignedGraf.parity j * H j.natAbs (k*b) * phase (-j) θ * (Complex.I/4))
  rw [freeColumn,signedFactor,SignedGraf.parity]
  field_simp <;> ring

#print axioms jacobi_projection
#print axioms plane_packet
#print axioms phase_matching

end Helmholtz.Direct.Comparison
end
