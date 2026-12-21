import InxFreeWitness
import CnTotalDifference
import CnGeodesicTheorem

/-!
TeX 437–460, 2490–2497. The free spectral jump for a space cutoff
on both sides. The Herglotz input is integrated with dθ/(2π).
The L² norm of the test vector uses ordinary dθ.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Paper.SmoothRows
open Helmholtz.Concentration.LocalResolvent Helmholtz.Direct.Comparison
open Helmholtz.Instability.FirstBorn.Kernels

theorem angular_projection (z : Plane) (t : ℝ) :
    inner ℝ z (angleDirection t) = projection t z := by
  rw [Helmholtz.Concentration.Shortening.pair_formula]
  simp [angleDirection,projection]

theorem waves_normalized (k : ℝ) (g : CircleL2) (z : Plane) :
    planeWaves k g z = (∫ t, incidentPlane k z t * g t ∂arc) / ((2*π:ℝ):ℂ) := by
  unfold planeWaves synthesisValue
  simp only [angular_projection]
  rfl

theorem local_jump {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k S : ℝ} (hk : 0 < k) {G : Resolvent}
    (hG : ∀ x : Space, ∀ᵐ z ∂volume.restrict (Metric.ball (0:Plane) S),
      (k:ℂ)^2 * G x z = ∫ y, green H k ‖z-y‖ * x y ∂volume.restrict (Metric.ball 0 S))
    (h₀ : ∀ x : Space, ∀ᵐ z, z ∉ Metric.ball (0:Plane) S → G x z = 0)
    {W : Synthesis}
    (hW : ∀ g, ∀ᵐ z, W g z = (Metric.ball (0:Plane) S).indicator (planeWaves k g) z) :
    Jump G W := by
  have hf := room_free S hG
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict (room S)) := finiteRegion S
  have hj : FreeFlux k (compression S G) :=
    flux (D := room S) d h hRe hk hf (room_ae S)
  intro x
  obtain ⟨b,hb,he⟩ := room_spectrum hk (room_ae S) hj (restricted S x)
  refine ⟨b,?_,?_⟩
  · intro g
    have hv : ∀ᵐ z : Plane, z ∉ room S → W g z = 0 := by
      filter_upwards [hW g] with z hz
      intro hu
      rw [hz,indicator_of_notMem (show z ∉ Metric.ball 0 S from hu)]
    rw [room_pair S x (W g) hv]
    apply witness_pair _ _ hb
    have hw : ∀ᵐ z ∂region S, W g z = (room S).indicator (planeWaves k g) z :=
      ae_restrict_of_ae (hW g)
    filter_upwards [hw,ae_restrict_mem (room_meas S),restricted_value S (W g)]
      with z hz hm hu
    rw [hu,hz,indicator_of_mem hm]
    exact waves_normalized k g z
  · rw [room_pair S x (G x) (h₀ x),room_resolvent S hk hG]
    exact he

#print axioms angular_projection
#print axioms waves_normalized
#print axioms local_jump

end Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
end
