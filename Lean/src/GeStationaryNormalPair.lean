import GeStationaryNormal

/-!
Lemma 5.7, lines 1856–1861. Classification C.
After the absolute-integrability check, remove both artificial
integration restrictions using the actual supports.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {F : Optics} {R c M : ℝ} {g : Scalar} {v : Contrast}

theorem action_whole (hr : 1 < R) (hv : Supported v) (x : Plane) :
    (∫ z, normalKernel F (x,z)*v z ∂interior R) = normalApply F v x := by
  unfold interior normalApply
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  by_cases ht : z ∈ ball (0:Plane) R
  · rw [indicator_of_mem ht]
    rfl
  rw [indicator_of_notMem ht]
  have hu : R ≤ ‖z‖ := by simpa [mem_ball] using ht
  rw [hz (hr.le.trans hu),mul_zero]

theorem test_pairing (hr : 1 < R) (h : Geometry F R c) (hv : Supported v)
    (hm : ∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M)
    (hg : Continuous g) (hs : HasCompactSupport g) (hd : tsupport g ⊆ ball (0:Plane) R) :
    Stationary.pairing (interior R) (normalKernel F) g v =
      ∫ x : Plane, normalApply F v x * g x := by
  letI := observation_disk_finite R
  have hi := normal_finite hr h hm hg hs
  have he (x : Plane) :
      (∫ z, formIntegrand (normalKernel F) g v (x,z) ∂interior R) = normalApply F v x*g x := by
    rw [← action_whole hr hv x,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    unfold formIntegrand
    ring
  unfold Stationary.pairing
  rw [integral_prod _ hi]
  simp_rw [he]
  unfold interior
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h₀ : x ∈ ball (0:Plane) R
  · rw [indicator_of_mem h₀]
  have hg' : g x = 0 := by
    by_contra h₁
    exact h₀ (hd (subset_closure (show x ∈ Function.support g from h₁)))
  rw [indicator_of_notMem h₀,hg',mul_zero]

#print axioms action_whole
#print axioms test_pairing
end Helmholtz.Paper.Stationary.Polar
end
