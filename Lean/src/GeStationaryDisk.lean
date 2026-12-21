import GeStationaryRows

/-!
Lemma 5.7, lines 1851–1861 and 1905. Classification C.
The mass on the larger interior disk equals the iterated unit-disk
form for supported real data. The test g in the second estimate
is never truncated this way.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R : ℝ} {v : Contrast}

theorem disk_subset (hr : 1 < R) : D ⊆ ball (0:Plane) R := ball_subset_ball hr.le

theorem supported_integral (hr : 1 < R) (hv : Supported v) (f : Scalar) :
    (∫ x, v x*f x ∂interior R) = ∫ x, v x*f x ∂area := by
  unfold interior area
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  by_cases hx' : x ∈ D
  · rw [indicator_of_mem hx',indicator_of_mem (disk_subset hr hx')]
  have he : 1 ≤ ‖x‖ := by simpa [D,mem_ball] using hx'
  rw [indicator_of_notMem hx']
  by_cases h : x ∈ ball (0:Plane) R
  · rw [indicator_of_mem h,hx he,zero_mul]
  exact indicator_of_notMem h _

theorem physical_form (hr : 1 < R) (hv : Supported v) {K : PairX → ℝ}
    (hi : finiteForm R K v v) :
    Stationary.pairing (interior R) K v v =
      ∫ x, v x*(∫ z, K (x,z)*v z ∂area) ∂area := by
  letI := observation_disk_finite R
  have he (x : Plane) :
      (∫ z, formIntegrand K v v (x,z) ∂interior R) =
        v x*(∫ z, K (x,z)*v z ∂area) := by
    calc
      _ = ∫ z, v x*(v z*K (x,z)) ∂interior R := by
        apply integral_congr_ae
        filter_upwards with z
        unfold formIntegrand
        ring
      _ = v x*(∫ z, v z*K (x,z) ∂area) := by
        rw [integral_const_mul,supported_integral hr hv (fun z ↦ K (x,z))]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z ↦ mul_comm _ _
  unfold Stationary.pairing
  rw [integral_prod _ hi]
  simp_rw [he]
  exact supported_integral hr hv _

#print axioms disk_subset
#print axioms supported_integral
#print axioms physical_form
end Helmholtz.Paper.Stationary.Polar
end
