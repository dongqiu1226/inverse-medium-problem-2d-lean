import HourGPS
import WFC1Lift
import WaExchange

/-! §6.3. Zero extension from the disk with comap area to the physical
plane. These identities concern L² representatives, including rough
forcing terms. No evaluation of a representative at the origin is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.Source
open Helmholtz.Nontrapping (chart)
open WFC1 (extendDisk extend_at extend_L2)
local notation "Pt" => Helmholtz.Data.Plane

def extendPlane (f : Waves area) (x : Pt) := extendDisk f (chart x)

theorem extend_plane_val (f : Waves area) (x : Disk) :
    extendPlane f (chart.symm (coordinates x)) = f x := by
  rw [extendPlane,chart.apply_symm_apply,extend_at]

theorem extend_plane_zero (f : Waves area) {x : Pt} (hx : 4 < ‖x‖) :
    extendPlane f x = 0 := by
  have h : chart x ∉ Metric.closedBall (0:ℂ) 4 := by
    rw [mem_closedBall_zero_iff,chart.norm_map]
    exact hx.not_ge
  rw [extendPlane,extendDisk,dif_neg h]

theorem extend_plane_mem (f : Waves area) : MemLp (extendPlane f) 2 volume := by
  have h : MemLp (extendDisk f) 2 (Measure.map chart volume) := by
    rw [chart.measurePreserving.map_eq]
    exact extend_L2 f
  rw [(show MeasurableEmbedding chart from chart.toHomeomorph.measurableEmbedding).memLp_map_measure_iff] at h
  exact h

theorem lift_ae_disk {P : Pt → Prop}
    (h : ∀ᵐ z ∂area, P (chart.symm (coordinates z))) :
    ∀ᵐ x : Pt, ‖x‖ ≤ 4 → P x := by
  have h₁ : ∀ᵐ z ∂Measure.map coordinates area, P (chart.symm z) := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    exact h
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at h₁
  have h₂ : ∀ᵐ z ∂Measure.map chart volume,
      z ∈ Metric.closedBall (0:ℂ) 4 → P (chart.symm z) := by
    rw [chart.measurePreserving.map_eq]
    exact h₁
  rw [(show MeasurableEmbedding chart from chart.toHomeomorph.measurableEmbedding).ae_map_iff] at h₂
  filter_upwards [h₂] with x hx
  rwa [mem_closedBall_zero_iff,chart.norm_map,chart.symm_apply_apply] at hx

theorem disk_integral_plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Pt → E) (hg : ∀ x, 4 < ‖x‖ → g x = 0) :
    (∫ x : Pt, g x) = ∫ y, g (chart.symm (coordinates y)) ∂area := by
  let h : ℂ → E := fun z => g (chart.symm z)
  have hz (z : ℂ) (ha : z ∉ Metric.closedBall (0:ℂ) 4) : h z = 0 := by
    apply hg
    rw [chart.symm.norm_map]
    exact lt_of_not_ge (mt mem_closedBall_zero_iff.mpr ha)
  change _ = ∫ y, h (coordinates y) ∂area
  rw [← coord_embed.measurableEmbedding.integral_map h,coord_area,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (MeasureTheory.integral_comp chart.symm g).symm

theorem plane_energy (f : Waves area) : (∫ x : Pt, ‖extendPlane f x‖^2) = ‖f‖^2 := by
  rw [disk_integral_plane _ (fun x hx => by simp [extend_plane_zero f hx])]
  simp only [extend_plane_val]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def weightedSource (k : ℝ) (f : Waves area) (x : Pt) :=
  (k:ℂ)^2 * extendPlane f x

theorem weighted_mem (k : ℝ) (f : Waves area) :
    MemLp (weightedSource k f) 2 volume :=
  (extend_plane_mem f).const_smul ((k:ℂ)^2)

theorem weighted_support (k : ℝ) (f : Waves area) :
    tsupport (weightedSource k f) ⊆ Metric.closedBall (0:Pt) 4 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  by_contra! hh
  exact hx (by rw [weightedSource,extend_plane_zero f hh,mul_zero])

theorem weighted_energy {k : ℝ} (hk : 0 < k) (f : Waves area) :
    (∫ x : Pt, ‖weightedSource k f x‖^2) = k^4 * ‖f‖^2 := by
  simp only [weightedSource,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,mul_pow]
  rw [integral_const_mul,plane_energy]
  ring

#print axioms weighted_energy
end Helmholtz.Instability.P1HS.Cone.Source
end
