import Helmholtz.P1Angular
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Lemma 6.3, lines 2513–2555. Class C. Euclidean disk and Lebesgue measure for the actual volume equation. -/
noncomputable section
open MeasureTheory Set Topology
namespace Helmholtz.Instability.P1HS

abbrev Disk := ↥(Metric.closedBall (0:ℂ) 4)
def coordinates : C(Disk,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
def area : Measure Disk := volume.comap coordinates

theorem coord_embed : IsClosedEmbedding coordinates :=
  Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal

theorem coord_area : Measure.map coordinates area =
    volume.restrict (Metric.closedBall (0:ℂ) 4) :=
  map_comap_subtype_coe measurableSet_closedBall volume

instance area_finite : IsFiniteMeasure area where
  measure_univ_lt_top := by
    have h := congrArg (fun m : Measure ℂ => m univ) coord_area
    change Measure.map coordinates area univ = (volume.restrict (Metric.closedBall (0:ℂ) 4)) univ at h
    rw [Measure.map_apply coordinates.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    rw [h]
    exact (isCompact_closedBall (0:ℂ) 4).measure_lt_top

theorem disk_dense : DenseRange (embed area) :=
  ContinuousMap.toLp_denseRange ℂ area ℂ (by norm_num)

#print axioms coord_embed
#print axioms coord_area
#print axioms area_finite
#print axioms disk_dense
end Helmholtz.Instability.P1HS

