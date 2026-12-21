import Helmholtz.P1S6Disk
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! TeX 2431–2475. Actual inverse patch maps act on global L²
profiles by translation, reflection and restriction. No pointwise
evaluation of an unspecified L² representative is used in an identity
outside an almost-everywhere statement. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1

abbrev GlobalWave := Waves (volume : Measure ℂ)

def move (L : ℝ) (z : ℂ) := conj z + (L:ℂ)
def back (L : ℝ) (z : ℂ) := conj z + (-L:ℂ)

theorem inverse_move (L : ℝ) (z : ℂ) : back L (move L z) = z := by
  simp [back,move]

theorem move_inverse (L : ℝ) (z : ℂ) : move L (back L z) = z := by
  simp [back,move]

theorem back_area (L : ℝ) : MeasurePreserving (back L) volume volume :=
  (measurePreserving_add_right volume (-L:ℂ)).comp Complex.conjLIE.measurePreserving

theorem disk_area : MeasurePreserving coordinates area
    (volume.restrict (Metric.closedBall (0:ℂ) 4)) :=
  ⟨coordinates.continuous.measurable,coord_area⟩

def shiftBack (L : ℝ) (j : ℕ) : GlobalWave →ₗᵢ[ℂ] GlobalWave :=
  Lp.compMeasurePreservingₗᵢ ℂ (back L)^[j] ((back_area L).iterate j)

def cutDisk : GlobalWave →L[ℂ] Waves area :=
  (Lp.compMeasurePreservingₗᵢ ℂ coordinates disk_area).toContinuousLinearMap.comp
    (LpToLpRestrictCLM ℂ ℂ ℂ volume 2 (Metric.closedBall (0:ℂ) 4))

def liftPatch (L : ℝ) (j : ℕ) : GlobalWave →L[ℂ] Waves area :=
  cutDisk.comp (shiftBack L j).toContinuousLinearMap

theorem cut_disk_norm (u : GlobalWave) : ‖cutDisk u‖ ≤ ‖u‖ := by
  change ‖Lp.compMeasurePreserving coordinates disk_area
    (LpToLpRestrictCLM ℂ ℂ ℂ volume 2 (Metric.closedBall (0:ℂ) 4) u)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact norm_Lp_toLp_restrict_le _ u

theorem lift_contract (L : ℝ) (j : ℕ) : ‖liftPatch L j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact (cut_disk_norm (shiftBack L j u)).trans_eq ((shiftBack L j).norm_map u)

theorem cut_disk_ae (u : GlobalWave) :
    (cutDisk u : Disk → ℂ) =ᵐ[area] fun z => u (coordinates z) := by
  let S := Metric.closedBall (0:ℂ) 4
  let v := LpToLpRestrictCLM ℂ ℂ ℂ volume 2 S u
  have h : (v : ℂ → ℂ) =ᵐ[Measure.map coordinates area] u := by
    rw [coord_area]
    exact LpToLpRestrictCLM_coeFn ℂ S u
  exact (Lp.coeFn_compMeasurePreserving v disk_area).trans
    (ae_of_ae_map coordinates.continuous.aemeasurable h)

theorem lift_ae (L : ℝ) (j : ℕ) (u : GlobalWave) :
    (liftPatch L j u : Disk → ℂ) =ᵐ[area] fun z => u ((back L)^[j] (coordinates z)) := by
  have hh : (shiftBack L j u : ℂ → ℂ) =ᵐ[Measure.map coordinates area]
      (u : ℂ → ℂ) ∘ (back L)^[j] := by
    rw [coord_area]
    exact ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving u ((back_area L).iterate j))
  exact (cut_disk_ae (shiftBack L j u)).trans
    (ae_of_ae_map coordinates.continuous.aemeasurable hh)

theorem lift_rep (L : ℝ) (j : ℕ) {u : GlobalWave} {f : ℂ → ℂ}
    (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (liftPatch L j u : Disk → ℂ) =ᵐ[area] fun z => f ((back L)^[j] (coordinates z)) := by
  have h₁ : (u : ℂ → ℂ) =ᵐ[Measure.map (back L)^[j] volume] f := by
    rw [((back_area L).iterate j).map_eq]
    exact hu
  have h₂ : ∀ᵐ z ∂Measure.map coordinates area, u ((back L)^[j] z) = f ((back L)^[j] z) := by
    rw [coord_area]
    exact ae_restrict_of_ae (ae_of_ae_map ((back_area L).iterate j).measurable.aemeasurable h₁)
  exact (lift_ae L j u).trans (ae_of_ae_map coordinates.continuous.aemeasurable h₂)

#print axioms inverse_move
#print axioms move_inverse
#print axioms back_area
#print axioms disk_area
#print axioms cut_disk_norm
#print axioms lift_contract
#print axioms cut_disk_ae
#print axioms lift_ae
#print axioms lift_rep

def extendDisk (u : Waves area) (z : ℂ) : ℂ :=
  if h : z ∈ Metric.closedBall (0:ℂ) 4 then u ⟨z,h⟩ else 0

theorem extend_at (u : Waves area) (z : Disk) : extendDisk u (coordinates z) = u z := by
  change extendDisk u z.val = _
  rw [extendDisk,dif_pos z.property]

theorem extend_L2 (u : Waves area) : MemLp (extendDisk u) 2 volume := by
  let D := Metric.closedBall (0:ℂ) 4
  have hz : D.indicator (extendDisk u) = extendDisk u := by
    funext z
    by_cases h : z ∈ D
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,extendDisk,dif_neg h]
  have hd : MemLp (extendDisk u) 2 (Measure.map coordinates area) := by
    rw [coord_embed.measurableEmbedding.memLp_map_measure_iff]
    have he : extendDisk u ∘ coordinates = u := funext (extend_at u)
    rw [he]
    exact Lp.memLp u
  rw [coord_area] at hd
  simpa only [hz] using ((memLp_indicator_iff_restrict (s:=D) measurableSet_closedBall).mpr hd)

def zeroExtend (u : Waves area) : GlobalWave := (extend_L2 u).toLp _

theorem cut_extend (u : Waves area) : cutDisk (zeroExtend u) = u := by
  have hr : (zeroExtend u : ℂ → ℂ) =ᵐ[Measure.map coordinates area] extendDisk u := by
    rw [coord_area]
    exact ae_restrict_of_ae (MemLp.coeFn_toLp (extend_L2 u))
  apply Lp.ext
  filter_upwards [cut_disk_ae (zeroExtend u),
    ae_of_ae_map coordinates.continuous.aemeasurable hr] with z hz hu
  exact hz.trans (hu.trans (extend_at _ _))

theorem move_area (L : ℝ) : MeasurePreserving (move L) volume volume :=
  (measurePreserving_add_right volume (L:ℂ)).comp Complex.conjLIE.measurePreserving

def shiftForward (L : ℝ) (j : ℕ) : GlobalWave →ₗᵢ[ℂ] GlobalWave :=
  Lp.compMeasurePreservingₗᵢ ℂ (move L)^[j] ((move_area L).iterate j)

theorem shift_cancel (L : ℝ) (j : ℕ) (u : GlobalWave) :
    shiftBack L j (shiftForward L j u) = u := by
  change Lp.compMeasurePreserving (back L)^[j] ((back_area L).iterate j)
    (Lp.compMeasurePreserving (move L)^[j] ((move_area L).iterate j) u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (move L)^[j] ∘ (back L)^[j] = id :=
    funext ((show Function.LeftInverse (move L) (back L) from move_inverse L).iterate j)
  have aux (g : ℂ → ℂ) (h : MeasurePreserving g volume volume) (hg : g = id) :
      Lp.compMeasurePreserving g h u = u := by
    subst g
    exact Lp.compMeasurePreserving_id_apply _
  exact aux _ _ he

def localSource (L : ℝ) (j : ℕ) (u : Waves area) := shiftForward L j (zeroExtend u)

theorem source_recover (L : ℝ) (j : ℕ) (u : Waves area) :
    liftPatch L j (localSource L j u) = u := by
  change cutDisk (shiftBack L j (shiftForward L j (zeroExtend u))) = u
  rw [shift_cancel,cut_extend]

#print axioms extend_at
#print axioms extend_L2
#print axioms cut_extend
#print axioms move_area
#print axioms shift_cancel
#print axioms source_recover
end Helmholtz.Instability.P1HS.Cone.WFC1



