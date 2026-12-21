import HourCritical
import Helmholtz.P1S6RadialIntegrable

/- §6.2–6.3. Construct the free outgoing operator on the actual disk.
   The kernel is square-integrable at each fixed k. Nothing in the
   compactness argument gives a uniform bound as k grows. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Nontrapping (chart)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow
local notation "Pt" => Helmholtz.Data.Plane

/-- Standard Hilbert–Schmidt kernel theorem on finite Borel measure spaces.
    In particular this assertion has no wavenumber or medium parameter. -/
def CompactKernel : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (L : X → X → ℂ), MemLp (Function.uncurry L) 2 (μ.prod μ) →
    ∃ T : Waves μ →L[ℂ] Waves μ, IsCompactOperator T ∧
      ∀ f : Waves μ, (T f : X → ℂ) =ᵐ[μ] fun x => ∫ y, L x y * f y ∂μ

def planeKernel (H : Radial.Profile) (k : ℝ) (z : ℂ) :=
  freqKernel H k (0,chart.symm z)

def diskKernel (H : Radial.Profile) (k : ℝ) (x y : Disk) :=
  planeKernel H k (-coordinates x + coordinates y)

variable {H : Radial.Profile} {k : ℝ} {B : ℂ → ℂ}

theorem square_plane (c : ClassicalFacts H) (hk : 0 < k) :
    Integrable (fun z => ‖(Metric.ball (0:ℂ) 9).indicator (planeKernel H k) z‖^2) := by
  let f := fun x : Pt => ‖freqKernel H k (0,x)‖^2
  have hi : Integrable ((ball 9).indicator f) :=
    (integrable_indicator_iff (show MeasurableSet (ball 9) from measurableSet_ball)).mpr
      (row_square c.nicholson c.relations (by norm_num : (0:ℝ) < 9) hk 0)
  refine ((MeasureTheory.integrable_comp chart.symm _).mpr hi).congr
    (Eventually.of_forall ?_)
  intro z
  have he : chart.symm z ∈ ball 9 ↔ z ∈ Metric.ball (0:ℂ) 9 := by
    simp [mem_ball,Metric.mem_ball]
  by_cases hz : z ∈ Metric.ball (0:ℂ) 9
  · simp only [Function.comp_apply,indicator_of_mem (he.mpr hz),indicator_of_mem hz]
    rfl
  · simp [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]

theorem disk_square (c : ClassicalFacts H) (hk : 0 < k) :
    MemLp (Function.uncurry (diskKernel H k)) 2 (area.prod area) := by
  have hm : Measurable (Function.uncurry (diskKernel H k)) := by
    have hc : Continuous (fun p : Disk × Disk =>
        ((0:Pt),chart.symm (-coordinates p.1 + coordinates p.2))) := by fun_prop
    exact (freqKernel_meas c.relations hk).comp hc.measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  let g := fun z => ‖(Metric.ball (0:ℂ) 9).indicator (planeKernel H k) z‖^2
  have hg : Integrable g := square_plane c hk
  let μ := Measure.map coordinates area
  have hs : Integrable (fun p : ℂ × ℂ => g (-p.1+p.2)) (μ.prod volume) :=
    (measurePreserving_prod_neg_add μ volume).integrable_comp_of_integrable (hg.comp_snd μ)
  have hμ : μ ≤ volume := by rw [show μ = _ from coord_area]; exact Measure.restrict_le_self
  have hi := hs.mono_measure (Measure.prod_mono (le_refl μ) hμ)
  have hp := coordinates.continuous.measurable
  unfold μ at hi
  rw [Measure.map_prod_map area area hp hp] at hi
  refine (hi.comp_measurable (hp.prodMap hp)).congr (Eventually.of_forall ?_)
  intro p
  have hd (x : Disk) : ‖coordinates x‖ ≤ 4 := by
    change ‖x.val‖ ≤ 4
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have hz : -coordinates p.1 + coordinates p.2 ∈ Metric.ball (0:ℂ) 9 := by
    rw [Metric.mem_ball,dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg]
    linarith [hd p.1,hd p.2]
  change g (-coordinates p.1+coordinates p.2) = _
  unfold g
  rw [indicator_of_mem hz]
  rfl

theorem disk_row (hb : SameHankel B H) (hk : 0 < k) (x : Disk) :
    diskKernel H k x =ᵐ[area] radial coordinates k⁻¹ B x := by
  have hn : ∀ᵐ z ∂Measure.map coordinates area, z ≠ coordinates x := by
    rw [coord_area]
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  rw [coord_embed.measurableEmbedding.ae_map_iff] at hn
  filter_upwards [hn] with y hy
  have hne : chart.symm (coordinates y) ≠ chart.symm (coordinates x) :=
    fun he => hy (chart.symm.injective he)
  have h := row_eq hb hk x (chart.symm (coordinates y)) hne
  rw [chart.apply_symm_apply] at h
  change diskKernel H k x y = row B k x (coordinates y)
  rw [h,diskKernel,planeKernel,freqKernel,freeKernel,freeKernel,map_add,map_neg,
    sub_zero,add_comm,← sub_eq_add_neg,mul_comm ((k:ℂ)^2)]

end Helmholtz.Instability.P1HS.Cone.Source
end
