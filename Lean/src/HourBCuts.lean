import HourBPhysicalColumns
import HourDCuts

/-! Pass from the canonical cut inverse on the radius eight disk to
the physical volume equation on the radius one disk. The restriction
of the forcing and the cutoff of the output are both used explicitly. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts Geometry media original canonical_free)
open Helmholtz.Direct.Comparison (OriginalMedium)
open Helmholtz.Data (Medium energyError)
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Simple.Upper (delta delta_energy)
open Helmholtz.Paper.SmoothRows (cutResolvent)
set_option maxHeartbeats 1600000
local notation "Pt" => Helmholtz.Data.Plane

variable {n : Medium} {R : WholeMap} {k C M : ℝ} {H : Profile} {S : Set Medium}

theorem energy_contrast (a b : Medium) :
    contrastL2 a.n b.n = energyError a b := by
  have hd := (delta_energy a b).2
  simp only [delta,sq_abs] at hd
  rw [contrastL2,hd,Real.sqrt_sq (show 0 ≤ energyError a b from norm_nonneg _)]

theorem reduced_volume (c : ClassicalFacts H) (hk : 0 < k) (hr : Canonical R n.n k 8) :
    OutgoingVolume H k n.n (compress R) := by
  have hS : (3:ℝ)/2 < 8 := by norm_num
  have hd := disk_unique c.unique
  obtain ⟨A,hA⟩ := Helmholtz.WFA2.contrast_exists n.cont
    (fun x hx => n.exterior x hx.le) (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨G,hG⟩ := canonical_free c.nicholson c.relations c.green hk hS
  apply local_outgoing
  intro f hf
  let g := f + Helmholtz.WaveWindow.Control.strength k A (R f)
  have hfg : R f = G g := exchange_resolvent hd hr hG hA zero_lt_one unit_eligible f
  have he : ∀ᵐ y : Pt, g y = ballOne.indicator
      (fun z => f z + (k:ℂ)^2 * (material n.n z * R f z)) y := by
    filter_upwards [Lp.coeFn_add f (Helmholtz.WaveWindow.Control.strength k A (R f)),
      contrast_action hA k (R f),hf] with y hy hq hz
    unfold g
    rw [hy,Pi.add_apply,hq,Pi.one_apply,Complex.ofReal_one]
    by_cases hm : y ∈ ballOne
    · rw [indicator_of_mem hm,material]
      push_cast
      ring
    have ho : 1 ≤ ‖y‖ := by simpa [ballOne,Metric.mem_ball] using hm
    simp [hz hm,n.exterior y ho,hm]
  have hx : ∀ᵐ z ∂unitDisk, R f z =
      (ball 8).indicator (Helmholtz.Direct.Comparison.freeField H k (ballSource 8 g)) z := by
    rw [hfg]
    exact ae_restrict_of_ae (free_representation hd c.green hG hk hS g)
  filter_upwards [hx,unit_ae] with z hz hz'
  have hz'' : z ∈ ball 8 := mem_ball.mpr (by linarith)
  rw [hz,indicator_of_mem hz'',free_integral H hk 8 g z]
  unfold unitDisk
  rw [← integral_indicator (show MeasurableSet (ball 8) from Metric.isOpen_ball.measurableSet),
    ← integral_indicator ball_meas]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hm : y ∈ ballOne
  · have hl := inside.mp hm
    have hn : y ∈ ball 8 := mem_ball.mpr (by linarith)
    rw [indicator_of_mem hn,hy,indicator_of_mem hm,indicator_of_mem hm]
  by_cases hl : y ∈ ball 8 <;> simp [hl,hy,hm]

structure CutAt (H : Profile) (n : Medium) (k C : ℝ) (R : WholeMap) : Prop where
  cut : cutResolvent R n.n k 7 7
  small : cutResolvent R n.n k 1 1
  norm : ‖R‖ ≤ C/k
  volume : OutgoingVolume H k n.n (compress R)

theorem all_cuts (c : ClassicalFacts H) (g : Geometry S) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ n ∈ S, MaterialBound M n.n ∧
      ContDiff ℝ 1 n.n ∧ ∀ k : ℝ, 1 ≤ k → ∃ R, CutAt H n k C R := by
  obtain ⟨a,B,Z,ha,hB,hS,hZ,hc⟩ := g
  have hr : ∀ n ∈ media S, OriginalMedium n := by
    rintro _ ⟨n,hn,rfl⟩
    exact original (hS n hn).1
  have hlo : ∀ n ∈ media S, ∀ x, a ≤ n x := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hS n hn).2.1
  have hs : PointwiseSolvable 8 (Z ∪ {n | OriginalMedium n}) := by
    intro m hm
    rcases hm with hm|hm
    · obtain ⟨⟨hd,hl,hf⟩,_⟩ := hZ m hm
      exact c.solvable m hd (fun x => ha.trans_le (hl x)) hf
    change OriginalMedium m at hm
    exact c.solvable m hm.1 hm.2.1 (fun x hx => hm.2.2 x (by linarith))
  obtain ⟨T,_,hcan,hcut,hbound⟩ := Helmholtz.WFA2.common_cut c.nicholson c.relations c.green
    c.lippmann c.hankel c.integration c.unique ha (by norm_num : (7:ℝ)<8) hr hlo hZ hc hs
  obtain ⟨C,hC,hT⟩ := hbound 1 zero_lt_one
  refine ⟨B,C,hB,hC,?_⟩
  intro n hn
  have hmem : n.n ∈ media S := ⟨n,hn,rfl⟩
  obtain ⟨hd,hl,hb⟩ := hS n hn
  have he : Eligible a n.n := ⟨hd,hl,fun x hx => n.exterior x (by linarith)⟩
  refine ⟨⟨n.cont.measurable,hb,fun x hx => n.exterior x (by
    simpa [ballOne,Metric.mem_ball] using hx)⟩,hd,?_⟩
  intro k hk
  have hk' := zero_lt_one.trans_le hk
  have hcan' := hcan n.n hmem k hk'
  exact ⟨T n.n k,hcut n.n hmem k hk',
    cut_from_canonical (disk_unique c.unique) hcan' ha he hk' (by norm_num)
      (by norm_num) (by norm_num),hT n.n hmem k hk,reduced_volume c hk' hcan'⟩

#print axioms reduced_volume
#print axioms all_cuts
end Helmholtz.Optimality.AngularParity.Disk.Wide
end
