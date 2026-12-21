import FinishB3Measured

/-! The estimate is on E₀ itself, including its level set. There is no
common free field to subtract there. The original, unsmoothed second
coefficient is restored in the same trace used for the volume estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Radial (Profile)
open Helmholtz.Simple.PhaseLift
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Concentration.P1S5Geometry (arc_continuous)
open Defect MeasureTheory Set Metric Filter
open scoped ContDiff Real Topology
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {s : Survey} {H : Profile} {o o' : Observation}
  {a : Settings s} {d : Transport} {v : VolumeSettings s} {K k : ℝ} {n : Medium}

private theorem edge_wkb {t a b : Pair → ℝ}
    (ht : Measurable t) (ha : Measurable a) (hb : Measurable b) (k : ℝ) :
    Measurable (fun z => wkb k (t z) (a z) (b z)) := by
  unfold wkb PhaseLift.wave
  fun_prop

private theorem edge_base {f : Pair → ℝ} (hf : Measurable f) :
    Measurable (fun z => (Real.sqrt (8*π*f z))⁻¹) := by
  fun_prop

theorem edge_measurable (hj : (s.model n).Regular s.D s.A)
    (hu : Measurable (Function.uncurry (nearObservation o'.green n s.b k))) :
    Measurable (Function.uncurry
      (restored k (times s n) (boundaryBase s n) (boundaryCorrection s n)
        (nearObservation o'.green n s.b k))) := by
  have ht : Measurable (fun z : Pair => times s n z.1 z.2) := by
    rw [funext (timesE_eq s n)]
    exact (arc_continuous (zero_lt_one.trans (s.hd.trans s.hb)) n).measurable
  have he : Measurable (fun z : Pair => (pole s z.1,z.2)) :=
    ((boundary_continuous s.b).measurable.comp measurable_fst).prodMk measurable_snd
  have hj' := hj.2.2.1.comp he
  have ha : Measurable (fun z : Pair => boundaryBase s n z.1 z.2) := edge_base hj'
  have hb := hj.2.2.2.1.comp he
  have hw := edge_wkb ht ha hb k
  have hdiff := hu.sub hw
  exact hdiff

theorem recorded_trace (q : BeamChart H s o S a d K) (he : Records s o S q.p)
    (hn : n ∈ S) (hk : 1 ≤ k) (hK : K ≤ k) (hD : d.M ≤ v.D)
    (hj : (s.model n).Regular s.D s.A)
    (hu : Measurable (Function.uncurry (nearObservation o'.green n s.b k)))
    (hc : BoundarySettingsE.Correction v o' n k (q.field n k)) :
    remBound (period s.b) k (traceCost s.b v.P v.A v.D) (separated s.b o.ρ)
      (restored k (times s n) (boundaryBase s n) (boundaryCorrection s n)
        (nearObservation o'.green n s.b k)) := by
  let u := fun t => q.field n k t - pointField s o' n k t
  let b := fun x y => (q.p n y).smoothed d k (pole s x)
  have hk' := zero_lt_one.trans_le hk
  have hset : MeasurableSet (separated s.b o.ρ) := by
    have heq : separated s.b o.ρ = {z | 2*d.r ≤ radE s z} :=
      Set.ext (radE_sep (s:=s) q.short)
    rw [heq]
    exact measurableSet_le measurable_const (radE_cont s).measurable
  have hχ (t : ℝ) : q.χ (pole s t) = 1 :=
    q.outer.inside _ ((pole_norm s t).trans_lt q.disk)
  refine boundary_remainder (r:=s.b) (τ:=times s n) (a:=boundaryBase s n)
    (b:=boundaryCorrection s n) (U:=nearObservation o'.green n s.b k) (c:=b) (u:=u) hk v.ha v.hd v.disk hset
    (Eventually.of_forall hc) (edge_measurable (o':=o') hj hu).aestronglyMeasurable ?_ ?_
  · intro z hz
    have hd := (radE_sep (s:=s) q.short z).mp hz
    have h₁ : d.r ≤ ‖pole s z.1-pole s z.2‖ :=
      (show d.r ≤ 2*d.r by linarith [d.hr]).trans hd
    have h₂ := (q.transport n hn k hK z.2).equations (pole s z.1) (by simp [hχ]) h₁
    rw [← (he n hn z hz).2]
    exact (h₂.replacement hk').trans (mul_le_mul_of_nonneg_right hD (ε_pos hk').le)
  intro z hz
  have hd : 2*d.r ≤ ‖pole s z.1-pole s z.2‖ := (radE_sep (s:=s) q.short z).mp hz
  have ht : q.field n k z.2 (pole s z.1) =
      wkb k (times s n z.1 z.2) (boundaryBase s n z.1 z.2) (b z.1 z.2) := by
    change (q.χ (pole s z.1):ℂ)*stitched d (q.p n z.2) (q.η z.2) H
      (pole s z.2) k (pole s z.1) = _
    rw [hχ,Complex.ofReal_one,one_mul,stitched,
      patch_one _ _ ((q.transport n hn k hK z.2).outer _ hd),Beam.field,ansatz,
      ((q.circle n hn).rays z hz).1,(he n hn z hz).1]
    <;> rfl
  change pointField s o' n k z.2 (pole s z.1) =
    _ - (q.field n k z.2 (pole s z.1) - pointField s o' n k z.2 (pole s z.1))
  rw [ht,sub_sub_cancel]

#print axioms recorded_trace
end Helmholtz.Simple.Upper.Uniform
end
