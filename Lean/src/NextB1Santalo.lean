import NextB1Cylinder
import Helmholtz.SimpleOptical

/-! The change of variables used in the operator estimates gives
the full arclength Santaló identity as well. This identifies both
parameterizations with the same physical trajectories and the same
measure, even at a seam of the half-open arclength square. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalVariation (seg spd)
open Helmholtz.Simple.OpticalComparison (period length speed travel length_continuous)
open Helmholtz.Simple.Rigidity (Traces inflow rayMass time)
open scoped Topology Real ContDiff ENNReal
set_option maxHeartbeats 2200000

variable {b T : ℝ} {n : Medium} {U ρ : Traces} {γ : OpticalComparison.Rays}

theorem boundary_box (b : ℝ) :
    boundaryMeasure b = volume.restrict (periodRegion (period b)) := by
  unfold boundaryMeasure periodRegion period
  simp only [Measure.volume_eq_prod,← Measure.prod_restrict,restrict_Ico_eq_restrict_Ioc]

def mass (γ : OpticalComparison.Rays) (n : Medium) (f : Plane → ℝ) (z : ArcPair) :=
  OpticalComparison.length (fun x => f x * speed n x) (γ z.1 z.2)

theorem Tube.mass_eq (h : Tube b n γ) (a : LapChart b n U)
    (f : Plane → ℝ) {q : ArcPair} (hq : q ∈ incomingWindow b) :
    mass γ n f (endpoint b U q) = inflow n.n (normalized b n) f q := by
  have hx : flight n b q := all_flights h.radius a.simple q.1 hq.2
  rw [mass,(h.same a.simple hq (a.hits hq)).1,OpticalComparison.length,inflow,rayMass]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  erw [Rigidity.density,spd,hx.derivative ht,(hx.path t).deriv,speed,mul_assoc]

theorem Tube.santalo (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ)
    (hi : Rigidity.SantaloFormula b n.n (normalized b n)) :
    OpticalComparison.Santalo b n γ ρ := by
  intro f hf
  have hc : Continuous (mass γ n f) := length_continuous h.joint (hf.mul n.cont.sqrt)
  have hg : Continuous (Function.uncurry fun s t =>
      OpticalComparison.length (fun x => f x * speed n x) (γ s t) * ρ s t) := hc.mul r.incoming.1
  have hb : 0 ≤ period b := (Rigidity.circulation_pos (zero_lt_one.trans h.radius)).le
  have hs := (hi f hf.continuousOn).2
  rw [entrance_measure] at hs
  rw [box_integral hb hg,← boundary_box]
  calc
    _ = ∫ z, ρ z.1 z.2 * mass γ n f z ∂boundaryMeasure b := by
      apply integral_congr_ae
      filter_upwards with z
      exact mul_comm _ _
    _ = ∫ q, mass γ n f (endpoint b U q) ∂incomingMeasure b :=
      (a.continuous_change r hc).symm
    _ = ∫ q, inflow n.n (normalized b n) f q ∂incomingMeasure b :=
      integral_congr_ae ((ae_window b).mono (fun _ hq => h.mass_eq a f hq))
    _ = _ := hs.trans (by simp only [mul_comm (n.n _) (f _)])

theorem Tube.geometry (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ)
    (he : travel n γ = time b n.n)
    (hi : Rigidity.SantaloFormula b n.n (normalized b n)) :
    BoundaryGeometry b n γ ρ := by
  refine ⟨h.minimizer,h.joint,?_,h.santalo a r hi⟩
  rw [he]
  exact r.incoming

theorem Tube.geometry_of_area (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ)
    (he : travel n γ = time b n.n)
    {Q : Entry} (hi : FlightArea n b T (actualFlow b) (actualExit b) Q) :
    BoundaryGeometry b n γ ρ := by
  have ho : OpticalRays {n} b (actualFlow b) (actualExit b) :=
    physical_flow h.radius (by rintro _ rfl; exact a.simple)
  exact h.geometry a r he (santalo_normalized ho (mem_singleton _) hi)

#print axioms Tube.santalo
#print axioms Tube.geometry_of_area
end Helmholtz.Simple.Upper.Incoming.Boundary
end
