import NextD1Trajectory

/-! Construct one flow for every scale, with no continuity required in
the scale. Both members of the moving pair use the same closed class. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD Helmholtz.HourD.Flight
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Interfaces (Trajectory Smoothing LimitUniqueness)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {S : Set Medium} {G G' : Set Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {d : ℝ}

theorem motion_of_smooth {m : ℝ → Coeff} (peano : LinearPeano) (hs : Smoothing m)
    (hu : LimitUniqueness m) : Nonempty (Motion m) := by
  obtain ⟨C,_,hh⟩ := smoothing_bounds hs
  have choosePath (h : ℝ) (z : Plane × Plane) : ∃ u,
      Bounds (m h) C ∧ ContDiff ℝ 1 (m h) → Trajectory (m h) z u := by
    by_cases he : Bounds (m h) C ∧ ContDiff ℝ 1 (m h)
    · obtain ⟨X,P,hx,hp,hsol⟩ := global_exists peano he.1 he.2 z.1 z.2
      exact ⟨fun t => (X t,P t),fun _ =>
        ⟨Prod.ext hx hp,(hamiltonian (m:=m h) (z:=fun t => (X t,P t)) hsol).2⟩⟩
    · exact ⟨fun _ => z,fun e => (he e).elim⟩
  choose u hu' using choosePath
  exact ⟨fun h t z => u h z t,hs,hu,hh.mono fun h he z => hu' h z he⟩

theorem FlightData.motion (s : FlightData S G G' μ d) (σ : ℝ → S) :
    Nonempty (Causal.MediumAt G' (regularized μ G) (fun h => smoothAt μ (σ h).val.n h) d) := by
  obtain ⟨M⟩ := motion_of_smooth s.peano (s.smooth σ) (s.unique σ)
  obtain ⟨δ,hδ,h⟩ := s.member
  have hm (t : ℝ) : (σ t).val.n ∈ media S := ⟨_,(σ t).property,rfl⟩
  refine ⟨M,?_,Eventually.of_forall fun t => ⟨_,s.contains (hm t),rfl⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht ht'
  have ht₀ := h _ (hm t) t ⟨ht,le_of_lt (show t < δ from ht')⟩
  exact ⟨s.floor _ ht₀,ht₀⟩

variable {a D ρ τ t : ℝ} {R : Requirement} {χ : ℝ → ℝ} {M N : ℕ}

theorem Plan.moving (p : Plan S G μ a D ρ τ t R χ M N)
    (s : FlightData S G G' μ d) {j : Fin M} (σ : ℝ → p.At j) :
    Nonempty (Causal.MediumAt G' (regularized μ G)
      (fun h => leftAt μ (p.chooseAt σ h) h) d) ∧
    Nonempty (Causal.MediumAt G' (regularized μ G)
      (fun h => rightAt μ (p.chooseAt σ h) h) d) :=
  ⟨s.motion (fun h => ⟨_,(p.chooseAt σ h).property.1⟩),
   s.motion (fun h => ⟨_,(p.chooseAt σ h).property.2.1⟩)⟩

#print axioms Plan.moving
end Helmholtz.Nontrapping.ShellGain.Arc
end
