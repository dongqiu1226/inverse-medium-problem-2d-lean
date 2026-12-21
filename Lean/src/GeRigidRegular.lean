import GeRigidArc

/-!
Lemma 5.3, lines 1568–1581. Classification C.
Only the individual travel times off the diagonal require the
ordinary smooth-distance theorem for simple metrics. The difference
is proved C² across the diagonal.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Concentration.BTwo.Ge (NearC)

def Away (b : ℝ) (n : Index) := ∀ s t : ℝ, boundaryPoint b s ≠ boundaryPoint b t →
  ContDiffAt ℝ 2 (Function.uncurry (time b n)) (s,t)

def entryRate (F : Traces) (s t : ℝ) := deriv (fun x ↦ F x t) s
def exitRate (F : Traces) (s t : ℝ) := deriv (F s) t

variable {n m : Index} {b s t : ℝ}

theorem arc_continuity (b : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ‖boundaryPoint b p.2 - boundaryPoint b p.1‖) :=
  (((boundary_continuous b).comp continuous_snd).sub
    ((boundary_continuous b).comp continuous_fst)).norm

theorem collar_near (hb : 1 < b) (h : CollarMedium b n)
    (hs : boundaryPoint b s = boundaryPoint b t) :
    Function.uncurry (time b n) =ᶠ[𝓝 (s,t)]
      fun q ↦ ‖boundaryPoint b q.2 - boundaryPoint b q.1‖ := by
  obtain ⟨c,hc,hf⟩ := collar_distance h hb
  have hd : ‖boundaryPoint b t - boundaryPoint b s‖ < c := by simpa [hs] using hc
  filter_upwards [((arc_continuity b).tendsto (s,t)).eventually (Iio_mem_nhds hd)] with p hp
  exact hf _ _ (boundary_radius (zero_lt_one.trans hb) p.1)
    (boundary_radius (zero_lt_one.trans hb) p.2) (le_of_lt hp)

theorem difference_regular (hb : 1 < b)
    (hn : CollarMedium b n) (hm : CollarMedium b m)
    (ha : Away b n) (hc : Away b m) :
    ContDiff ℝ 2 (Function.uncurry (difference b n m)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,t⟩
  by_cases he : boundaryPoint b s = boundaryPoint b t
  · have hh := (collar_near hb hn he).trans (collar_near hb hm he).symm
    have hz : Function.uncurry (difference b n m) =ᶠ[𝓝 (s,t)] fun _ ↦ (0:ℝ) := by
      filter_upwards [hh] with p hp
      exact sub_eq_zero.mpr hp
    exact contDiffAt_const.congr_of_eventuallyEq hz
  exact (ha s t he).sub (hc s t he)

theorem difference_diag (hb : 1 < b)
    (hn : CollarMedium b n) (hm : CollarMedium b m) (s : ℝ) :
    difference b n m s s = 0 :=
  sub_eq_zero.mpr (((collar_near (s := s) hb hn rfl).trans
    (collar_near (s := s) hb hm rfl).symm).self_of_nhds)

theorem time_right_continuous (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) : Continuous (time b n s) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc : ContinuousAt (Function.uncurry (time b n)) (s,t) := by
    by_cases he : boundaryPoint b s = boundaryPoint b t
    · exact (arc_continuity b).continuousAt.congr (collar_near hb hn he).symm
    exact (ha s t he).continuousAt
  exact hc.comp (show ContinuousAt (fun u : ℝ ↦ (s,u)) t by fun_prop)

#print axioms arc_continuity
#print axioms collar_near
#print axioms difference_regular
#print axioms difference_diag
#print axioms time_right_continuous
end Helmholtz.Simple.Rigidity
end
