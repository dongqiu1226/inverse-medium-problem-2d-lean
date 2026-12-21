import GeRigidUniform

/-!
Lemmas 5.2–5.4, lines 1475–1477, 1557–1600. Classification C.
Both periodic directions and the size of the travel-time difference
are consequences of the same two optical metrics.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b p ρ P : ℝ} {n m : Index}

theorem periodic_gap (hb : 1 < b) (n m : Index) :
    periodic2 (time b n-time b m) (OpticalComparison.period b) := by
  rw [← circulation_period]
  have hp := zero_lt_one.trans hb
  refine ⟨?_,periodic_difference hp n m⟩
  intro y x
  change difference b n m (x+circulation b) y = difference b n m x y
  rw [difference_symmetric _ _ _ (x+circulation b) y,periodic_difference hp n m y x,
    difference_symmetric _ _ _ y x]

theorem gap_bound (hb : 1 < b) (hn : CollarMedium b n) (hm : CollarMedium b m)
    (hd : ceilingAt b P n) (ha : ceilingAt b P m) (s t : ℝ) :
    |(time b n-time b m) s t| ≤ Real.sqrt P*(2*b) := by
  obtain ⟨h₀,h₁⟩ := time_bounds hb hn hd s t
  obtain ⟨h₂,h₃⟩ := time_bounds hb hm ha s t
  change |time b n s t-time b m s t| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem zero_gap (hb : 1 < b) (hp : 0 < p)
    (hn : CollarMedium b n) (hm : CollarMedium b m)
    (hd : floorAt b p n) (ha : floorAt b p m)
    (hρ : ρ ≤ radius b p) {s t : ℝ}
    (ht : dist (boundaryPoint b s) (boundaryPoint b t) < 2*ρ) :
    (time b n-time b m) s t = 0 :=
  sub_eq_zero.mpr ((uniform_strip hb hp hn hd hρ s t ht).trans
    (uniform_strip hb hp hm ha hρ s t ht).symm)

#print axioms periodic_gap
#print axioms gap_bound
#print axioms zero_gap
end Helmholtz.Simple.Rigidity
end
