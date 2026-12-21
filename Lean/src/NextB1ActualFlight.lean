import NextB1Momentum

/-! For an arbitrary starting arclength and terminal point, identify
the normalized geodesic with the actual incoming trajectory. The flight
time is the first boundary hit, including for arclengths outside one lap. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (incidence incidence_open arc_distinct momentum circulation time)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000
variable {b s t u w R : ℝ} {n : Medium}

theorem SmoothDisk.on_ray (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) (u : ℝ) :
    (actualFlow b n (s,parameter b n s t)
      (distance n (boundaryPoint b s) (boundaryPoint b t)*u)).1 =
        Boundary.path n (boundaryPoint b s) (boundaryPoint b t) u := by
  obtain ⟨hp,hd⟩ := h.incident hb hR he
  have hv := h.between hb hR s t
  have hf : flight n b (s,parameter b n s t) := all_flights hb hv.simple s hp
  have hz := scale_orbit hf.start (distance n (boundaryPoint b s) (boundaryPoint b t))
  rw [hd,position_eq] at hz
  have heq := phase_uniqueness h.simple.2.1 hz.2 hv.sol.2 (hz.1.trans hv.sol.1.symm)
  exact congrArg (fun Z : Orbit => (Z u).1) heq

theorem SmoothDisk.time_of_flight (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    let q := (s,parameter b n s t)
    (actualFlow b n q (actualExit b n q)).1 = boundaryPoint b t ∧
    actualExit b n q = distance n (boundaryPoint b s) (boundaryPoint b t) := by
  let x := boundaryPoint b s
  let y := boundaryPoint b t
  let d := distance n x y
  let q := (s,parameter b n s t)
  have hv := h.between hb hR s t
  have hp : 0 < d := hv.positive he
  have hf : flight n b q := all_flights hb hv.simple s (h.incident hb hR he).1
  have h₁ := h.on_ray hb hR he 1
  rw [mul_one,hv.stop] at h₁
  suffices hτ : actualExit b n q = d by
    exact ⟨hτ.symm ▸ h₁,hτ⟩
  apply le_antisymm
  · by_contra! he'
    have hh := hf.2.2.2.1 d ⟨hp,he'⟩
    erw [h₁,PhaseLift.Single.boundary_radius (zero_lt_one.trans hb)] at hh
    exact lt_irrefl _ hh
  by_contra! he'
  have ht : actualExit b n q / d ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hf.positive hp,(div_lt_one hp).mpr he'⟩
  have hh := hv.strict hb he ht
  have hn : (actualFlow b n q (d*(actualExit b n q/d))).1 =
      Boundary.path n x y (actualExit b n q/d) := h.on_ray hb hR he _
  rw [mul_div_cancel₀ _ hp.ne'] at hn
  erw [← hn,hf.2.2.1] at hh
  exact lt_irrefl _ hh

theorem SmoothDisk.arrival (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (s : ℝ) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    let q := (s,incidence b n.n s u)
    incidence b n.n s u ∈ momentum ∧
    (actualFlow b n q (actualExit b n q)).1 = boundaryPoint b (s+u) ∧
    time b n.n s (s+u) = actualExit b n q := by
  have he := arc_distinct (zero_lt_one.trans hb) hu s
  obtain ⟨hp,hd⟩ := h.time_of_flight hb hR he
  rw [incidence_open _ hu]
  exact ⟨(h.incident hb hR he).1,hp,
    (h.minimum hb.le hR (on_boundary hb _) (on_boundary hb _)).trans hd.symm⟩

theorem arc_injective (hb : 0 < b) (s : ℝ) :
    InjOn (fun u => boundaryPoint b (s+u)) (Ioo (0:ℝ) (circulation b)) := by
  have hn (u w : ℝ) (hu : u ∈ Ioo (0:ℝ) (circulation b))
      (hw : w ∈ Ioo (0:ℝ) (circulation b)) (he : u < w) :
      boundaryPoint b (s+u) ≠ boundaryPoint b (s+w) := by
    have ht : w-u ∈ Ioo (0:ℝ) (circulation b) :=
      ⟨sub_pos.mpr he,(sub_lt_self _ hu.1).trans hw.2⟩
    have h := arc_distinct hb ht (s+u)
    rw [show s+u+(w-u) = s+w by ring] at h
    exact h
  intro u hu w hw he
  exact le_antisymm (le_of_not_gt fun h => hn _ _ hw hu h he.symm)
    (le_of_not_gt fun h => hn _ _ hu hw h he)

theorem SmoothDisk.unique_angle (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (s : ℝ) : InjOn (incidence b n.n s) (Ioo (0:ℝ) (circulation b)) := by
  intro u hu w hw he
  have h₁ := (h.arrival hb hR s hu).2.1
  have h₂ := (h.arrival hb hR s hw).2.1
  rw [he] at h₁
  exact arc_injective (zero_lt_one.trans hb) s hu hw (h₁.symm.trans h₂)

#print axioms SmoothDisk.arrival
#print axioms SmoothDisk.unique_angle
end Helmholtz.Simple.Upper.Incoming.Boundary
end
