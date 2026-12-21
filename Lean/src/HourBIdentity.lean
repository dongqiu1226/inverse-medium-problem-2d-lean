import HourBJacobi

/-! A single polar chart gives the interior and boundary observations.
The index of the source is the second variable of the measured kernel.
The time convention in the stationary estimate is reversed by symmetry
of the infimum over admissible paths. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (Pair)
open Helmholtz.Simple.PhaseLift.Single (separated)
open Helmholtz.Simple.OpticalVariation (distance)
open MeasureTheory Set Metric Filter
open scoped Real ContDiff Topology
set_option maxHeartbeats 2400000

variable {s : Survey} {a : Settings s} {d : Transport} {p : ℝ → Beam} {n : Medium}
    {χ : ContDiffBump (0:Plane)} {H : Profile} {K C δ J t : ℝ} {o : Observation}

/-- Coordinates in the overlap of the fan and the survey are the
minimizing optical chart, and the radial Jacobi fields solve the scalar
Jacobi equation. Only the Jacobian, not its inverse square root, is
bounded above. -/
structure MatchedRays (q : ∀ t, Panel s a d χ H K C δ n (p t) t) (J : ℝ) : Prop where
  minimize : ∀ t u θ, PolarBeam (p t) n (pole s t) (q t).X (q t).T (q t).r u θ →
    ‖(q t).X u θ‖ ≤ s.b →
    distance s.b (pole s t) ((q t).X u θ) n.n = u
  jacobi : ∀ t u θ, PolarBeam (p t) n (pole s t) (q t).X (q t).T (q t).r u θ →
    ‖(q t).X u θ‖ = s.b → JacobiEquation n (q t).X u θ ∧
      jacobian n (q t).X θ u ≤ J
  overlap : ∀ t u θ, PolarBeam (p t) n (pole s t) (q t).X (q t).T (q t).r u θ →
    ‖(q t).X u θ‖ < 1 →
    s.j n (pole s t) ((q t).X u θ) = jacobian n (q t).X θ u ∧
    s.correct n ((q t).X u θ) t = secondary (angularDensity n.n (q t).X) (q t).r u θ
  measurable : Measurable (fun z : Pair ↦ (p z.2).a (pole s z.1)) ∧
    Measurable (fun z : Pair ↦ (p z.2).b (pole s z.1))

theorem Panel.evaluate {x : Plane} {p₀ : Beam} (q : Panel s a d χ H K C δ n p₀ t)
    (h : PanelSizes s a d χ C δ) (hx : ‖x‖ ≤ s.b) (hd : d.r ≤ ‖x-pole s t‖) :
    JetPoint p₀ n (pole s t) q.X q.T q.r C x := by
  have hr : ‖x‖ ≤ χ.rOut :=
    hx.trans ((h.disk.le.trans h.inner).trans χ.rIn_lt_rOut.le)
  exact q.charts x (.inl hr) hd x (mem_closedBall_self h.thick.le)

variable {q : ∀ t, Panel s a d χ H K C δ n (p t) t}

theorem MatchedRays.interior (h : MatchedRays q J) (hs : PanelSizes s a d χ C δ) :
    InteriorRays s n p := by
  intro t x hx
  rw [mem_ball,dist_zero_right] at hx
  have hb := s.hd.trans s.hb
  have hd : d.r ≤ ‖x-pole s t‖ := by
    have hh := norm_sub_le x (x-pole s t)
    rw [sub_sub_cancel,pole_norm] at hh
    linarith [hs.radius,d.hr]
  obtain ⟨u,θ,he,hp⟩ := ((q t).evaluate hs (hx.trans hb).le hd).chart
  subst x
  obtain ⟨hj,hb'⟩ := h.overlap t u θ hp hx
  refine ⟨?_,?_,?_⟩
  · change (p t).φ _ = distance s.b _ (pole s t) n.n
    rw [Rigidity.disk_symmetric,h.minimize t u θ hp (hx.trans hb).le]
    exact hp.travel.point
  · change (p t).a _ = (Real.sqrt (8*π*s.j n (pole s t) ((q t).X u θ)))⁻¹
    rw [hj]
    exact hp.amplitude
  exact hp.second.point.trans hb'.symm

theorem MatchedRays.boundary (h : MatchedRays q J) (hs : PanelSizes s a d χ C δ)
    (hρ : o.ρ = 2*d.r) (hc : o.c ≤ (Real.sqrt (8*π*J))⁻¹) (hB : C ≤ o.B) :
    BoundaryRaysE s o n p := by
  refine ⟨hs.jets.trans hB,h.measurable.1,h.measurable.2,?_⟩
  intro z hz
  let x := pole s z.1
  let t := z.2
  have hx : ‖x‖ = s.b := pole_norm s _
  have hd : d.r ≤ ‖x-pole s t‖ := by
    change o.ρ ≤ dist x (pole s t) at hz
    rw [dist_eq_norm,hρ] at hz
    linarith [d.hr]
  have hj := (q t).evaluate hs hx.le hd
  obtain ⟨u,θ,he,hp⟩ := hj.chart
  have hu : ‖(q t).X u θ‖ = s.b := he.symm ▸ hx
  obtain ⟨hj',hh⟩ := h.jacobi t u θ hp hu
  have ht : times s n z.1 t = u := by
    change distance s.b x (pole s t) n.n = _
    rw [Rigidity.disk_symmetric,← he]
    exact h.minimize t u θ hp hu.le
  refine ⟨?_,?_,hj.secondary.trans hB,?_⟩
  · change (p t).φ x = times s n z.1 t
    rw [ht,← he]
    exact hp.travel.point
  · change o.c ≤ (p t).a x
    rw [← he]
    exact hc.trans (hp.amplitude_lower hh)
  change Helmholtz.P1S5Flow.Perturb.rayAmplitudeE n (times s n z.1 t) ((p t).a x)
  rw [ht,← he]
  exact hp.normalized_amplitude hj'

#print axioms MatchedRays.interior
#print axioms MatchedRays.boundary
end Helmholtz.Simple.Upper.Defect
end
