import NextB2Physical

/-! First variation along a segment of metrics. Only the metric
segment and its minimizing paths are used. The parameter may be
smoothly clamped beyond a neighborhood of the closed interval. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalVariation (medium_variation pert distance)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3300000

variable {s : Survey} {a b : Medium} {R M U V : ℝ}

structure Segment (s : Survey) (a b : Medium) (R : ℝ) where
  radius : s.b < R
  N : ℝ → Medium
  start : N 0 = a
  stop : N 1 = b
  disk : ∀ t, SmoothDisk (N t) R
  linear : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 t,
    (N u).n = fun x => a.n x + u * (b.n x-a.n x)
  position : ContDiff ℝ 1 (fun p : Point × ℝ =>
    (actual (disk p.1.2) radius).P (p.1.1,p.2))
  weight : ContDiff ℝ 1 (fun p : Point × ℝ =>
    (actual (disk p.1.2) radius).W (p.1.1,p.2))

def Segment.track (p : Segment s a b R) (u : ℝ) := actual (p.disk u) p.radius

def Segment.source (p : Segment s a b R) (v : Point × ℝ) :=
  (p.track v.1.2).integrand (perturbE a b) (v.1.1,v.2)

def Segment.field (p : Segment s a b R) := jointRow 1 p.source

theorem Segment.regular (p : Segment s a b R) (hf : ContDiff ℝ 1 (perturbE a b)) :
    ContDiff ℝ 1 p.field :=
  joint_regular (p.weight.mul (hf.comp p.position)) 1

theorem Segment.read (p : Segment s a b R) (u : ℝ) :
    slice p.field u = sample (p.track u) (perturbE a b) := rfl

theorem Segment.perturbed (p : Segment s a b R) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), pert (p.N u).n (perturbE b a) t = (p.N (u+t)).n := by
  have he : Tendsto (fun t : ℝ => u+t) (𝓝 0) (𝓝 u) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! (continuous_const.add continuous_id :
      Continuous (fun t : ℝ => u+t)).tendsto 0
  filter_upwards [he.eventually (p.linear u hu)] with t ht
  rw [(p.linear u hu).self_of_nhds,ht]
  funext x
  unfold pert perturbE
  ring

theorem Segment.variation (p : Segment s a b R) (z : EndsE) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => times s (p.N t) z.1 z.2) (-(p.field (z,u))/2) u := by
  let γ := fun t => active s (p.N (u+t)) z
  let m := p.N u
  let x := boundaryPoint s.b z.1
  let y := boundaryPoint s.b z.2
  let f := perturbE b a
  have hlim : ∀ r ∈ OpticalVariation.seg, Tendsto (fun t => γ t r) (𝓝 0) (𝓝 (γ 0 r)) := by
    intro r _
    have hc : Continuous (fun t : ℝ => ((z,u+t),r)) := by fun_prop
    exact (p.position.continuous.comp hc).tendsto 0
  have hmin : ∀ᶠ t in 𝓝 (0:ℝ), OpticalVariation.Admissible s.b x y (γ t) ∧
      OpticalVariation.length (pert m.n f t) (γ t) = distance s.b x y (pert m.n f t) ∧
      OpticalVariation.constantSpeed (pert m.n f t) (γ t) := by
    filter_upwards [p.perturbed hu] with t ht
    unfold m f
    rw [ht]
    exact optimal (p.disk (u+t)) p.radius z
  have hd := medium_variation (zero_lt_one.trans (s.hd.trans s.hb)).le m
    (show Continuous f from b.cont.sub a.cont) hmin hlim
  have hi : (∫ r in (0:ℝ)..1, f (γ 0 r) / m.n (γ 0 r)) =
      -chordTest s m (perturbE a b) z := by
    rw [chordTest,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [γ,add_zero,f,m,perturbE]
    ring
  have he : p.field (z,u) = times s m z.1 z.2 * chordTest s m (perturbE a b) z := by
    change sample (actual (p.disk u) p.radius) (perturbE a b) z.1 z.2 = _
    exact actual_sample_difference (p.disk u) p.radius a b z
  rw [hi] at hd
  have h₀ : HasDerivAt (fun t => times s (p.N (u+t)) z.1 z.2) (-(p.field (z,u))/2) 0 := by
    rw [he,show -(times s m z.1 z.2 * chordTest s m (perturbE a b) z)/2 =
      (2:ℝ)⁻¹ * (distance s.b x y m.n * -chordTest s m (perturbE a b) z) by
        change -(distance s.b x y m.n * _)/2 = _; ring]
    apply hd.congr_of_eventuallyEq
    filter_upwards [p.perturbed hu] with t ht
    unfold m f
    rw [ht]
    rfl
  have hf := (hasDerivAt_id' u).sub_const u
  have h' : HasDerivAt (fun t => times s (p.N (u+t)) z.1 z.2)
      (-(p.field (z,u))/2) (u-u) := by simpa using h₀
  have hi (t : ℝ) : u+(t-u) = t := by ring
  simpa [Function.comp_def,hi] using! h'.comp (h:=fun t => t-u) u hf

theorem Segment.finish (p : Segment s a b R) (hf : ContDiff ℝ 1 (perturbE a b)) :
    primitive p.field 1 = timeGap s a b + timeGap s a b := by
  funext x y
  let z := (x,y)
  have hi : Continuous (fun u => p.field (z,u)) :=
    (p.regular hf).continuous.comp (continuous_const.prodMk continuous_id)
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => (-2)*times s (p.N t) x y) (p.field (z,u)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    convert (p.variation z hu).const_mul (-2) using 1 <;> try rfl
    ring
  change timeRow 1 p.field z = _
  rw [timeRow,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _),p.start,p.stop]
  simp only [timeGap,Pi.add_apply,Pi.sub_apply]
  ring

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
