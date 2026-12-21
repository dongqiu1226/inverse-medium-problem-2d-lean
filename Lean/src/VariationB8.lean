import NextB1Variation
import GeWKBInvertible
import NextB1Free

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Paper.WKB (quarter horizontal vertical transverse_zero)
open Helmholtz.Simple.FiniteMorse.RealArc (JacobiOn)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace VariationB8

def position (Z : ℝ → Orbit) (s t : ℝ) : Plane := (Z s t).1

/-- Differentiating a moving evaluation adds only a longitudinal velocity. -/
theorem moving_derivative {n : Medium} {X V : ℝ → Plane} {Z : ℝ → Orbit}
    {d : ℝ → ℝ} {s : ℝ}
    (hz : solution n (X s) (V s) (Z s))
    (h : DifferentiableAt ℝ (Function.uncurry (position Z)) (s,d s))
    (hd : DifferentiableAt ℝ d s) :
    deriv (fun u => position Z u (d u)) s =
      deriv (fun u => position Z u (d s)) s + deriv d s • (Z s (d s)).2 := by
  have hp : HasDerivAt (fun u => (u,d u)) (1,deriv d s) s :=
    (hasDerivAt_id' s).prodMk hd.hasDerivAt
  have hF : HasFDerivAt (Function.uncurry (position Z))
      (fderiv ℝ (Function.uncurry (position Z)) (s,d s)) ((fun u => (u,d u)) s) :=
    h.hasFDerivAt
  have composed := hF.comp_hasDerivAt s hp
  have chain : HasDerivAt (fun u => position Z u (d u))
      (fderiv ℝ (Function.uncurry (position Z)) (s,d s) (1,deriv d s)) s :=
    composed
  have hv := (vertical (H := position Z) h).unique (components hz (d s)).1
  have split : ((1,deriv d s) : ℝ × ℝ) = (1,0) + deriv d s • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [chain.deriv,split,map_add,map_smul,hv,(horizontal (H := position Z) h).deriv]

def normal (n : Medium) (Z : ℝ → Orbit) (s t : ℝ) : ℝ :=
  n.n (position Z s t) * inner ℝ (deriv (fun u => position Z u t) s) (quarter (Z s t).2)

/-- A single geodesic variation at fixed time. No endpoint function,
stationary equation, disk, uniform estimate or scattering input occurs. -/
def FixedTimeJacobi : Prop :=
  ∀ (n : Medium), ContDiff ℝ 4 n.n →
    ∀ (X V : ℝ → Plane) (Z : ℝ → Orbit), Differentiable ℝ X → Differentiable ℝ V →
    (∀ s, 1 < ‖X s‖) → (∀ s, ‖V s‖ = 1) →
    (∀ s, solution n (X s) (V s) (Z s)) →
    Differentiable ℝ (Function.uncurry (position Z)) ∧
    ∀ s T : ℝ, 0 < T →
      JacobiOn (curvatureTime n (Z s)) (normal n Z s) (deriv (normal n Z s)) T

/-- Every sufficiently short signed segment of a nearby shot is free.
Scaling to [0,1] also handles negative observation times. -/
theorem free_germ {n : Medium} {X V : ℝ → Plane} {Z : ℝ → Orbit} {s : ℝ}
    (hz : ∀ u, solution n (X u) (V u) (Z u)) (hx : 1 < ‖X s‖)
    (h : Differentiable ℝ (Function.uncurry (position Z))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ ball s δ, ∀ t ∈ ball (0:ℝ) δ,
      1 < ‖position Z u t‖ ∧ position Z u t = X u + t • V u := by
  have hx' : 1 < ‖Function.uncurry (position Z) (s,0)‖ := by
    simpa only [Function.uncurry,position,(hz s).1] using hx
  have ho : {p : ℝ × ℝ | 1 < ‖position Z p.1 p.2‖} ∈ 𝓝 (s,(0:ℝ)) := by
    exact h.continuous.norm.continuousAt (x := (s,0)) (Ioi_mem_nhds hx')
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ho
  have ext (u : ℝ) (hu : u ∈ ball s δ) (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) :
      1 < ‖position Z u t‖ := by
    have hm : (u,t) ∈ ball (s,(0:ℝ)) δ := by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hu) (Metric.mem_ball.mp ht)
    have ht' := hball hm
    exact ht'
  refine ⟨δ,hδ,?_⟩
  intro u hu t ht
  refine ⟨ext u hu t ht,?_⟩
  have he := exterior_affine (scale_orbit (hz u) t) zero_le_one (by
    intro r hr
    change 1 < ‖position Z u (t*r)‖
    apply ext u hu (t*r)
    rw [Metric.mem_ball,dist_zero_right,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [Real.norm_eq_abs,abs_of_nonneg hr.1]; exact hr.2))
      (by simpa only [Metric.mem_ball,dist_zero_right] using ht))
  simpa only [rescaleOrbit,mul_one,one_smul,position] using he

theorem initial_derivative {n : Medium} {X V : ℝ → Plane} {Z : ℝ → Orbit} {s : ℝ}
    (hz : ∀ u, solution n (X u) (V u) (Z u)) (hx : 1 < ‖X s‖)
    (hX : Differentiable ℝ X) (hV : Differentiable ℝ V)
    (h : Differentiable ℝ (Function.uncurry (position Z))) :
    HasDerivAt (normal n Z s) (inner ℝ (deriv V s) (quarter (V s))) 0 := by
  obtain ⟨δ,hδ,free⟩ := free_germ hz hx h
  have hs : s ∈ ball s δ := mem_ball_self hδ
  have germ : normal n Z s =ᶠ[𝓝 0] fun t =>
      inner ℝ (deriv X s) (quarter (V s)) + t * inner ℝ (deriv V s) (quarter (V s)) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hδ] with t ht
    have hu : (fun u => position Z u t) =ᶠ[𝓝 s] fun u => X u + t • V u := by
      filter_upwards [ball_mem_nhds s hδ] with u hu
      exact (free u hu t ht).2
    have ht' : position Z s =ᶠ[𝓝 t] fun r => X s + r • V s := by
      filter_upwards [isOpen_ball.mem_nhds ht] with r hr
      exact (free s hs r hr).2
    have hv : (Z s t).2 = V s := by
      have hv' : HasDerivAt (position Z s) (Z s t).2 t := (components (hz s) t).1
      have hd := ((hasDerivAt_id' t).smul_const (V s)).const_add (X s)
      rw [← hv'.deriv,ht'.deriv_eq,hd.deriv,one_smul]
    have hd : HasDerivAt (fun u => X u + t • V u) (deriv X s + t • deriv V s) s :=
      (hX s).hasDerivAt.add ((hV s).hasDerivAt.const_smul t)
    rw [normal,n.exterior _ (free s hs t ht).1.le,one_mul,hv,hu.deriv_eq,hd.deriv,
      inner_add_left,real_inner_smul_left]
  have he := ((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ (deriv V s) (quarter (V s)))).const_add
    (inner ℝ (deriv X s) (quarter (V s)))
  simpa only [one_mul] using he.congr_of_eventuallyEq germ

theorem normal_variation (classicalJacobi : FixedTimeJacobi) : NormalVariationFormula := by
  intro n hn X V Z hX hV hx hv hz s T hT
  obtain ⟨h,hj⟩ := classicalJacobi n hn X V Z hX hV hx hv hz
  refine ⟨normal n Z s,deriv (normal n Z s),hj s T hT,?_,
    (initial_derivative hz (hx s) hX hV h).deriv,?_⟩
  · have hzero : (fun u => position Z u 0) = X := by
      funext u
      simp only [position,(hz u).1]
    rw [normal,hzero]
    simp only [position,(hz s).1]
    simp only [n.exterior _ (hx s).le,one_mul]
  intro d hd _
  change normal n Z s (d s) = n.n (position Z s (d s)) *
    inner ℝ (deriv (fun u => position Z u (d u)) s) (quarter (Z s (d s)).2)
  rw [moving_derivative (X := X) (V := V) (Z := Z) (d := d) (s := s) (hz s) (h _) hd,inner_add_left,real_inner_smul_left,
    real_inner_comm (quarter (Z s (d s)).2) (Z s (d s)).2,transverse_zero,mul_zero,add_zero] <;> rfl

#print axioms normal_variation
end VariationB8
end Helmholtz.Simple.Upper.Incoming.Boundary
end
