import NextB1Critical

/-! The classical normal Jacobi equation for an arbitrary variation of
unit-speed geodesics. At an endpoint depending on the parameter, the
extra tangent component has zero normal projection. The fixed-endpoint
condition in the stationary problem is proved below by shooting. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.WFB1.Rays (gauss gauss_regular)
open Helmholtz.Paper.WKB (quarter)
open Helmholtz.Paper.Stationary.Critical (angleRate)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.FiniteMorse.RealArc (JacobiOn BasisPair)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2800000

def curvatureTime (n : Medium) (Z : Orbit) (t : ℝ) := gauss n (Z t).1

def NormalVariationFormula : Prop :=
  ∀ (n : Medium), ContDiff ℝ 4 n.n →
    ∀ (X V : ℝ → Plane) (Z : ℝ → Orbit), Differentiable ℝ X → Differentiable ℝ V →
    (∀ s, 1 < ‖X s‖) → (∀ s, ‖V s‖ = 1) →
    (∀ s, solution n (X s) (V s) (Z s)) →
    ∀ s T : ℝ, 0 < T → ∃ f f' : ℝ → ℝ, JacobiOn (curvatureTime n (Z s)) f f' T ∧
      f 0 = inner ℝ (deriv X s) (quarter (V s)) ∧
      f' 0 = inner ℝ (deriv V s) (quarter (V s)) ∧
      ∀ d : ℝ → ℝ, DifferentiableAt ℝ d s → d s ∈ Icc 0 T →
        f (d s) = n.n (Z s (d s)).1 *
          inner ℝ (deriv (fun u => (Z u (d u)).1) s) (quarter (Z s (d s)).2)

variable {n : Medium} {b r R T t : ℝ} {x y v : Plane} {Z : Orbit} {s : Survey}

def fromArc (b : ℝ) (n : Medium) (x : Plane) (u : ℝ) :=
  traceRay n (boundaryPoint b u) (aim b n x u)

theorem SmoothDisk.arc_pair (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hx : ‖x‖ < b) (t : ℝ) :
    ValidPair n b (boundaryPoint b t) x ∧ boundaryPoint b t ≠ x := by
  have hz := boundary_radius (zero_lt_one.trans hb) t
  exact ⟨⟨smaller h.simple hb.le hR.le,hz.le,hx.le⟩,fun he =>
    hx.ne ((congrArg norm he.symm).trans hz)⟩

theorem SmoothDisk.arc_time (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hx : ‖x‖ < b) (t : ℝ) :
    Paper.Stationary.Critical.flight b n.n x t = distance n (boundaryPoint b t) x := by
  exact (h.minimum hb.le hR (mem_closedBall_zero_iff.mpr hx.le)
    (on_boundary hb t)).trans (h.arc_pair hb hR hx t).1.symmetric.symm

theorem SmoothDisk.arc_variation (h : SmoothDisk n R) (H : NormalVariationFormula)
    (hn : ContDiff ℝ 4 n.n) (hb : 1 < b) (hR : b < R) (hx : ‖x‖ < b)
    (hT : 0 < T) (ht : distance n (boundaryPoint b t) x ∈ Icc 0 T) :
    Paper.Stationary.Critical.Variation (aim b n) x b t T (distance n (boundaryPoint b t) x)
      (curvatureTime n (fromArc b n x t)) := by
  have hp := zero_lt_one.trans hb
  have hu := h.arc_pair hb hR hx
  have hz := fun u => (hu u).1.axis_ray (hu u).2
  have hc (u : ℝ) := hb.trans_eq (boundary_radius hp u).symm
  obtain ⟨hv,hd⟩ := h.view hb hR hx
  obtain ⟨f,g,hf,h₀,h₁,he⟩ := H n hn (boundaryPoint b) (aim b n x)
    (fromArc b n x) (fun u => (Rigidity.arc_derivative hp u).differentiableAt)
    hv hc (fun u => (hu u).1.aim_unit (hu u).2 (hc u).le)
    (fun u => (hz u).sol) t T hT
  rw [(Rigidity.arc_derivative hp t).deriv] at h₀
  refine ⟨f,g,hf,h₀,h₁,?_⟩
  let d := Paper.Stationary.Critical.flight b n.n x
  have ha (u : ℝ) : d u = distance n (boundaryPoint b u) x := h.arc_time hb hR hx u
  have hw : (fun u => (fromArc b n x u (d u)).1) = fun _ => x := by
    funext u
    rw [ha u]
    exact congrArg Prod.fst ((hu u).1.axis_path (hu u).2)
  have h' := he d (hd t) ((ha t).symm ▸ ht)
  rw [hw,(hasDerivAt_const t x).deriv,inner_zero_left,mul_zero,ha t] at h'
  exact h'

/-- Linear superposition to produce the cosine solution and later the
Dirichlet field based at the nearer of the two observation times. -/
theorem combine {K f g h k : ℝ → ℝ} (hf : JacobiOn K f g T)
    (hh : JacobiOn K h k T) (a b : ℝ) :
    JacobiOn K (fun s => a*f s+b*h s) (fun s => a*g s+b*k s) T := by
  intro s hs
  refine ⟨((hf s hs).1.const_mul a).add ((hh s hs).1.const_mul b),?_⟩
  convert! ((hf s hs).2.const_mul a).add ((hh s hs).2.const_mul b) using 1
  ring

theorem basis_of_transverse {K f g j p : ℝ → ℝ} (hf : JacobiOn K f g T)
    (hj : JacobiOn K j p T) (h₀ : j 0 = 0) (h₁ : p 0 = 1) (he : f 0 ≠ 0) :
    ∃ c k, BasisPair K c k j p T := by
  refine ⟨_,_,combine hf hj (f 0)⁻¹ (-(f 0)⁻¹ * g 0),hj,?_,?_,h₀,h₁⟩
  · rw [h₀,mul_zero,add_zero,inv_mul_cancel₀ he]
  rw [h₁]
  ring

#print axioms SmoothDisk.arc_variation
#print axioms basis_of_transverse
end Helmholtz.Simple.Upper.Incoming.Boundary
end
