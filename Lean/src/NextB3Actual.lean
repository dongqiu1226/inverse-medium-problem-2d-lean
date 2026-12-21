import NextB3Cover
import NextB1Flow

/-! The smoothed subfamily of main.tex 1442–1443 has five derivatives.
At this stage (and only for those media) apply the path-space implicit
function theorem at order four. The C⁴ limit family is used separately. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open Helmholtz.WFB2.Paths (integrate)
open Helmholtz.Interfaces.RayForms.OpticalPath
  (residual fieldMap Op liftPhase lin unitEquiv lin_unit residual_deriv residual_eq)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

variable {S : Set Medium} {n : Medium} {b : ℝ} {x v y : Plane}

open Helmholtz.WFB1.Rays (christoffel)
open Helmholtz.Concentration (direction basisVec)
open Helmholtz.Concentration.BTwo (basis_expand)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.Upper.Incoming.Boundary
namespace Actual

theorem christoffel_four (hn : ContDiff ℝ 5 n.n) :
    ContDiff ℝ 4 (christoffel n) := by
  have hd : ContDiff ℝ 4 (fderiv ℝ n.n) := hn.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 4 (gradient n.n) := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd
  have h₀ : ContDiff ℝ 4 n.n := hn.of_le (by norm_num)
  have hx : ContDiff ℝ 4 (fun z : Plane × Plane ↦ z.1) := contDiff_fst
  have hv : ContDiff ℝ 4 (fun z : Plane × Plane ↦ z.2) := contDiff_snd
  exact ((((hd.comp hx).clm_apply hv).div (h₀.comp hx) (fun z ↦ (n.pos z.1).ne')).smul hv).sub
    (((hv.norm_sq ℝ).div ((contDiff_const (c:=(2:ℝ))).mul (h₀.comp hx))
      (fun z ↦ mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (n.pos z.1).ne')).smul (hg.comp hx))

theorem field_four (hn : ContDiff ℝ 5 n.n) :
    ContDiff ℝ 4 (geodesicField n) :=
  contDiff_snd.prodMk (christoffel_four hn).neg

theorem residual_four (hs : SimpleFamily S) (a : Param S)
    (hn5 : ContDiff ℝ 5 (media hs a).n) :
    ContDiff ℝ 4 (residual hs a) := by
  have h : ContDiff ℝ 4 ((fieldMap hs a).comp : OpticalPath.Path → OpticalPath.Path) :=
    Helmholtz.WFB1.Paths.compose_regular 4 (fieldMap hs a)
      (field_four hn5)
  exact contDiff_id.sub ((integrate : Helmholtz.Interfaces.RayForms.OpticalPath.Op).contDiff.comp h)

theorem path_four (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hn5 : ContDiff ℝ 5 (media hs a).n) :
    ContDiff ℝ 4 (phasePath hs a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let u := phasePath hs a p
  let R : PhaseState × OpticalPath.Path → OpticalPath.Path :=
    fun z => residual hs a z.2 - liftPhase z.1
  have hc : ContDiffAt ℝ 4 R (p,u) :=
    (((residual_four hs a hn5).comp contDiff_snd).sub
      (liftPhase.contDiff.comp contDiff_fst)).contDiffAt
  have hn : (4 : ℕ∞ω) ≠ 0 := by norm_num
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p u)
  have hu : (fderiv ℝ R (p,u) ∘L ContinuousLinearMap.inr ℝ PhaseState
      OpticalPath.Path).IsInvertible :=
    ⟨unitEquiv _ (lin_unit hs (a,p)),((residual_deriv hs a p).sub_const (liftPhase p)).unique hd⟩
  have hz : R (p,u) = 0 := sub_eq_zero.mpr (residual_eq hs a p)
  have hcont : Continuous (phasePath hs a) :=
    (phase_path_continuous hs hne).comp (continuous_const.prodMk continuous_id)
  apply (hc.contDiffAt_implicitFunction hn hu).congr_of_eventuallyEq
  have ht : Tendsto (fun y => (y,phasePath hs a y)) (𝓝 p) (𝓝 (p,u)) :=
    tendsto_id.prodMk_nhds hcont.continuousAt
  filter_upwards [ht.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hu)] with y hy
  exact (hy.mp ((sub_eq_zero.mpr (residual_eq hs a y)).trans hz.symm)).symm

def ray (hs : SimpleFamily S) (a : Param S) (y : Plane) : ChartMap :=
  fun u θ => (canonicalOrbit hs a y (direction θ) u).1

theorem directional : ContDiff ℝ 4 direction := by
  rw [show direction = fun θ => Real.cos θ • basisVec 0 + Real.sin θ • basisVec 1 from
    funext fun θ => (basis_expand (direction θ)).symm]
  fun_prop

theorem smooth (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hn : ContDiff ℝ 5 (media hs a).n) (y : Plane) :
    SmoothFan (media hs a) y (ray hs a y) := by
  have hd : ContDiff ℝ 4 (Flow.expMap hs a) :=
    OpticalPath.endpoint.contDiff.comp (path_four hs hne a hn)
  have hX : ContDiff ℝ 4 (Function.uncurry (ray hs a y)) := by
    rw [show Function.uncurry (ray hs a y) = fun p : Coordinates =>
      Flow.expMap hs a (y,p.1 • direction p.2) from
        funext fun p => (Flow.scaled hs a y (direction p.2) p.1).symm]
    exact hd.comp (contDiff_const.prodMk (contDiff_fst.smul (directional.comp contDiff_snd)))
  exact ⟨fun θ => ⟨_,canonical_solution hs a y (direction θ),fun _ => rfl⟩,
    fun s θ => NearC.of_contDiff hX (s,θ)⟩

variable {s : Survey} {hs : SimpleFamily S} {γ : ℝ}

theorem pole_source (h : Helmholtz.Simple.Upper.Incoming.Boundary.Collar hs γ) (hb : s.b = 1+γ)
    (hS : n ∈ S) (hn : ContDiff ℝ 5 n.n) (t : ℝ) :
    let g := standard h hb
    ∃ p : Source n (pole s t) g.r g.R, SmoothFan n (pole s t) p.X := by
  intro g
  have hne : S.Nonempty := ⟨n,hS⟩
  obtain ⟨a,rfl⟩ := covers hs hS
  have hp := smooth hs hne a hn (pole s t)
  have hd := smooth_disk hs hne a (h.simple a)
  have h₁ : 1+2*g.r < ‖pole s t‖ := by
    rw [pole_norm]
    linarith [g.small,g.patch]
  have h₂ : 2*‖pole s t‖-1 < g.R := by
    rw [pole_norm]
    exact g.collar.trans g.chart
  have h₃ : g.R < 1+4*γ := by
    change 1+31*γ/8 < _
    linarith [h.pos]
  obtain ⟨p,he⟩ := hp.cover hd (hn.of_le (by norm_num)) g.small h₁ h₂ h₃
  exact ⟨p,he.symm ▸ hp⟩

theorem all_sources (h : Helmholtz.Simple.Upper.Incoming.Boundary.Collar hs γ) (hb : s.b = 1+γ)
    (hS : n ∈ S) (hn : ContDiff ℝ 5 n.n) :
    let g := standard h hb
    ∃ p : ∀ t, Source n (pole s t) g.r g.R,
      ∀ t, SmoothFan n (pole s t) (p t).X := by
  intro g
  choose p hp using pole_source h hb hS hn
  exact ⟨p,hp⟩

#print axioms path_four
#print axioms all_sources
end Actual
end Helmholtz.Simple.Upper.Defect.Cone
end
