import NextB1LapRate

/-! If the momentum derivative vanished, all first-order endpoint
motion would come from changing the flight time. It would then be
parallel both to the terminal velocity and to the boundary tangent.
The no-tangent lemma rules this out. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (momentum arcTangent arc_derivative time rate_last)
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (components)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2800000
variable {b R s t : ℝ} {n : Medium} {S : Set Medium}

theorem entry_stationary {p : ℝ → ℝ} (hp : p t ∈ momentum)
    (hd : HasDerivAt p 0 t) (b s : ℝ) :
    HasDerivAt (fun u => entryVelocity b (s,p u)) 0 t := by
  have ha : 0 < 1 - (p t)^2 := by nlinarith [hp.1,hp.2]
  have hh := ((hd.pow 2).const_sub 1).sqrt ha.ne'
  simpa only [Pi.sub_def,Pi.pow_apply,entryVelocity,mul_zero,neg_zero,zero_div,zero_smul,sub_zero] using
    (hd.smul_const (radial (s/b+π/2))).sub (hh.smul_const (radial (s/b)))

theorem arc_not_radial (b t : ℝ) {w : Plane} (hw : inner ℝ (boundaryPoint b t) w ≠ 0)
    (d : ℝ) : arcTangent b t ≠ d • w := by
  intro he
  have hh : inner ℝ (boundaryPoint b t) (arcTangent b t) = 0 := by
    rw [← position_eq,← tangent_eq,real_inner_smul_left,radial_orthogonal,mul_zero]
  rw [he,real_inner_smul_right] at hh
  have hd := (mul_eq_zero.mp hh).resolve_right hw
  rw [hd,zero_smul,← tangent_eq] at he
  have hz := radial_unit (t/b+π/2)
  rw [he,norm_zero] at hz
  exact zero_ne_one hz

theorem SmoothDisk.nondegenerate (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : boundaryPoint b s ≠ boundaryPoint b t)
    (E : Plane → Plane) (hd : Differentiable ℝ E)
    (hE : ∀ w, ∀ Z : Orbit, Helmholtz.Convexity.solution n (boundaryPoint b s) w Z →
      E w = (Z 1).1) : deriv (parameter b n s) t ≠ 0 := by
  intro hz
  let x := boundaryPoint b s
  let y := boundaryPoint b t
  let W := fun u => Boundary.velocity n x (boundaryPoint b u)
  let d := time b n.n s
  let p := parameter b n s
  let η := entryVelocity b (s,p t)
  have hv := h.between hb hR s t
  have ht (u : ℝ) : d u = distance n x (boundaryPoint b u) :=
    h.minimum hb.le hR (on_boundary hb s) (on_boundary hb u)
  have hpos : 0 < d t := by rw [ht]; exact hv.positive he
  have hη : d t • η = W t := by
    rw [ht]
    exact (h.incident hb hR he).2
  have hδ : HasDerivAt d (deriv d t) t :=
    rate_last ((h.off_diagonal hb hR he).differentiableAt (by norm_num))
  have hp : HasDerivAt p 0 t := by
    rw [← hz]
    exact (h.chart hb hR).vertical he
  have hu := entry_stationary (h.incident hb hR he).1 hp b s
  have hw : HasDerivAt W (deriv d t • η) t := by
    have hw' := hδ.smul hu
    simp only [smul_zero,add_zero,zero_add] at hw'
    apply hw'.congr_of_eventuallyEq
    have hc : Tendsto (fun u => (s,u)) (𝓝 t) (𝓝 (s,t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc.eventually (near_distinct he)] with u hu'
    exact ((congrArg (fun c => c • entryVelocity b (s,p u)) (ht u)).trans
      (h.incident hb hR hu').2).symm
  have h₁ : HasDerivAt (boundaryPoint b) (fderiv ℝ E (W t) (deriv d t • η)) t := by
    apply ((hd _).hasFDerivAt.comp_hasDerivAt t hw).congr_of_eventuallyEq
    filter_upwards with u
    have hq := h.between hb hR s u
    exact (hE _ _ hq.sol |>.trans hq.connected.2).symm
  have h₂ : HasDerivAt (Boundary.path n x y) (fderiv ℝ E (W t) (W t)) 1 := by
    have hs : HasDerivAt (fun r : ℝ => r • W t) (W t) 1 := by
      simpa using ((hasDerivAt_id' (1:ℝ)).smul_const (W t))
    have hcomp := (hd _).hasFDerivAt.comp_hasDerivAt 1 hs
    rw [one_smul] at hcomp
    apply hcomp.congr_of_eventuallyEq
    filter_upwards with r
    simpa only [Function.comp_apply,Boundary.path,rescaleOrbit,mul_one,W,x,y] using! (hE _ _ (scale_orbit hv.sol r)).symm
  have hh := no_tangent hb h.simple.2.1 hv.sol hv.left
    ((congrArg norm hv.connected.2).trans_le hv.right) (he.trans_eq hv.connected.2.symm)
      (t:=1) ((congrArg norm hv.connected.2).trans (PhaseLift.Single.boundary_radius
        (zero_lt_one.trans hb) t))
  rw [hv.connected.2] at hh
  have h₃ := (arc_derivative (zero_lt_one.trans hb) t).unique h₁
  have h₄ := h₂.unique (components hv.sol 1).1
  apply arc_not_radial b t hh (deriv d t / d t)
  rw [h₃,← h₄,← map_smul,show (deriv d t / d t) • W t = deriv d t • η by
    rw [← hη,smul_smul,div_mul_cancel₀ _ hpos.ne']]

theorem lap_rate (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hb : 1 < b) (hR : b < R) (hd : SimpleDisc (media hs a) R) :
    LapRate b (media hs a) (rate b (media hs a)) := by
  have h := smooth_disk hs hne a hd
  have ha := h.chart hb hR
  refine ⟨ha.incoming,?_⟩
  intro s t he
  rw [rate,if_neg he]
  apply neg_pos.mpr
  apply (ha.nonpos he).lt_of_ne
  let x := boundaryPoint b s
  refine h.nondegenerate hb hR he (fun w => Flow.expMap hs a (x,w))
    (((Flow.exp_three hs hne a).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num)) ?_
  intro w Z hz
  have hw := canonical_solution hs a x w
  have heq := phase_uniqueness hd.2.1 hw.2 hz.2 (hw.1.trans hz.1.symm)
  exact congrArg (fun z : Orbit => (z 1).1) heq

#print axioms lap_rate
end Helmholtz.Simple.Upper.Incoming.Boundary
end
