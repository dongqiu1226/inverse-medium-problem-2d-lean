import FinishB3Node

/-! Smooth positive extension of the signed density off the part of
the fan that is used. The singular factors in the transport equation
are functions of a single scalar, so the extension works jointly in
the launch point, the time and the direction. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {c : ℝ} {a : ι → Node → ℝ}

def guardJ (hc : 0 < c) (x : ℝ) := clipped (sq_pos_of_pos hc) (x^2)

theorem guardJ_eq (hc : 0 < c) {x : ℝ} (hx : c ≤ x) : guardJ hc x = x :=
  clipped_square _ (hc.le.trans hx) (pow_le_pow_left₀ hc.le hx _)

theorem guardJ_pos (hc : 0 < c) (x : ℝ) : 0 < guardJ hc x := by
  apply Real.sqrt_pos.mpr
  by_cases he : x = 0
  · have h₀ := (collarBump (sq_pos_of_pos hc)).one_of_mem_closedBall
      (mem_closedBall_self (collarBump (sq_pos_of_pos hc)).rIn_pos.le)
    simpa only [he,zero_pow (by decide : 2 ≠ 0),h₀,zero_add] using (zero_lt_one : (0:ℝ) < 1)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he)
    (collarBump (sq_pos_of_pos hc)).nonneg

theorem guardJ_smooth (hc : 0 < c) : ContDiff ℝ ∞ (guardJ hc) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (clipped_smooth (sq_pos_of_pos hc) (sq_nonneg x)).comp (f:=fun t : ℝ => t^2) x (contDiffAt_id.pow 2)

def densityGuard (hc : 0 < c) (f : Node → ℝ) (p : Node) := guardJ hc (f p)

def leadNode (j : Node → ℝ) (p : Node) := (Real.sqrt (j p))⁻¹

def flux (j : Node → ℝ) (p : Node) :=
  let a := leadNode j
  (dt (dt a) p + dt j p / j p * dt a p +
    1/(j p)^2 * dw (dw a) p + (-(dw j p / (j p)^3)) * dw a p) / (2 * a p)

theorem Every.guard (h : Every 3 a) (hc : 0 < c) :
    Every 3 (fun i => densityGuard hc (a i)) :=
  h.smooth (guardJ_smooth hc)

theorem Every.guarded_lead (h : Every 3 a) (hc : 0 < c) :
    Every 3 (fun i => leadNode (densityGuard hc (a i))) := by
  have hu : ContDiff ℝ ∞ (fun x => (Real.sqrt (guardJ hc x))⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((guardJ_smooth hc).contDiffAt.sqrt (guardJ_pos hc x).ne').inv
        (Real.sqrt_pos.mpr (guardJ_pos hc x)).ne'
  exact h.smooth hu

theorem Every.guarded_flux (h : Every 3 a) (hc : 0 < c) :
    Every 1 (fun i => flux (densityGuard hc (a i))) := by
  let j := fun i => densityGuard hc (a i)
  let b := fun i => leadNode (j i)
  have hj : Every 3 j := h.guard hc
  have hb : Every 3 b := h.guarded_lead hc
  have hv : Every 1 (fun i p => (j i p)⁻¹) :=
    h.down.down.smooth (u:=fun x => (guardJ hc x)⁻¹)
      ((guardJ_smooth hc).inv fun x => (guardJ_pos hc x).ne')
  have ht : Every 1 (fun i p => (2 * b i p)⁻¹) := by
    have hs : ContDiff ℝ ∞ (fun x => (Real.sqrt (guardJ hc x))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        ((guardJ_smooth hc).contDiffAt.sqrt (guardJ_pos hc x).ne').inv
          (Real.sqrt_pos.mpr (guardJ_pos hc x)).ne'
    exact h.down.down.smooth (u:=fun x => (2*(Real.sqrt (guardJ hc x))⁻¹)⁻¹)
      ((contDiff_const.mul hs).inv fun x => mul_ne_zero two_ne_zero
        (inv_ne_zero (Real.sqrt_pos.mpr (guardJ_pos hc x)).ne'))
  have h₂ := hv.smooth (u:=fun x => x^2) (contDiff_id.pow 2)
  have h₃ := hv.smooth (u:=fun x => x^3) (contDiff_id.pow 3)
  have h₄ := (hj.dw.down.mul h₃).smooth (u:=fun x => -x) contDiff_id.neg
  have hh := (((hb.dt.dt.add ((hj.dt.down.mul hv).mul hb.dt.down)).add
    (h₂.mul hb.dw.dw)).add (h₄.mul hb.dw.down)).mul ht
  unfold flux
  simp only [div_eq_mul_inv,one_mul,← inv_pow]
  exact hh

theorem trace_flux (h : Every 3 a) (hc : 0 < c) (i : ι) (y : Plane) :
    forcing (traceRay y (densityGuard hc (a i))) =
      traceRay y (flux (densityGuard hc (a i))) := by
  let j := densityGuard hc (a i)
  have hd := ((h.guard hc).contDiff i).differentiable (by norm_num)
  have ha := ((h.guarded_lead hc).contDiff i).differentiable (by norm_num)
  have ht := ((h.guarded_lead hc).dt.contDiff i).differentiable (by norm_num)
  have hw := ((h.guarded_lead hc).dw.contDiff i).differentiable (by norm_num)
  have he : leading (traceRay y j) = traceRay y (leadNode j) := rfl
  change forcing (traceRay y j) = _
  funext u θ
  rw [forcing,he,lap,jac,invSq,OpticalWKB.drift]
  rw [trace_dt (f:=j) hd y, trace_dw (f:=j) hd y,
    trace_dt (f:=leadNode j) ha y, trace_dw (f:=leadNode j) ha y,
    trace_dt (f:=dt (leadNode j)) ht y, trace_dw (f:=dw (leadNode j)) hw y]
  rfl

#print axioms Every.guarded_flux
#print axioms trace_flux
end Helmholtz.Simple.Upper.Uniform
end
