import NextB3Actual

/-! Geodesic deviation in dimension two, first part. Euler's
right hand side is half the Euclidean gradient of log n. Its
differential in the moving frame has trace minus the curvature. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone.Deviation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo (grad grad_eval)
open Helmholtz.Simple.OpticalWKB (radial angular)
open Helmholtz.WFB1.Rays (gauss)
open Set Metric MeasureTheory Filter
open scoped Topology Real ContDiff
set_option maxHeartbeats 2200000

variable {n : Medium} {y x v w : Plane} {X : ChartMap} {u t θ : ℝ}

def potential (n : Medium) := fun z => Real.log (n.n z)
def force (n : Medium) (x : Plane) := (1/2:ℝ) • gradient (potential n) x
def tang (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  Inner.inner ℝ (force n (X t θ)) (radial X t θ)
def side (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  Inner.inner ℝ (force n (X t θ)) (quarter (radial X t θ))

theorem rotate_pair (v w : Plane) : Inner.inner ℝ (quarter v) (quarter w) = Inner.inner ℝ v w := by
  change Inner.inner ℝ (!₂[-v 1,v 0] : Plane) (!₂[-w 1,w 0] : Plane) = _
  simp [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  <;> ring

theorem decompose {m : ℝ} (hs : m*‖v‖^2 = 1) (w : Plane) :
    w = (m * Inner.inner ℝ w v) • v + (m * Inner.inner ℝ w (quarter v)) • quarter v := by
  have hq : Inner.inner ℝ v (quarter v) = 0 := by rw [real_inner_comm,transverse_zero]
  have hh : Inner.inner ℝ (w - (m*Inner.inner ℝ w v) • v) v = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linear_combination -Inner.inner ℝ w v * hs
  have he := orthogonal_formula hs ((real_inner_comm _ _).trans hh)
  rw [inner_sub_left,real_inner_smul_left,hq,mul_zero,sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

theorem force_value (hn : Differentiable ℝ n.n) (x : Plane) :
    force n x = (1/(2*n.n x)) • grad n.n x := by
  apply ext_inner_right ℝ
  intro v
  have hp : HasDerivAt (fun a : ℝ => x+a • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he : x+(0:ℝ) • v = x := by simp
  have hl := (hn x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp he.symm
  have hg := (hn.log (fun z => (n.pos z).ne') x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp he.symm
  have h : fderiv ℝ (potential n) x v = fderiv ℝ n.n x v/n.n x := by
    have h' := hg.unique (hl.log (by simpa only [Function.comp_apply,he] using (n.pos x).ne'))
    simpa only [Function.comp_apply,he] using! h'
  rw [force,real_inner_smul_left,inner_gradient_left,h,real_inner_smul_left,grad_eval]
  ring

theorem metric_rate (hn : Differentiable ℝ n.n) (x v : Plane) :
    fderiv ℝ n.n x v = (2*n.n x) * Inner.inner ℝ (force n x) v := by
  rw [force_value hn,real_inner_smul_left,grad_eval]
  field_simp [(n.pos x).ne']

theorem log_smooth (hn : ContDiff ℝ 2 n.n) : ContDiff ℝ 2 (potential n) :=
  hn.log fun z => (n.pos z).ne'

theorem force_smooth (hn : ContDiff ℝ 2 n.n) : ContDiff ℝ 1 (force n) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (potential n)) := (log_smooth hn).fderiv_right (by norm_num)
  exact (contDiff_const (c := (1/2:ℝ))).smul ((InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd)

theorem linear_force (hn : ContDiff ℝ 2 n.n) (x v w : Plane) :
    Inner.inner ℝ (fderiv ℝ (force n) x v) w =
      (1/2:ℝ) * fderiv ℝ (fderiv ℝ (potential n)) x v w := by
  let L := (InnerProductSpace.toDual ℝ Plane).symm
  have hh : DifferentiableAt ℝ (fderiv ℝ (potential n)) x :=
    (((log_smooth hn).fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero) x
  have hd := (L.toContinuousLinearMap.hasFDerivAt.comp x hh.hasFDerivAt).const_smul (1/2:ℝ)
  change Inner.inner ℝ (fderiv ℝ ((1/2:ℝ) •
    (L.toContinuousLinearMap ∘ fderiv ℝ (potential n))) x v) w = _
  rw [hd.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    real_inner_smul_left]
  let F := fderiv ℝ (fderiv ℝ (potential n)) x v
  change (1/2:ℝ) * (InnerProductSpace.toDual ℝ Plane (L F)) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem curvature (hn : ContDiff ℝ 2 n.n) (hs : n.n x*‖v‖^2 = 1) :
    Inner.inner ℝ (fderiv ℝ (force n) x v) v +
      Inner.inner ℝ (fderiv ℝ (force n) x (quarter v)) (quarter v) = -gauss n x := by
  rw [linear_force hn,linear_force hn,← mul_add,frame_trace,gauss,← show
    potential n = (fun z => Real.log (n.n z)) from rfl]
  have he : ‖v‖^2 = 1/n.n x := (eq_div_iff (n.pos x).ne').mpr ((mul_comm _ _).trans hs)
  rw [he]
  ring

theorem tangent_dynamics (h : GeodesicAt n.n X t θ) (hn : Differentiable ℝ n.n) :
    HasDerivAt (fun s => radial X s θ)
      ((-tang n X θ t) • radial X t θ + side n X θ t • quarter (radial X t θ)) t := by
  have hx := (horizontal (H:=X) h.1.1.self_of_nhds).differentiableAt.hasDerivAt
  have hv := (horizontal (H:=radial X) h.1.radial.1).differentiableAt.hasDerivAt
  have hc := (hn (X t θ)).hasFDerivAt.comp_hasDerivAt t hx
  have hprod := hc.smul hv
  have he := hprod.unique h.2.2.2.2
  let m := n.n (X t θ)
  let D := radial (radial X) t θ
  let v := radial X t θ
  let p := tang n X θ t
  let q := side n X θ t
  have hk : (2*m*p) • v + m • D = (m*p) • v + (m*q) • quarter v := by
    rw [← force_value hn,metric_rate hn] at he
    have hz := he.trans (decompose h.speed _)
    simpa only [Function.comp_def,m,D,v,p,q,radial,tang,side,add_comm] using hz
  have hD : D = (-p) • v + q • quarter v := by
    have hm : m ≠ 0 := (n.pos _).ne'
    have h' : m • (D - ((-p) • v + q • quarter v)) = 0 := by
      rw [smul_sub,smul_add,smul_smul,smul_smul,mul_neg,neg_smul]
      rw [mul_assoc,two_mul,add_smul] at hk
      have hz : m • D = ((m*p) • v + (m*q) • quarter v) -
          ((m*p) • v + (m*p) • v) :=
        eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hk)
      rw [hz]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hm)
  change HasDerivAt (fun s => radial X s θ) ((-p) • v + q • quarter v) t
  rw [← hD]
  exact hv

#print axioms curvature
#print axioms tangent_dynamics
end Helmholtz.Simple.Upper.Defect.Cone.Deviation
end
