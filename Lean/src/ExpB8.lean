import PolarB8
import JacobiB8
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.ExpB8
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution)
open Helmholtz.WFB1.Rays (gauss)
open PolarB8 (xy LocalJacobian)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def endpoint (n : Medium) (x v : Plane) : Plane := (traceRay n x v 1).1

/-- Pointwise polar-volume formula for the differential of the exponential
map in dimension two. A positive optical time and nonzero initial speed are
essential. No domain, choice of chart or absence of conjugate points is assumed. -/
def ExponentialVolume : Prop :=
  ∀ (n : Medium), ContDiff ℝ 4 n.n →
  ∀ (x v : Plane) (Z : Orbit), solution n x v Z →
    let d := initialSpeed n x v
    0 < d → ∀ (j p : ℝ → ℝ) (t : ℝ), 0 < t →
      j 0 = 0 → p 0 = 1 →
      (∀ r ∈ Icc 0 t, HasDerivAt j (p r) r) →
      (∀ r ∈ Icc 0 t, HasDerivAt p (-(gauss n (Z (r/d)).1 * j r)) r) →
      DifferentiableAt ℝ (endpoint n x) ((t/d) • v) ∧
      |(fderiv ℝ (endpoint n x) ((t/d) • v)).det| =
        n.n x * |j t| / (n.n (Z (t/d)).1 * t)

theorem criterion (law : ExponentialVolume) : ConjugateCriterion := by
  intro n hn x v Z E hz hE d hd j p t ht hzero hone hj hp he
  have eq : E = endpoint n x := by
    funext w
    obtain ⟨Y,hy,h⟩ := hE w
    rw [endpoint,traceRay_unique (hn.of_le (by norm_num)) hy,h]
  rw [eq]
  have hv := (law n hn x v Z hz hd j p t ht hzero hone hj hp).2
  rw [he,abs_zero,mul_zero,zero_div,abs_eq_zero] at hv
  intro hi
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hv) (LinearMap.ker_eq_bot.mpr hi)

def cart : Plane ≃L[ℝ] Fan :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := PolarB8.frame.symm.toEquiv
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem cart_apply (z : Plane) : cart z = (z 0,z 1) := rfl

def swapScale (c : ℝ) : Fan →L[ℝ] Fan :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![0,c;1,0]).toContinuousLinearMap

theorem swapScale_apply (c : ℝ) (p : Fan) : swapScale c p = (c * p.2,p.1) := by
  unfold swapScale
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp

theorem swapScale_det (c : ℝ) : (swapScale c).det = -c := by
  simp [swapScale,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]

def scale (n : Medium) (x : Plane) (e : Bool) : ℝ :=
  if e then (Real.sqrt (n.n x))⁻¹ else -(Real.sqrt (n.n x))⁻¹

theorem scale_sq (n : Medium) (x : Plane) (e : Bool) :
    |scale n x e| * |scale n x e| = (n.n x)⁻¹ := by
  rw [← abs_mul,← sq]
  have h : scale n x e ^ 2 = (n.n x)⁻¹ := by
    cases e <;> simp [scale,inv_pow,Real.sq_sqrt (n.pos x).le]
  rw [h,abs_of_pos (inv_pos.mpr (n.pos x))]

def launch (n : Medium) (x : Plane) (e : Bool) : Fan → Fan :=
  polarCoord.symm ∘ swapScale (scale n x e)

theorem launch_eq (n : Medium) (x : Plane) (e : Bool) (p : Fan) :
    cart.symm (launch n x e p) = p.2 • orientedV n x e p.1 := by
  apply cart.injective
  rw [cart.apply_symm_apply,launch,Function.comp_apply,swapScale_apply,cart_apply]
  change (scale n x e * p.2 * Real.cos p.1,scale n x e * p.2 * Real.sin p.1) = _
  cases e <;> ext <;> simp [scale,orientedV,opticalV,radial] <;> ring

theorem launch_diff (n : Medium) (x : Plane) (e : Bool) (p : Fan) (hp : 0 < p.2) :
    DifferentiableAt ℝ (launch n x e) p ∧
      |(fderiv ℝ (launch n x e) p).det| = p.2 / n.n x := by
  let L := swapScale (scale n x e)
  have h := (hasFDerivAt_polarCoord_symm (L p)).comp p L.hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  change |(fderiv ℝ (polarCoord.symm ∘ L) p).det| = _
  rw [h.fderiv]
  change |LinearMap.det ((fderivPolarCoordSymm (L p)).toLinearMap.comp L.toLinearMap)| = _
  rw [LinearMap.det_comp]
  change |(fderivPolarCoordSymm (L p)).det * L.det| = _
  dsimp only [L]
  rw [det_fderivPolarCoordSymm,swapScale_det,swapScale_apply]
  change |scale n x e * p.2 * -scale n x e| = _
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hp,mul_comm |scale n x e| p.2,
    mul_assoc,scale_sq,div_eq_mul_inv]

theorem change_frame {E : Plane → Plane} {p : Fan}
    (hd : DifferentiableAt ℝ E (cart.symm p)) :
    DifferentiableAt ℝ (cart ∘ E ∘ cart.symm) p ∧
    (fderiv ℝ (cart ∘ E ∘ cart.symm) p).det = (fderiv ℝ E (cart.symm p)).det := by
  have h := cart.toContinuousLinearMap.hasFDerivAt.comp p (hd.hasFDerivAt.comp p cart.symm.toContinuousLinearMap.hasFDerivAt)
  refine ⟨h.differentiableAt,?_⟩
  refine (congrArg (fun L : Fan →L[ℝ] Fan => L.det) h.fderiv).trans ?_
  exact LinearMap.det_conj (fderiv ℝ E (cart.symm p)).toLinearMap cart.toLinearEquiv

theorem local_jacobian (law : ExponentialVolume) : LocalJacobian := by
  intro n hn x e Z hz θ t ht K J hk hJ
  obtain ⟨_,k,j,p,_,hK,hj,hp,h0,h1,rfl⟩ := hJ
  have hk' (r : ℝ) (hr : r ∈ Icc 0 t) : k r = gauss n (Z θ r).1 := by
    let s : I := ⟨r/t,div_nonneg hr.1 ht.le,(div_le_one ht).mpr hr.2⟩
    have h := (hK s).symm.trans (hk s)
    change k (t*(r/t)) = gauss n (Z θ (t*(r/t))).1 at h
    rwa [mul_div_cancel₀ _ ht.ne'] at h
  have hs := orientedV_unit n x e θ
  have h := law n hn x (orientedV n x e θ) (Z θ) (hz θ) (by rw [hs]; exact zero_lt_one) j p t ht h0 h1 hj
    (fun r hr => by rw [hs,div_one,← hk' r hr]; exact hp r hr)
  rw [hs,div_one] at h
  have eq : PolarB8.frame.symm ∘ xy Z =
      (cart ∘ endpoint n x ∘ cart.symm) ∘ launch n x e := by
    funext q
    simp only [Function.comp_apply,launch_eq,endpoint,
      traceRay_unique (hn.of_le (by norm_num)) (scale_orbit (hz q.1) q.2),
      rescaleOrbit,mul_one]
    rfl
  let a : Fan := (θ,t)
  have he : DifferentiableAt ℝ (endpoint n x) (cart.symm (launch n x e a)) := by
    rw [launch_eq]
    exact h.1
  obtain ⟨hC,hD⟩ := change_frame he
  obtain ⟨hL,hA⟩ := launch_diff n x e a ht
  have comp := hC.hasFDerivAt.comp a hL.hasFDerivAt
  rw [eq]
  refine ⟨comp.differentiableAt,?_⟩
  change |(fderiv ℝ ((cart ∘ endpoint n x ∘ cart.symm) ∘ launch n x e) a).det| = _
  rw [comp.fderiv]
  let C := cart ∘ endpoint n x ∘ cart.symm
  change |LinearMap.det ((fderiv ℝ C (launch n x e a)).toLinearMap.comp
    (fderiv ℝ (launch n x e) a).toLinearMap)| = _
  rw [LinearMap.det_comp]
  change |(fderiv ℝ (cart ∘ endpoint n x ∘ cart.symm) (launch n x e a)).det *
    (fderiv ℝ (launch n x e) a).det| = _
  rw [abs_mul,hD,hA,launch_eq]
  change |(fderiv ℝ (endpoint n x) (t • orientedV n x e θ)).det| * (t / n.n x) = _
  rw [h.2]
  have hx := n.pos x
  have hy := n.pos (Z θ t).1
  field_simp

#print axioms criterion
#print axioms local_jacobian
end Helmholtz.Simple.Upper.Incoming.Boundary.ExpB8
end

