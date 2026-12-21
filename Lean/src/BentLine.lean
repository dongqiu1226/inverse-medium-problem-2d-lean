import ArcMidpoint

/-!
Lemma 2.1. The second derivative test follows a quadratic arc
with prescribed initial acceleration. At parameter zero the arc's
ordinary second derivative of the potential coincides exactly with
its conformal Hessian. No existence of a smoother geodesic flow is used.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Mollify

def acceleration (m : Fn) (x y : Plane) :=
  (‖y‖^2/2) • force m x - (inner ℝ y (force m x)) • y

def arc (x y a : Plane) (t : ℝ) := x + t • y + (t^2/2) • a
def speedAlong (y a : Plane) (t : ℝ) := y + t • a

def second (f : Fn) (x y a : Plane) :=
  fderiv ℝ (fderiv ℝ f) x y y + fderiv ℝ f x a

def value (f : Fn) (x y a z : Plane) (t : ℝ) :=
  f (arc x y a t - z)

def velocity (f : Fn) (x y a z : Plane) (t : ℝ) :=
  fderiv ℝ f (arc x y a t - z) (speedAlong y a t)

def curveSecond (f : Fn) (x y a z : Plane) (t : ℝ) :=
  second f (arc x y a t - z) (speedAlong y a t) a

variable {f m : Fn} {x y a z : Plane} {t : ℝ}

theorem second_metric (m f : Fn) (x y : Plane) :
    second f x y (acceleration m x y) = metricHessian m f x y := by
  rw [second,acceleration,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    metricHessian,force_inner]
  simp only [div_eq_mul_inv]
  ring

theorem arc_derivative (x y a : Plane) (t : ℝ) :
    HasDerivAt (arc x y a) (speedAlong y a t) t := by
  have hu := hasDerivAt_id' t
  have hv : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    convert (hu.pow 2).div_const 2 using 1 <;> try rfl
    norm_num <;> ring
  simpa only [arc,speedAlong,one_smul] using!
    (((hu.smul_const y).const_add x).add (hv.smul_const a))

theorem speed_derivative (y a : Plane) (t : ℝ) :
    HasDerivAt (speedAlong y a) a t := by
  simpa only [speedAlong,one_smul] using! (((hasDerivAt_id' t).smul_const a).const_add y)

theorem chain (h : TwiceAt f (arc x y a t-z)) :
    HasDerivAt (value f x y a z) (velocity f x y a z t) t ∧
    HasDerivAt (velocity f x y a z) (curveSecond f x y a z t) t := by
  have ha := (arc_derivative x y a t).sub_const z
  have hv := h.second.hasFDerivAt.comp_hasDerivAt t ha
  refine ⟨h.first.hasFDerivAt.comp_hasDerivAt t ha,?_⟩
  simpa only [second,velocity,curveSecond,Function.comp_def,add_comm] using!
    hv.clm_apply (speed_derivative y a t)

theorem smooth_second (h : ContDiff ℝ ∞ f) (x y a z : Plane) :
    Continuous (curveSecond f x y a z) := by
  have hc (u : Plane) := arrival_derivatives
    ((h.contDiffAt (x := u)).of_le (by
      have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
      exact hl 2))
  have h₁ : Continuous (fderiv ℝ f) :=
    continuous_iff_continuousAt.mpr (fun u => (hc u).1.2.continuousAt)
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    continuous_iff_continuousAt.mpr (fun u => (hc u).2)
  have h₃ : Continuous (fun s => arc x y a s-z) := by unfold arc; fun_prop
  have h₄ : Continuous (speedAlong y a) := by unfold speedAlong; fun_prop
  exact (((h₂.comp h₃).clm_apply h₄).clm_apply h₄).add
    ((h₁.comp h₃).clm_apply continuous_const)

theorem smooth_midpoint {c : ℝ} (h : ContDiff ℝ ∞ f)
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), midpointTest (value f x y a 0) c t) :
    c ≤ second f x y a := by
  have h₂ (u : Plane) := arrival_derivatives
    ((h.contDiffAt (x := u)).of_le (by
      have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
      exact hl 2))
  have hf (u : Plane) : TwiceAt f u :=
    ⟨Eventually.of_forall (fun v => (h₂ v).1.1),(h₂ u).1.2⟩
  have hc (s : ℝ) := chain (x := x) (y := y) (a := a) (z := 0) (t := s) (hf _)
  have hn := midpoint_recover (fun s => (hc s).1) (fun s => (hc s).2)
    (smooth_second h x y a 0).continuousAt ht
  simpa only [curveSecond,arc,speedAlong,zero_smul,add_zero,sub_zero,
    zero_pow (by decide : 2 ≠ 0),zero_div] using! hn

#print axioms second_metric
#print axioms arc_derivative
#print axioms speed_derivative
#print axioms chain
#print axioms smooth_second
#print axioms smooth_midpoint

end Helmholtz.Concentration.Shortening.Rounding.Mollify
end
