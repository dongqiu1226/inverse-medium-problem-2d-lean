import Rounding

/-!
Appendix A. A rounded maximum of two local functions. All derivatives
are the actual Fréchet derivatives on the plane. Convexity is for the
conformal metric m dx². An exterior additive constant has no effect.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration
namespace Helmholtz.Concentration.Shortening.Rounding

abbrev Fn := Plane → ℝ
abbrev Covector := Plane →L[ℝ] ℝ

structure TwiceAt (f : Fn) (x : Plane) : Prop where
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y
  second : DifferentiableAt ℝ (fderiv ℝ f) x

variable {f g m : Fn} {ε δ : ℝ} {x : Plane}

theorem TwiceAt.first (h : TwiceAt f x) : DifferentiableAt ℝ f x :=
  h.near.self_of_nhds

theorem derivative_neighborhood (he : f =ᶠ[𝓝 x] g) :
    fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  exact Filter.EventuallyEq.fderiv_eq hy

theorem TwiceAt.transfer (h : TwiceAt f x) (he : g =ᶠ[𝓝 x] f) : TwiceAt g x := by
  constructor
  · filter_upwards [h.near,eventually_eventually_nhds.mpr he] with y hy he'
    exact hy.congr_of_eventuallyEq he'
  · exact h.second.congr_of_eventuallyEq (derivative_neighborhood he)

theorem metric_transfer (m : Fn) (he : f =ᶠ[𝓝 x] g) (y : Plane) :
    metricHessian m f x y = metricHessian m g x y := by
  rw [metricHessian,metricHessian,(derivative_neighborhood he).fderiv_eq,he.fderiv_eq]

def offset (f : Fn) (c : ℝ) (x : Plane) := f x + c

theorem offset_derivative (h : TwiceAt f x) (c : ℝ) :
    fderiv ℝ (offset f c) =ᶠ[𝓝 x] fderiv ℝ f := by
  filter_upwards [h.near] with y hy
  exact (hy.hasFDerivAt.add_const c).fderiv

theorem offset_metric (m : Fn) (h : TwiceAt f x) (c : ℝ) (y : Plane) :
    metricHessian m (offset f c) x y = metricHessian m f x y := by
  rw [metricHessian,metricHessian,(offset_derivative h c).fderiv_eq,
    (offset_derivative h c).self_of_nhds]

theorem TwiceAt.offset (h : TwiceAt f x) (c : ℝ) : TwiceAt (Rounding.offset f c) x := by
  constructor
  · exact h.near.mono fun y hy => hy.add_const c
  · exact h.second.congr_of_eventuallyEq (offset_derivative h c)

def blend (ε : ℝ) (f g : Fn) (x : Plane) := g x + cap ε (f x - g x)

def grad (ε : ℝ) (f g : Fn) (x : Plane) : Covector :=
  fderiv ℝ g x + slopeAt ε (f x-g x) • (fderiv ℝ f x - fderiv ℝ g x)

theorem blend_diff (he : 0 < ε) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (blend ε f g) x :=
  by
    have ha := (cap_deriv he (f x-g x)).differentiableAt.comp x (hf.sub hg)
    exact hg.add ha

theorem blend_first (he : 0 < ε) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : fderiv ℝ (blend ε f g) x = grad ε f g x := by
  ext y
  have hs := (line_at _ hf y).sub (line_at _ hg y)
  have hc := (cap_deriv he (f (x+(0:ℝ) • y)-g (x+(0:ℝ) • y))).comp 0 hs
  have hd := (line_at _ (blend_diff he hf hg) y).unique ((line_at _ hg y).add hc)
  simpa only [zero_smul,add_zero,grad,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul] using hd

theorem blend_grad_near (he : 0 < ε) (hf : TwiceAt f x) (hg : TwiceAt g x) :
    fderiv ℝ (blend ε f g) =ᶠ[𝓝 x] grad ε f g := by
  filter_upwards [hf.near,hg.near] with y hy hz
  exact blend_first he hy hz

theorem grad_diff (ε : ℝ) (hf : TwiceAt f x) (hg : TwiceAt g x) :
    DifferentiableAt ℝ (grad ε f g) x := by
  have hs := (slope_deriv ε (f x-g x)).differentiableAt.comp x (hf.first.sub hg.first)
  exact hg.second.add (hs.smul (hf.second.sub hg.second))

theorem TwiceAt.blend (he : 0 < ε) (hf : TwiceAt f x) (hg : TwiceAt g x) :
    TwiceAt (Rounding.blend ε f g) x := by
  constructor
  · filter_upwards [hf.near,hg.near] with y hy hz
    exact blend_diff he hy hz
  · exact (grad_diff ε hf hg).congr_of_eventuallyEq (blend_grad_near he hf hg)

theorem blend_second (he : 0 < ε) (hf : TwiceAt f x) (hg : TwiceAt g x) (y : Plane) :
    fderiv ℝ (fderiv ℝ (blend ε f g)) x y y =
      fderiv ℝ (fderiv ℝ g) x y y +
      slopeAt ε (f x-g x) * (fderiv ℝ (fderiv ℝ f) x y y -
        fderiv ℝ (fderiv ℝ g) x y y) +
      secondAt ε (f x-g x)*(fderiv ℝ f x y - fderiv ℝ g x y)^2 := by
  rw [(blend_grad_near he hf hg).fderiv_eq]
  let ev := ContinuousLinearMap.apply ℝ ℝ y
  have du := ev.hasFDerivAt.comp_hasDerivAt 0 (line_at _ (grad_diff ε hf hg) y)
  have df := ev.hasFDerivAt.comp_hasDerivAt 0 (line_at _ hf.second y)
  have dg := ev.hasFDerivAt.comp_hasDerivAt 0 (line_at _ hg.second y)
  have hh := (line_at _ hf.first y).sub (line_at _ hg.first y)
  have hs := (slope_deriv ε (f (x+(0:ℝ) • y)-g (x+(0:ℝ) • y))).comp 0 hh
  have hh' := dg.add (hs.mul (df.sub dg))
  have heq : HasDerivAt (fun t : ℝ => ev (grad ε f g (x+t • y)))
      (fderiv ℝ (fderiv ℝ g) x y y +
        slopeAt ε (f x-g x) * (fderiv ℝ (fderiv ℝ f) x y y -
          fderiv ℝ (fderiv ℝ g) x y y) +
        secondAt ε (f x-g x)*(fderiv ℝ f x y - fderiv ℝ g x y)^2) 0 := by
    convert! hh' using 1 <;> simp [ev,grad,Function.comp_def] <;> ring
  exact du.unique heq

theorem blend_formula (m : Fn) (he : 0 < ε) (hf : TwiceAt f x) (hg : TwiceAt g x) (y : Plane) :
    metricHessian m (blend ε f g) x y =
      slopeAt ε (f x-g x) * metricHessian m f x y +
      (1-slopeAt ε (f x-g x)) * metricHessian m g x y +
      secondAt ε (f x-g x)*(fderiv ℝ f x y - fderiv ℝ g x y)^2 := by
  rw [metricHessian,blend_second he hf hg,blend_first he hf.first hg.first]
  simp only [grad,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,metricHessian]
  ring

def Positive (m f : Fn) (δ : ℝ) (x : Plane) : Prop :=
  TwiceAt f x ∧ ∀ y : Plane, δ*‖y‖^2 ≤ metricHessian m f x y

theorem Positive.transfer (h : Positive m f δ x) (he : g =ᶠ[𝓝 x] f) :
    Positive m g δ x :=
  ⟨h.1.transfer he,fun y => (h.2 y).trans_eq (metric_transfer m he y).symm⟩

theorem Positive.offset (h : Positive m f δ x) (c : ℝ) :
    Positive m (Rounding.offset f c) δ x :=
  ⟨h.1.offset c,fun y => (h.2 y).trans_eq (offset_metric m h.1 c y).symm⟩

theorem Positive.lower {a : ℝ} (h : Positive m f δ x) (ha : a ≤ δ) :
    Positive m f a x :=
  ⟨h.1,fun y => (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (h.2 y)⟩

theorem Positive.blend (he : 0 < ε) (hf : Positive m f δ x) (hg : Positive m g δ x) :
    Positive m (Rounding.blend ε f g) δ x := by
  refine ⟨hf.1.blend he hg.1,?_⟩
  intro y
  rw [blend_formula m he hf.1 hg.1]
  have hs : 0 ≤ slopeAt ε (f x-g x) ∧ slopeAt ε (f x-g x) ≤ 1 :=
    fraction_bounds _
  have h₁ := mul_le_mul_of_nonneg_left (hf.2 y) hs.1
  have h₂ := mul_le_mul_of_nonneg_left (hg.2 y) (sub_nonneg.mpr hs.2)
  have h₃ := mul_nonneg (second_nonneg he (f x-g x))
    (sq_nonneg (fderiv ℝ f x y - fderiv ℝ g x y))
  linarith

#print axioms TwiceAt.first
#print axioms derivative_neighborhood
#print axioms TwiceAt.transfer
#print axioms metric_transfer
#print axioms offset_derivative
#print axioms offset_metric
#print axioms TwiceAt.offset
#print axioms blend_diff
#print axioms blend_first
#print axioms blend_grad_near
#print axioms grad_diff
#print axioms TwiceAt.blend
#print axioms blend_second
#print axioms blend_formula
#print axioms Positive.transfer
#print axioms Positive.offset
#print axioms Positive.lower
#print axioms Positive.blend

end Helmholtz.Concentration.Shortening.Rounding
end
