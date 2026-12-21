import NextB2Chord

/-! Endpoint derivatives of compact parameter integrals. We first
differentiate the optical length in the metric parameter and then
take a primitive. This avoids a separate Schwarz theorem on the
grazing diagonal, where the individual travel times have a cusp. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Paper.WKB (horizontal vertical)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2800000

abbrev Point := EndsE × ℝ
def axis : PartE → EndsE
  | .value => 0
  | .left => (1,0)
  | .right => (0,1)

def shape {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Point → X) (j : PartE) (p : Point) :=
  match j with
  | .value => F p
  | .left => fderiv ℝ F p (axis .left,0)
  | .right => fderiv ℝ F p (axis .right,0)

def primitive (F : Point → ℝ) (u : ℝ) : Phase :=
  fun x y => timeRow u F (x,y)

def slice (F : Point → ℝ) (u : ℝ) : Phase :=
  fun x y => F ((x,y),u)

variable {F : Point → ℝ} {u : ℝ}

theorem smooth_first {G : EndsE → ℝ} (hg : ContDiff ℝ 1 G) :
    firstRegular (fun x y => G (x,y)) := by
  let v : Phase := fun x y => G (x,y)
  have ha (x y : ℝ) := horizontal (H:=v) (s:=x) (θ:=y)
    (hg.differentiable (by norm_num) (x,y))
  have hb (x y : ℝ) := vertical (H:=v) (s:=x) (θ:=y)
    (hg.differentiable (by norm_num) (x,y))
  refine ⟨hg.continuous,?_,?_,fun x y => (ha x y).differentiableAt,
    fun x y => (hb x y).differentiableAt⟩
  · have he : Function.uncurry (tangent v) = fun z => fderiv ℝ G z (1,0) :=
      funext fun z => (ha z.1 z.2).deriv
    change Continuous (Function.uncurry (tangent v))
    rw [he]
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he : Function.uncurry (second v) = fun z => fderiv ℝ G z (0,1) :=
    funext fun z => (hb z.1 z.2).deriv
  change Continuous (Function.uncurry (second v))
  rw [he]
  exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem slice_shape (hf : ContDiff ℝ 1 F) (j : PartE) (z : EndsE) (t : ℝ) :
    j.op (slice F t) z.1 z.2 = shape F j (z,t) := by
  have hd := (hf.differentiable (by norm_num) (z,t)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) z t)
  cases j
  · rfl
  · exact (horizontal (H:=slice F t) (s:=z.1) (θ:=z.2)
      hd.differentiableAt).deriv.trans (congrArg (fun g : EndsE →L[ℝ] ℝ => g (1,0)) hd.fderiv)
  exact (vertical (H:=slice F t) (s:=z.1) (θ:=z.2)
    hd.differentiableAt).deriv.trans (congrArg (fun g : EndsE →L[ℝ] ℝ => g (0,1)) hd.fderiv)

theorem shape_cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : Point → X} (hg : ContDiff ℝ 1 g) (j : PartE) : Continuous (shape g j) := by
  cases j
  · exact hg.continuous
  · exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem primitive_shape (hf : ContDiff ℝ 1 F) (j : PartE) (z : EndsE)
    (hu : 0 ≤ u) :
    j.op (primitive F u) z.1 z.2 = ∫ t in (0:ℝ)..u, shape F j (z,t) := by
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (fun t => endDeriv F (z,t)) (Icc 0 u) :=
    ((end_cont hf).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hd := time_derivative hf u z
  cases j
  · rfl
  · refine (horizontal (H:=primitive F u) (s:=z.1) (θ:=z.2) hd.differentiableAt).deriv.trans ?_
    change fderiv ℝ (timeRow u F) z (1,0) = _
    rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
    rfl
  refine (vertical (H:=primitive F u) (s:=z.1) (θ:=z.2) hd.differentiableAt).deriv.trans ?_
  change fderiv ℝ (timeRow u F) z (0,1) = _
  rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
  rfl

theorem primitive_derivative (hf : ContDiff ℝ 1 F) (hu : u ∈ Icc (0:ℝ) 1)
    (j : PartE) (x y : ℝ) :
    HasDerivWithinAt (fun t => j.op (primitive F t) x y)
      (j.op (slice F u) x y) (Icc 0 1) u := by
  have hc : Continuous (fun t => shape F j ((x,y),t)) :=
    (shape_cont hf j).comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [slice_shape hf j (x,y) u]
  exact hd.hasDerivWithinAt.congr (fun t ht => primitive_shape hf j (x,y) ht.1)
    (primitive_shape hf j (x,y) hu.1)

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
