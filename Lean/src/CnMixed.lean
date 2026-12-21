import CnAngle

/-!
Appendix A. The partial-derivative notation in the curvature chart
is the restriction of the genuine Fréchet derivative. The mixed
identity follows from Schwarz symmetry in open coordinates.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

abbrev Axes := ℝ × ℝ
def smoothNear (f : Scalar) (z : Axes) :=
  ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (unpair f) w

variable {f g : Scalar} {z : Axes} {t u : ℝ}

theorem smoothNear.here (h : smoothNear f z) : ContDiffAt ℝ ∞ (unpair f) z :=
  Filter.Eventually.self_of_nhds h

theorem smoothNear.once (h : smoothNear f (t,u)) : C1At f t u :=
  h.here.differentiableAt (by norm_num)

theorem coordinate_T (h : C1At f t u) :
    T f t u = fderiv ℝ (unpair f) (t,u) (1,0) := by
  have hd := (show DifferentiableAt ℝ (unpair f) (t,u) from h).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))
  exact h.first.unique hd

theorem coordinate_U (h : C1At f t u) :
    U f t u = fderiv ℝ (unpair f) (t,u) (0,1) :=
  h.second.unique ((show DifferentiableAt ℝ (unpair f) (t,u) from h).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u)))

theorem smoothNear.T_formula (h : smoothNear f z) :
    unpair (T f) =ᶠ[𝓝 z] fun w => fderiv ℝ (unpair f) w (1,0) := by
  filter_upwards [show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (unpair f) w from h] with w hw
  exact coordinate_T (t := w.1) (u := w.2) (f := f) (hw.differentiableAt (by norm_num))

theorem smoothNear.U_formula (h : smoothNear f z) :
    unpair (U f) =ᶠ[𝓝 z] fun w => fderiv ℝ (unpair f) w (0,1) := by
  filter_upwards [show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (unpair f) w from h] with w hw
  exact coordinate_U (t := w.1) (u := w.2) (f := f) (hw.differentiableAt (by norm_num))

private theorem finite_order_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

theorem smoothNear.grad (h : smoothNear f z) :
    ContDiffAt ℝ 1 (fderiv ℝ (unpair f)) z :=
  h.here.fderiv_right (finite_order_le 2)

theorem second_eval (h : smoothNear f z) (a b : Axes) :
    fderiv ℝ (fun w => fderiv ℝ (unpair f) w a) z b =
      fderiv ℝ (fderiv ℝ (unpair f)) z b a := by
  let L := ContinuousLinearMap.apply ℝ ℝ a
  have hd := L.hasFDerivAt.comp z (h.grad.differentiableAt one_ne_zero).hasFDerivAt
  exact congrArg (fun A : Axes →L[ℝ] ℝ => A b) hd.fderiv

theorem smoothNear.twice (h : smoothNear f (t,u)) : Twice f t u := by
  have hg : C1At (T f) t u :=
    ((h.grad.differentiableAt one_ne_zero).clm_apply (differentiableAt_const ((1,0) : Axes))).congr_of_eventuallyEq
      h.T_formula
  have hh : C1At (U f) t u :=
    ((h.grad.differentiableAt one_ne_zero).clm_apply (differentiableAt_const ((0,1) : Axes))).congr_of_eventuallyEq
      h.U_formula
  refine ⟨h.once,hg,hh,?_⟩
  rw [coordinate_U hg,coordinate_T hh,h.T_formula.fderiv_eq,h.U_formula.fderiv_eq,
    second_eval h,second_eval h]
  exact h.here.isSymmSndFDerivAt (by norm_num; exact finite_order_le 2) _ _

theorem smoothNear.near (h : smoothNear f z) : ∀ᶠ w in 𝓝 z, smoothNear f w :=
  eventually_eventually_nhds.mpr h

theorem smoothNear.transfer (h : smoothNear f z) (he : unpair g =ᶠ[𝓝 z] unpair f) :
    smoothNear g z := by
  unfold smoothNear at *
  filter_upwards [h,eventually_eventually_nhds.mpr he] with x hx he'
  exact hx.congr_of_eventuallyEq he'

theorem smoothNear.second_cont (h : smoothNear f (t,u)) :
    ContinuousAt (fun s => U (U f) t s) u := by
  let v : Axes := (0,1)
  have hd : ContinuousAt (fderiv ℝ (fderiv ℝ (unpair f))) (t,u) := by
    have he : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (unpair f))) (t,u) :=
      h.grad.fderiv_right (by norm_num)
    exact he.continuousAt
  have he : ContinuousAt (fun s => (t,s)) u := continuousAt_const.prodMk continuousAt_id
  have hc : ContinuousAt (fun s => fderiv ℝ (fderiv ℝ (unpair f)) (t,s) v v) u :=
    ((hd.comp he).clm_apply continuousAt_const).clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.eventually h.near] with s hs
  change smoothNear f (t,s) at hs
  rw [coordinate_U hs.twice.second,hs.U_formula.fderiv_eq,second_eval hs]

#print axioms smoothNear.here
#print axioms smoothNear.once
#print axioms coordinate_T
#print axioms coordinate_U
#print axioms smoothNear.T_formula
#print axioms smoothNear.U_formula
#print axioms smoothNear.grad
#print axioms second_eval
#print axioms smoothNear.twice
#print axioms smoothNear.near
#print axioms smoothNear.transfer
#print axioms smoothNear.second_cont

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
