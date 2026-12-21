import CoTransportMollifier

/-!
Class A, Lemma 5.2, source/main.tex 1516–1525.
Prove the full convolution-calculus premise in the WKB interface. Scale
the argument of b so that the kernel remains the original compact weight.
Only a local bound for Db on a compact image is needed.
-/
noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

namespace WFB1
variable {w b : ScalarField} {ε : ℝ}

theorem weight_integrable (hw : Continuous w) (hs : HasCompactSupport w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Continuous f) :
    Integrable (fun z ↦ w z • f z) volume :=
  (hw.smul hf).integrable_of_hasCompactSupport (hs.smul_right (f':=f))

theorem blend_right (hw : Continuous w) (hs : HasCompactSupport w)
    (hb : ContDiff ℝ 1 b) (ε : ℝ) (x v : Plane) :
    fderiv ℝ (blend w b ε) x v = average w (fun z ↦ fderiv ℝ b (x-ε • z) v) := by
  let F := fun y z : Plane ↦ w z • b (y-ε • z)
  let G := fun y z : Plane ↦ w z • fderiv ℝ b (y-ε • z)
  have hf := hb.continuous_fderiv one_ne_zero
  have hi (y : Plane) : Integrable (F y) volume :=
    weight_integrable hw hs (hb.continuous.comp (by fun_prop :
      Continuous (fun z : Plane ↦ y-ε • z)))
  have hj : Integrable (G x) volume :=
    weight_integrable hw hs (hf.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z)))
  let T := fun p : Plane × Plane ↦ fderiv ℝ b (p.1-ε • p.2)
  have ht : Continuous T := hf.comp (by fun_prop :
    Continuous (fun p : Plane × Plane ↦ p.1-ε • p.2))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hs.isCompact).exists_bound_of_continuousOn
    ht.continuousOn
  have hd : HasFDerivAt (blend w b ε) (∫ z, G x z) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=F) (F':=G) (bound:=fun z ↦ ‖w z‖ * C) (closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y ↦ (hi y).aestronglyMeasurable)
      (hi x) hj.aestronglyMeasurable ?_
      ((hw.integrable_of_hasCompactSupport hs).norm.mul_const C) ?_
    · refine Eventually.of_forall fun z y hy ↦ ?_
      by_cases hz : w z = 0
      · simp [G,hz]
      rw [show G y z = w z • T (y,z) from rfl,norm_smul]
      exact mul_le_mul_of_nonneg_left (hC (y,z) ⟨hy,subset_closure hz⟩) (norm_nonneg _)
    · refine Eventually.of_forall fun z y _ ↦ ?_
      have h : HasFDerivAt (fun p ↦ b (p-ε • z)) (fderiv ℝ b (y-ε • z)) y := by
        simpa [Function.comp_def] using
          ((hb.differentiable one_ne_zero (y-ε • z)).hasFDerivAt.comp y
            ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const (ε • z)))
      exact h.const_smul (w z)
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hj]
  rfl

abbrev mulL := ContinuousLinearMap.mul ℝ ℝ

theorem blend_eq (w b : ScalarField) (he : 0 < ε) :
    blend w b ε = convolution w (fun y ↦ b (ε • y)) mulL volume ∘
      (ε⁻¹ • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) := by
  funext x
  change (∫ z : Plane, w z * b (x-ε • z)) = ∫ z : Plane, w z * b (ε • (ε⁻¹ • x-z))
  simp_rw [smul_sub, smul_inv_smul₀ he.ne']

theorem blend_smooth (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    (hb : Continuous b) (he : 0 < ε) : ContDiff ℝ ∞ (blend w b ε) := by
  rw [blend_eq w b he]
  have hc := hb.comp (by fun_prop : Continuous (fun y : Plane ↦ ε • y))
  exact (hs.contDiff_convolution_left mulL hw hc.locallyIntegrable).comp
    (ε⁻¹ • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane).contDiff

theorem blend_left (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    (hb : Continuous b) (he : 0 < ε) (x u : Plane) :
    fderiv ℝ (blend w b ε) x u =
      ε⁻¹ * ∫ z : Plane, fderiv ℝ w z u * b (x-ε • z) := by
  let A := (ε⁻¹ • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane)
  let g := fun y : Plane ↦ b (ε • y)
  have hc : Continuous g := hb.comp (by fun_prop : Continuous (fun y : Plane ↦ ε • y))
  have hd := hs.hasFDerivAt_convolution_left (μ:=volume) mulL (hw.of_le (by simp))
    hc.locallyIntegrable (A x)
  have hi := (hs.fderiv ℝ).convolutionExists_left (μ:=volume) (mulL.precompL Plane)
    (hw.continuous_fderiv (by simp)) hc.locallyIntegrable (A x)
  rw [blend_eq w b he,(hd.comp x A.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  change convolution (fderiv ℝ w) g (mulL.precompL Plane) volume (A x) (ε⁻¹ • u) = _
  rw [map_smul, smul_eq_mul, convolution_def, ContinuousLinearMap.integral_apply hi]
  change ε⁻¹ * (∫ z : Plane, fderiv ℝ w z u * b (ε • (ε⁻¹ • x-z))) = _
  simp_rw [smul_sub, smul_inv_smul₀ he.ne']

theorem blend_sub (hw : Continuous w) (hs : HasCompactSupport w)
    (hb : Continuous b) (ε c : ℝ) :
    blend w (fun z ↦ b z-c) ε = fun x ↦ blend w b ε x - average w (fun _ ↦ c) := by
  funext x
  unfold blend Virial.average
  simp_rw [smul_sub]
  exact integral_sub
    (weight_integrable hw hs (hb.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z))))
    (weight_integrable hw hs continuous_const)

theorem convolution_rules : ConvolutionRules := by
  intro w b hw hs hb ε he
  have h := blend_smooth hw hs hb.continuous he
  refine ⟨h,fun x v ↦ ⟨blend_right hw.continuous hs hb ε x v,?_⟩⟩
  intro u
  let g := fun z ↦ fderiv ℝ b z v
  have hg : Continuous g := (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : blend w g ε = fun y ↦ fderiv ℝ (blend w b ε) y v :=
    funext fun y ↦ (blend_right hw.continuous hs hb ε y v).symm
  have hD := (h.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have hd := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).sub_const
    (average w (fun _ ↦ g x))
  have hu := blend_left hw hs (hg.sub continuous_const) he x u (b:=fun z ↦ g z-g x)
  rw [blend_sub hw.continuous hs hg,hg',hd.fderiv] at hu
  simpa [g] using hu

#print axioms weight_integrable
#print axioms blend_right
#print axioms blend_eq
#print axioms blend_smooth
#print axioms blend_left
#print axioms blend_sub
#print axioms convolution_rules
end WFB1
end Helmholtz.Paper.WKB
end
