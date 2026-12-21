import HourELine
import RayPrimitive
import OpticalPaths

/-! main.tex 2138–2140. Calibrate the infimum of lengths on the
physical disk directly. The potential has transport equation
2B Dp(e) = f and the excess of its squared gradient is quadratic.
This avoids a smooth choice of minimizing rays at the diagonal. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.Lines.Endpoint
open Helmholtz.Concentration.BTwo (flux traceFlux velocity curve_minorant chord_majorant
  segment_integrable)
open scoped Real ContDiff Topology
set_option maxHeartbeats 2200000

variable {B G u : ℝ} {f : Plane → ℝ} {p q e : Plane}

theorem potentialE_cont (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (e : Plane) :
    ContDiff ℝ 1 (halfRay f e) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun z => (halfRay_deriv hf hg e z).differentiableAt,?_⟩
  have he : fderiv ℝ (halfRay f e) =
      fun z => ∫ t in Ioc (-2:ℝ) 0, rayForm f e z t := by
    funext z
    rw [(halfRay_deriv hf hg e z).fderiv,intervalIntegral.integral_of_le (by norm_num)]
  rw [he]
  have h₁ (z : Plane) : Continuous (rayForm f e z) :=
    (rayForm_cont hf e).comp (continuous_const.prodMk continuous_id)
  have h₂ (t : ℝ) : Continuous (fun z : Plane => rayForm f e z t) :=
    (rayForm_cont hf e).comp (continuous_id.prodMk continuous_const)
  exact continuous_of_dominated (bound:=fun _ : ℝ => G/2)
    (fun z => (h₁ z).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun t => rayForm_bound hg e z t)
    (show IntervalIntegrable (fun _ : ℝ => G/2) volume (-2) 0 from intervalIntegrable_const).1
    (Eventually.of_forall h₂)

theorem potentialE_transport (hB : 1/2 < B) (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (hs : tsupport f ⊆ disk (1/2))
    (he : ‖e‖ = 1) {z : Plane} (hz : z ∈ disk B) :
    2 * fderiv ℝ (halfRay f (B • e)) z e = f z / B := by
  have hb : 0 < B := by linarith
  let v := B • e
  have hzero : f (z+(-2:ℝ) • v) = 0 := by
    by_contra hn
    have hx := hs (subset_closure (show z+(-2:ℝ) • v ∈ Function.support f from hn))
    rw [disk,mem_closedBall,dist_zero_right] at hx hz
    have hh := norm_sub_le (z+(-2:ℝ) • v) z
    rw [add_sub_cancel_left,norm_smul,show ‖v‖ = B by
      unfold v; rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hb],Real.norm_eq_abs] at hh
    rw [show |(-2:ℝ)| = 2 by norm_num] at hh
    linarith
  have h₁ : Continuous (rayForm f v z) :=
    (rayForm_cont hf v).comp (continuous_const.prodMk continuous_id)
  have h₂ (t : ℝ) : HasDerivAt (fun r : ℝ => (1/2:ℝ)*f (z+r • v))
      (rayForm f v z t v) t := by
    have hl : HasDerivAt (fun r : ℝ => z+r • v) v t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add z)
    have h := (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hl).const_mul
      (1/2:ℝ)
    simpa [rayForm,Function.comp_def] using h
  have h₃ : Continuous (fun t => rayForm f v z t v) := h₁.clm_apply continuous_const
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-2:ℝ)) (b:=0)
    (f:=fun r : ℝ => (1/2:ℝ)*f (z+r • v)) (fun t _ => h₂ t) (h₃.intervalIntegrable _ _)
  have hi : (∫ t in (-2:ℝ)..0, rayForm f v z t) v =
      ∫ t in (-2:ℝ)..0, rayForm f v z t v := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 0)]
    exact ContinuousLinearMap.integral_apply ((h₁.intervalIntegrable (-2) 0).1) v
  have ht : 2*fderiv ℝ (halfRay f v) z v = f z := by
    rw [(halfRay_deriv hf hg v z).fderiv,hi,hd,hzero,zero_smul,add_zero]
    ring
  change 2*fderiv ℝ (halfRay f v) z (B • e) = f z at ht
  rw [map_smul,smul_eq_mul] at ht
  rw [eq_div_iff hb.ne']
  linarith

theorem admissibleE_seg (hp : p ∈ disk B) (hq : q ∈ disk B) :
    Admissible B p q (segE p q) := by
  refine ⟨ContDiff.contDiffOn ?_,by simp [segE],by simp [segE],?_⟩
  · unfold segE
    fun_prop
  · intro t ht
    exact convex_closedBall _ _ hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem fluxE_integral {γ : Arc} (hγ : Admissible B p q γ)
    {P : Plane → ℝ} (hP : ContDiff ℝ 1 P) (e : Plane) (s : ℝ) :
    IntervalIntegrable (traceFlux P e s γ) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, traceFlux P e s γ t) =
      inner ℝ e (q-p) + s*(P q-P p) := by
  have hv : ContinuousOn (Helmholtz.Concentration.BTwo.velocity γ) seg :=
    hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hA := (hP.continuous_fderiv one_ne_zero).comp_continuousOn hγ.1.continuousOn
  have hi : IntervalIntegrable (traceFlux P e s γ) volume 0 1 :=
    segment_integrable (((innerSL ℝ e).continuous.comp_continuousOn hv).add
      (continuousOn_const.mul (hA.clm_apply hv)))
  refine ⟨hi,?_⟩
  let L := fun t => inner ℝ e (γ t)+s*P (γ t)
  have hc : ContinuousOn L seg :=
    ((innerSL ℝ e).continuous.comp_continuousOn hγ.1.continuousOn).add
      (continuousOn_const.mul (hP.continuous.comp_continuousOn hγ.1.continuousOn))
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt L (traceFlux P e s γ t) t := by
    have hv' : HasDerivAt γ (Helmholtz.Concentration.BTwo.velocity γ t) t :=
      (hγ.1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    exact ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hv').add
      ((((hP.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hv').const_mul s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  unfold L
  rw [hγ.2.1,hγ.2.2.1,inner_sub_right]
  ring

theorem unitE_direction (w : Plane) : ∃ e : Plane, ‖e‖ = 1 ∧ ‖w‖ • e = w := by
  by_cases hw : w = 0
  · exact ⟨Helmholtz.Concentration.direction 0,
      Helmholtz.Concentration.BTwo.direction_unit 0,by simp [hw]⟩
  have h := norm_pos_iff.mpr hw
  exact ⟨‖w‖⁻¹ • w,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    inv_mul_cancel₀ h.ne'],smul_inv_smul₀ h.ne' w⟩

def linE (p q : Plane) (f : Plane → ℝ) (u : ℝ) :=
  ‖q-p‖ + (u*‖q-p‖/2)*(∫ t in (0:ℝ)..1, f (segE p q t))

theorem fluxE_chord (hB : 1/2 < B) (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (hs : tsupport f ⊆ disk (1/2))
    (he : ‖e‖ = 1) (hv : ‖q-p‖ • e = q-p) (hp : p ∈ disk B) (hq : q ∈ disk B)
    (u : ℝ) :
    (∫ t in (0:ℝ)..1, traceFlux (halfRay f (B • e)) e (B*u) (segE p q) t) =
      linE p q f u := by
  have hb : 0 < B := by linarith
  have hi := (hf.continuous.comp (show Continuous (segE p q) by unfold segE; fun_prop))
    |>.intervalIntegrable (μ:=volume) 0 1
  have hc : IntervalIntegrable (fun _ : ℝ => ‖q-p‖) volume 0 1 := intervalIntegrable_const
  trans ∫ t in (0:ℝ)..1, ‖q-p‖ + (u*‖q-p‖/2)*f (segE p q t)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hv' : Helmholtz.Concentration.BTwo.velocity (segE p q) t = q-p :=
      (segE_diff p q t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hx := (admissibleE_seg hp hq).2.2.2 ht
    have ht' := potentialE_transport hB hf hg hs he hx
    have h₁ : inner ℝ e (q-p) = ‖q-p‖ := by
      calc
        _ = inner ℝ e (‖q-p‖ • e) := by rw [hv]
        _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring
    let D := fderiv ℝ (halfRay f (B • e)) (segE p q t)
    have h₂ : D (q-p) = ‖q-p‖*D e := by
      rw [← smul_eq_mul,← map_smul,hv]
    rw [traceFlux,flux,hv',h₁,h₂]
    rw [eq_div_iff hb.ne'] at ht'
    change 2*D e*B = _ at ht'
    linarith only [congrArg (fun r : ℝ => u*‖q-p‖*r) ht']
  · have hsum := intervalIntegral.integral_add hc (hi.const_mul (u*‖q-p‖/2))
    simp only [Function.comp_apply] at hsum
    rw [hsum,intervalIntegral.integral_const_mul]
    simp [linE]

end Helmholtz.P1S5Flow.Perturb
end
