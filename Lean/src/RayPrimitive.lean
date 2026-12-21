import EndpointSegment
import TravelBounds

/- Lemma 5.9. Class C. A transport primitive on the actual disk.
A segment of length two starts outside the support for every unit
direction. The derivative estimate is independent of the direction. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart
open BTwo Metric

def halfRay (f : Plane → ℝ) (e z : Plane) :=
  ∫ t in (-2:ℝ)..0, (1/2:ℝ) * f (z + t • e)

def rayForm (f : Plane → ℝ) (e z : Plane) (t : ℝ) : Plane →L[ℝ] ℝ :=
  (1/2:ℝ) • fderiv ℝ f (z+t • e)

theorem rayForm_bound {f : Plane → ℝ} {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (e z : Plane) (t : ℝ) : ‖rayForm f e z t‖ ≤ B/2 := by
  rw [rayForm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [hB (z+t • e)]

theorem rayForm_cont {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (e : Plane) :
    Continuous (fun z : Plane × ℝ => rayForm f e z.1 z.2) := by
  have h := hf.continuous_fderiv one_ne_zero
  unfold rayForm
  fun_prop

theorem halfRay_deriv {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (e z : Plane) :
    HasFDerivAt (halfRay f e) (∫ t in (-2:ℝ)..0, rayForm f e z t) z := by
  let I := Ioc (-2:ℝ) 0
  let μ := (volume : Measure ℝ).restrict I
  let F := fun y : Plane => fun t : ℝ => (1/2:ℝ) * f (y + t • e)
  have hF (y : Plane) : Continuous (F y) := by
    have := hf.continuous
    unfold F
    fun_prop
  have hi : Integrable (F z) μ := ((hF z).intervalIntegrable (-2) 0).1
  have hg : Continuous (rayForm f e z) :=
    (rayForm_cont hf e).comp (continuous_const.prodMk continuous_id)
  have hconst : Integrable (fun _ : ℝ => B/2) μ :=
    (show IntervalIntegrable (fun _ : ℝ => B/2) volume (-2) 0 from intervalIntegrable_const).1
  have hd (t : ℝ) (y : Plane) : HasFDerivAt (fun x => F x t) (rayForm f e y t) y := by
    have hk := (((hf.differentiable one_ne_zero) (y+t • e)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • e))).const_mul (1/2:ℝ)
    simpa [F,rayForm,Function.comp_def] using hk
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := rayForm f e) (x₀ := z) (s := univ)
    (bound := fun _ => B/2) (μ := μ) univ_mem
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) hi hg.aestronglyMeasurable
    (Eventually.of_forall fun t y _ => rayForm_bound hB e y t) hconst
    (Eventually.of_forall fun t y _ => hd t y)
  change HasFDerivAt (fun y => halfRay f e y) _ _
  simp only [halfRay,intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 0),
    μ,I,F] at h ⊢
  exact h

theorem halfRay_regular {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (e : Plane) :
    regular (halfRay f e) := by
  refine ⟨fun z _ => (halfRay_deriv hf hB e z).differentiableAt,?_⟩
  have he : fderiv ℝ (halfRay f e) =
      fun z => ∫ t in Ioc (-2:ℝ) 0, rayForm f e z t := by
    funext z
    rw [(halfRay_deriv hf hB e z).fderiv,intervalIntegral.integral_of_le (by norm_num)]
  rw [he]
  apply Continuous.continuousOn
  have hg (z : Plane) : Continuous (rayForm f e z) :=
    (rayForm_cont hf e).comp (continuous_const.prodMk continuous_id)
  have hd (t : ℝ) : Continuous (fun z : Plane => rayForm f e z t) :=
    (rayForm_cont hf e).comp (continuous_id.prodMk continuous_const)
  exact continuous_of_dominated (bound := fun _ : ℝ => B/2)
    (fun z => (hg z).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun t => rayForm_bound hB e z t)
    (show IntervalIntegrable (fun _ : ℝ => B/2) volume (-2) 0 from intervalIntegrable_const).1
    (Eventually.of_forall hd)

theorem halfRay_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (e z : Plane) :
    ‖fderiv ℝ (halfRay f e) z‖ ≤ B := by
  rw [(halfRay_deriv hf hB e z).fderiv]
  calc
    _ ≤ B/2 * |(0:ℝ) - (-2)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      exact fun t _ => rayForm_bound hB e z t
    _ = B := by norm_num <;> ring

theorem ray_start_zero {f : Plane → ℝ} (hs : tsupport f ⊆ K) {e z : Plane}
    (he : ‖e‖ = 1) (hz : z ∈ K) : f (z + (-2:ℝ) • e) = 0 := by
  by_contra hn
  have hx := hs (subset_closure (show z + (-2:ℝ) • e ∈ Function.support f from hn))
  change z ∈ closedBall (0:Plane) (1/3) at hz
  change z + (-2:ℝ) • e ∈ closedBall (0:Plane) (1/3) at hx
  rw [mem_closedBall,dist_zero_right] at hx hz
  have h := norm_sub_le (z + (-2:ℝ) • e) z
  rw [add_sub_cancel_left,norm_smul,he,Real.norm_eq_abs] at h
  norm_num at h hx
  linarith

theorem halfRay_transport {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hs : tsupport f ⊆ K)
    {e z : Plane} (he : ‖e‖ = 1) (hz : z ∈ K) :
    2 * fderiv ℝ (halfRay f e) z e = f z := by
  have hg : Continuous (rayForm f e z) :=
    (rayForm_cont hf e).comp (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) : HasDerivAt (fun u : ℝ => (1/2:ℝ) * f (z+u • e))
      (rayForm f e z t e) t := by
    have hl : HasDerivAt (fun u : ℝ => z + u • e) e t := by
      simpa using (((hasDerivAt_id' t).smul_const e).const_add z)
    have h := (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hl).const_mul (1/2:ℝ)
    simpa [rayForm,Function.comp_def] using h
  have hv : Continuous (fun t => rayForm f e z t e) := hg.clm_apply continuous_const
  have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-2:ℝ)) (b := 0)
    (f := fun u : ℝ => (1/2:ℝ) * f (z+u • e)) (fun t _ => hi t) (hv.intervalIntegrable _ _)
  have heq : (∫ t in (-2:ℝ)..0, rayForm f e z t) e =
      ∫ t in (-2:ℝ)..0, rayForm f e z t e := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 0),
      intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 0)]
    exact ContinuousLinearMap.integral_apply ((hg.intervalIntegrable (-2) 0).1) e
  rw [(halfRay_deriv hf hB e z).fderiv,heq,hder,ray_start_zero hs he hz,zero_smul,add_zero]
  ring

theorem halfRay_segment {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hs : tsupport f ⊆ K)
    {e z w : Plane} (he : ‖e‖ = 1) (hv : ‖w-z‖ • e = w-z) (hz : z ∈ K) (hw : w ∈ K) :
    halfRay f e w - halfRay f e z = (‖w-z‖/2) * ∫ t in (0:ℝ)..1, f (chord z w t) := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => halfRay f e (chord z w u))
        (‖w-z‖/2 * f (chord z w t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hx : chord z w t ∈ K :=
      (convex_closedBall (0:Plane) (1/3)).add_smul_sub_mem hz hw ht
    have hline : HasDerivAt (chord z w) (w-z) t := by
      have D := (((hasDerivAt_id' t).smul_const (w-z)).const_add z)
      rw [one_smul] at D
      exact D
    have ha := (halfRay_deriv hf hB e (chord z w t)).comp_hasDerivAt t hline
    have hval : (∫ u in (-2:ℝ)..0, rayForm f e (chord z w t) u) (w-z) =
        ‖w-z‖/2 * f (chord z w t) := by
      rw [← (halfRay_deriv hf hB e (chord z w t)).fderiv]
      calc
        _ = fderiv ℝ (halfRay f e) (chord z w t) (‖w-z‖ • e) := by rw [hv]
        _ = _ := by
          rw [map_smul,smul_eq_mul,← halfRay_transport hf hB hs he hx]
          ring
    rw [hval] at ha
    exact ha
  have hg : Continuous (fun t => ‖w-z‖/2 * f (chord z w t)) := by
    have := hf.continuous
    unfold chord
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [chord] using h.symm

theorem halfRay_gradient {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (e z : Plane) :
    ‖grad (halfRay f e) z‖^2 ≤ 2*B^2 := by
  have hp (i : Fin 2) : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    fin_cases i <;> norm_num [basisVec]
  have h (i : Fin 2) : (fderiv ℝ (halfRay f e) z (basisVec i))^2 ≤ B^2 := by
    have hu := (fderiv ℝ (halfRay f e) z).le_opNorm (basisVec i)
    rw [hp,mul_one,Real.norm_eq_abs] at hu
    have hq := pow_le_pow_left₀ (abs_nonneg _) (hu.trans (halfRay_bound hf hB e z)) 2
    rwa [sq_abs] at hq
  rw [plane_norm_square]
  change (fderiv ℝ (halfRay f e) z (basisVec 0))^2 +
    (fderiv ℝ (halfRay f e) z (basisVec 1))^2 ≤ 2*B^2
  linarith [h 0,h 1]

#print axioms rayForm_bound
#print axioms rayForm_cont
#print axioms halfRay_deriv
#print axioms halfRay_regular
#print axioms halfRay_bound
#print axioms ray_start_zero
#print axioms halfRay_transport
#print axioms halfRay_segment
#print axioms halfRay_gradient
end Helmholtz.Concentration.Lines.Endpoint
end
