import HourBOptics
import HourEReverse
import P1S5CylinderBounds

/-! Incoming coordinates in the ray recovery step.  Push the cosine
measure to the ordered pair of endpoints, use its bounded density on
the whole endpoint square, and realize a *linear* L² pullback. The
extension to arbitrary functions is never evaluated off continuous
data. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.ContinuousBand (box_eq)
open Helmholtz.Optimality.AngularParity.Disk.Wide (endpointE_eq)
open MeasureTheory Set Filter
open scoped Real
set_option maxHeartbeats 1800000

abbrev EndsE := ℝ × ℝ

structure EndpointE (s : Survey) (A : ℝ) where
  pt : EndsE → EndsE
  jac : EndsE → ℝ
  pt_meas : Measurable pt
  jac_meas : Measurable jac
  range : ∀ᵐ q ∂incomingMeasure s.b,
    pt q ∈ Icc 0 (period s.b) ×ˢ Icc 0 (period s.b)
  size : ∀ z, 0 ≤ jac z ∧ jac z ≤ A^2
  law : ∀ f : EndsE → ℝ, Continuous f →
    (∫ q, f (pt q) ∂incomingMeasure s.b) = ∫ z, jac z*f z ∂boundaryMeasure s.b

variable {s : Survey} {A : ℝ} {S : Set Medium} {a b : Medium}

theorem survey_periodE (s : Survey) : 0 < period s.b := by
  have h := zero_lt_one.trans (s.hd.trans s.hb)
  unfold period
  positivity

def endpointsE : Submodule ℝ Phase where
  carrier := {w | Joint w}
  zero_mem' := (continuous_const : Continuous (fun _ : EndsE => (0:ℝ)))
  add_mem' := by
    intro w v hw hv
    exact (show Joint w from hw).add (show Joint v from hv)
  smul_mem' := by
    intro c w hw
    exact (continuous_const (y:=c)).smul (show Joint w from hw)

theorem EndpointE.mem (e : EndpointE s A) (w : endpointsE) :
    MemLp (Function.uncurry w.val ∘ e.pt) 2 (incomingMeasure s.b) := by
  let : IsFiniteMeasure (incomingMeasure s.b) := finite_incoming s.b
  have hc : Continuous (Function.uncurry w.val) := w.property
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=0) (b:=period s.b)).prod
    (isCompact_Icc (a:=0) (b:=period s.b))).exists_bound_of_continuousOn hc.continuousOn
  apply (memLp_const M).mono' (hc.measurable.comp e.pt_meas).aestronglyMeasurable
  filter_upwards [e.range] with q hq
  exact hM _ hq

def EndpointE.onContinuous (e : EndpointE s A) : endpointsE →ₗ[ℝ] InData s.b where
  toFun w := (e.mem w).toLp _
  map_add' := by
    intro w v
    apply Lp.ext
    filter_upwards [(e.mem (w+v)).coeFn_toLp, (e.mem w).coeFn_toLp, (e.mem v).coeFn_toLp,
      Lp.coeFn_add ((e.mem w).toLp _) ((e.mem v).toLp _)] with q h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃] <;> rfl
  map_smul' := by
    intro c w
    change (e.mem (c • w)).toLp _ = c • (e.mem w).toLp _
    apply Lp.ext
    filter_upwards [(e.mem (c • w)).coeFn_toLp,(e.mem w).coeFn_toLp,
      Lp.coeFn_smul c ((e.mem w).toLp _)] with q h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂] <;> rfl

def EndpointE.read (e : EndpointE s A) : Phase →ₗ[ℝ] InData s.b :=
  Classical.choose e.onContinuous.exists_extend

theorem EndpointE.values (e : EndpointE s A) {w : Phase} (hw : Joint w) :
    ∀ᵐ q ∂incomingMeasure s.b, e.read w q = w (e.pt q).1 (e.pt q).2 := by
  let u : endpointsE := ⟨w,hw⟩
  have h : e.read w = e.onContinuous u :=
    LinearMap.congr_fun (Classical.choose_spec e.onContinuous.exists_extend) u
  rw [h]
  exact (e.mem u).coeFn_toLp

theorem EndpointE.bound (e : EndpointE s A) (ha : 0 < A) (w : Phase) (hw : Joint w) :
    ‖e.read w‖ ≤ A*twoNorm (period s.b) w := by
  let f := Function.uncurry (sqP w)
  have hf : Continuous f := joint_sq hw
  have hL := (survey_periodE s).le
  obtain ⟨hi,he⟩ := box_eq (joint_sq hw) hL
  rw [endpointE_eq] at hi he
  have hh : Integrable (fun z => A^2*f z) (boundaryMeasure s.b) := hi.const_mul _
  have hu (z : EndsE) : e.jac z*f z ≤ A^2*f z :=
    mul_le_mul_of_nonneg_right (e.size z).2 (sq_nonneg _)
  have hj : Integrable (fun z => e.jac z*f z) (boundaryMeasure s.b) := by
    apply hh.mono_nonneg (e.jac_meas.mul hf.measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun z => mul_nonneg (e.size z).1 (sq_nonneg _)
    · exact Eventually.of_forall hu
  apply le_of_sq_le_sq _ (mul_nonneg ha.le (two_nonneg _ _))
  rw [mul_pow,two_sq hL hw]
  calc
    ‖e.read w‖^2 = ∫ q, f (e.pt q) ∂incomingMeasure s.b := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [e.values hw] with q hq
      rw [hq,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] <;> rfl
    _ = ∫ z, e.jac z*f z ∂boundaryMeasure s.b := e.law f hf
    _ ≤ ∫ z, A^2*f z ∂boundaryMeasure s.b := integral_mono hj hh hu
    _ = _ := by rw [integral_const_mul]; exact congrArg (A^2 * ·) he

def travelRowE (s : Survey) (a b : Medium) (q : EndsE) :=
  ∫ t in Icc 0 (actualExit s.b a q),
    let x := (actualFlow s.b a q t).1
    (a.n x - b.n x) / a.n x

theorem datumE (hs : s.Valid S) (ha : a ∈ S) (b : Medium) :
    ∀ᵐ q ∂incomingMeasure s.b, datum s a b q = travelRowE s a b q := by
  have h := hs.rays.2.2.1 a ha (contrast a b) (contrast_supported a b)
    (fun x => a.n x - b.n x) (a.cont.sub b.cont).measurable (Filter.EventuallyEq.symm (contrast_ae a b))
  filter_upwards [h] with q hq
  exact hq.2

theorem EndpointE.identify (e : EndpointE s A) (hs : s.Valid S) (ha : a ∈ S)
    {w : Phase} (hw : Joint w)
    (h : ∀ᵐ q ∂incomingMeasure s.b, travelRowE s a b q = w (e.pt q).1 (e.pt q).2) :
    datum s a b = e.read w := by
  apply Lp.ext
  filter_upwards [datumE hs ha b,h,e.values hw] with q h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃.symm

end Helmholtz.Simple.Upper
end
