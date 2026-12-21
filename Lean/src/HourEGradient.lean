import HourEIncoming
import HourEKernel

/-! main.tex 1997–2004. A minimizing optical segment has a
chord-arc constant from the upper bound on the index. A nearest point
to the center gives the desired integral uniformly, without a graph
partition or a loss at the seam. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.ContinuousBand (box_eq)
open Helmholtz.Optimality.AngularParity.Disk.Wide (endpointE_eq)
open Helmholtz.P1S5Flow.Perturb (atanE_abs)
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2000000

variable {s : Survey} {A L C R T : ℝ} {w : Phase} {x : Plane}

theorem oneE_two (hl : 0 < L) (hw : Joint w) :
    oneNorm L w ≤ L*twoNorm L w := by
  let r := oneNorm L w/L^2
  have hh : 2*r*oneNorm L w ≤ energy L w + L^2*r^2 := by
    change 2*r*boxMass L (absP w) ≤ boxMass L (sqP w) + L^2*r^2
    rw [← PhaseLift.box_scale,← box_const,← PhaseLift.box_add (joint_sq hw) continuous_const hl.le]
    refine PhaseLift.box_mono ((continuous_const (y := 2*r)).mul (joint_abs hw))
      ((joint_sq hw).add (continuous_const (y := r^2))) hl.le ?_
    intro a _ b _
    unfold absP sqP
    nlinarith [sq_nonneg (|w a b|-r),sq_abs (w a b)]
  apply le_of_sq_le_sq _ (mul_nonneg hl.le (two_nonneg _ _))
  rw [mul_pow,two_sq hl.le hw]
  have he : L^2*r = oneNorm L w := by unfold r; field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg L),
    congrArg (fun z : ℝ => z^2) he,
    congrArg (fun z : ℝ => z*oneNorm L w) he]

def rowMajorE (C R t₀ t : ℝ) := R^2 / (1 + ((R/(2*C))*(t-t₀))^2)

theorem rowMajorE_int (hc : 0 < C) (hr : 0 < R) (ht : 0 ≤ T) (t₀ : ℝ) :
    IntegrableOn (rowMajorE C R t₀) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, rowMajorE C R t₀ t) ≤ (2*C*π)*R := by
  let P := fun t => 2*C*R*Real.arctan ((R/(2*C))*(t-t₀))
  have hd (t : ℝ) : HasDerivAt P (rowMajorE C R t₀ t) t := by
    have h := ((hasDerivAt_id' t).sub_const t₀).const_mul (R/(2*C))
    convert ((Real.hasDerivAt_arctan _).comp t h).const_mul (2*C*R) using 1 <;> try rfl
    simp only [Function.comp_apply,rowMajorE]
    field_simp <;> ring
  have hf : Continuous (rowMajorE C R t₀) := by
    unfold rowMajorE
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hi := hf.intervalIntegrable (μ:=volume) 0 T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [intervalIntegral.integral_of_le ht] at he
  refine ⟨hi.1,he.trans_le ?_⟩
  have hp (t : ℝ) : |P t| ≤ 2*C*R*(π/2) := by
    unfold P
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*C*R)]
    exact mul_le_mul_of_nonneg_left (atanE_abs _) (by positivity)
  linarith only [(abs_le.mp (hp T)).2,(abs_le.mp (hp 0)).1]

def rieszMajorE (R : ℝ) (y : Plane) := R^2/(1+R*‖y‖)^2

structure ChordE (γ : ℝ → Plane) (T C : ℝ) : Prop where
  pos : 0 ≤ T
  cont : ContinuousOn γ (Icc 0 T)
  chord : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, |t-u| ≤ C*‖γ t-γ u‖

theorem ChordE.majorant {γ : ℝ → Plane} (h : ChordE γ T C) (hc : 0 < C)
    (hr : 0 < R) (x : Plane) :
    ∃ u : ℝ, ∀ t ∈ Ioc 0 T, rieszMajorE R (x-γ t) ≤ rowMajorE C R u t := by
  obtain ⟨u,hu,hmin⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_isMinOn
    ⟨0,left_mem_Icc.mpr h.pos⟩ (show ContinuousOn (fun t => ‖x-γ t‖) (Icc 0 T) from
      (continuousOn_const.sub h.cont).norm)
  refine ⟨u,?_⟩
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  have hm : ‖x-γ u‖ ≤ ‖x-γ t‖ := hmin ht'
  have hx : ‖γ t-γ u‖ ≤ 2*‖x-γ t‖ := by
    have hh := norm_sub_le (x-γ u) (x-γ t)
    rw [show x-γ u-(x-γ t) = γ t-γ u by abel] at hh
    linarith
  have hh : |(R/(2*C))*(t-u)| ≤ R*‖x-γ t‖ := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < R/(2*C))]
    refine (mul_le_mul_of_nonneg_left ((h.chord t ht' u hu).trans
      (mul_le_mul_of_nonneg_left hx hc.le)) (by positivity : 0 ≤ R/(2*C))).trans_eq ?_
    field_simp
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hu'
  nlinarith only [hu',mul_nonneg hr.le (norm_nonneg (x-γ t))]

theorem ChordE.row {γ : ℝ → Plane} (h : ChordE γ T C) (hc : 0 < C)
    (hr : 0 < R) {f : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ t ∈ Ioc 0 T, |f t| ≤ B*rieszMajorE R (x-γ t)) :
    |∫ t in Ioc 0 T, f t| ≤ B*((2*C*π)*R) := by
  obtain ⟨u,hu⟩ := h.majorant hc hr x
  obtain ⟨hi,he⟩ := rowMajorE_int hc hr h.pos u
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact (hf t ht).trans (mul_le_mul_of_nonneg_left (hu t ht) hb)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he hb

def massJetE (w : Phase) (a b : ℝ) := |w a b| + gradSize w a b

theorem massJetE_pos (w : Phase) (a b : ℝ) : 0 ≤ massJetE w a b :=
  add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem EndpointE.massJet (e : EndpointE s A) (hw : firstRegular w) :
    Integrable (Function.uncurry (massJetE w) ∘ e.pt) (incomingMeasure s.b) ∧
    (∫ q, massJetE w (e.pt q).1 (e.pt q).2 ∂incomingMeasure s.b) ≤
      A^2*(period s.b+1)*(twoNorm (period s.b) w + gradientOne (period s.b) w) := by
  have hL := survey_periodE s
  have h : Joint (massJetE w) := hw.1.abs.add hw.gradient
  let : IsFiniteMeasure (incomingMeasure s.b) := RayForms.finite_incoming s.b
  refine ⟨(e.mem ⟨massJetE w,h⟩).integrable (by norm_num),?_⟩
  obtain ⟨hi,he⟩ := box_eq h hL.le
  rw [endpointE_eq] at hi he
  let f := Function.uncurry (massJetE w)
  have hj : Integrable (fun z => A^2*f z) (boundaryMeasure s.b) := hi.const_mul _
  have hu (z : EndsE) : e.jac z*f z ≤ A^2*f z :=
    mul_le_mul_of_nonneg_right (e.size z).2 (massJetE_pos _ _ _)
  have hk : Integrable (fun z => e.jac z*f z) (boundaryMeasure s.b) := by
    apply hj.mono_nonneg (e.jac_meas.mul h.measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun z => mul_nonneg (e.size z).1 (massJetE_pos _ _ _)
    · exact Eventually.of_forall hu
  change (∫ q, f (e.pt q) ∂incomingMeasure s.b) ≤ _
  rw [e.law f h]
  refine (integral_mono hk hj hu).trans ?_
  rw [integral_const_mul,mul_assoc (A^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (∫ z, massJetE w z.1 z.2 ∂boundaryMeasure s.b) ≤ _
  rw [he]
  change boxMass (period s.b) (fun x y => absP w x y + gradSize w x y) ≤ _
  rw [PhaseLift.box_add (joint_abs hw.1) hw.gradient hL.le]
  have hp := box_nonneg hL.le hw.gradient (fun _ _ => Real.sqrt_nonneg _)
  unfold gradientOne
  linarith only [show boxMass (period s.b) (absP w) ≤ _ from oneE_two hL hw.1,
    two_nonneg (period s.b) w,mul_nonneg hL.le hp]

end Helmholtz.Simple.Upper
end
