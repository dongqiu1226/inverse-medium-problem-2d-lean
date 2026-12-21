import HourBAffine

/-! A criterion for producing exit lifts without assuming surjectivity
or equality to the optical infimum. Smooth calibrations need only approach
the flight time from below. Their derivatives are tested on the closed
disk, so a competing path is allowed to run along the boundary. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleDisc)
open Helmholtz.Interfaces.RayForms (actualFlow actualExit)
open Helmholtz.Simple.Rigidity (momentum phases circulation Traces time)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.OpticalVariation
open Set MeasureTheory Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2100000

variable {b t : ℝ} {n : Medium} {x y : Plane} {γ : Arc} {U : Traces}

def Calibration (b : ℝ) (n : Medium) (x y : Plane) (t : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ψ : Plane → ℝ, ContDiff ℝ 1 ψ ∧
    (∀ z ∈ disk b, ‖fderiv ℝ ψ z‖ ≤ Real.sqrt (n.n z)) ∧ t ≤ ψ y-ψ x+δ

theorem calibrated_length (h : Admissible b x y γ) {ψ : Plane → ℝ}
    (hp : ContDiff ℝ 1 ψ) (he : ∀ z ∈ disk b, ‖fderiv ℝ ψ z‖ ≤ Real.sqrt (n.n z)) :
    ψ y-ψ x ≤ length n.n γ := by
  let v := derivWithin γ seg
  let a := fun t ↦ fderiv ℝ ψ (γ t) (v t)
  let c := fun t ↦ Real.sqrt (n.n (γ t))*‖v t‖
  have hv : ContinuousOn v seg :=
    h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have ha : ContinuousOn a seg :=
    ((hp.continuous_fderiv (by simp)).comp_continuousOn h.1.continuousOn).clm_apply hv
  have hc : ContinuousOn c seg :=
    (n.cont.comp_continuousOn h.1.continuousOn).sqrt.mul hv.norm
  have ia : IntervalIntegrable a volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ha
  have ic : IntervalIntegrable c volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hc
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt (ψ ∘ γ) (a u) u := by
    have hγ : HasDerivAt γ (v u) u :=
      (h.1.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
    exact (hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hγ
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hp.continuous.comp_continuousOn h.1.continuousOn) hd ia
  rw [Function.comp_apply,Function.comp_apply,h.2.1,h.2.2.1] at hi
  rw [← hi]
  apply intervalIntegral.integral_mono_on zero_le_one ia ic
  intro u hu
  have hu' := (fderiv ℝ ψ (γ u)).le_opNorm (v u)
  rw [Real.norm_eq_abs] at hu'
  exact (le_abs_self _).trans (hu'.trans
    (mul_le_mul_of_nonneg_right (he _ (h.2.2.2 hu)) (norm_nonneg _)))

theorem Calibration.minimum (hc : Calibration b n x y t)
    (h : Admissible b x y γ) (ht : length n.n γ = t) : distance b x y n.n = t := by
  refine le_antisymm ((competitor h n.n).trans_eq ht) ?_
  refine le_csInf ⟨length n.n γ,γ,h,rfl⟩ ?_
  rintro _ ⟨σ,hσ,rfl⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨ψ,hp,he,hδ'⟩ := hc δ hδ
  exact hδ'.trans (by gcongr; exact calibrated_length hσ hp he)

structure CalibratedExit (b : ℝ) (n : Medium) (U : Traces) : Prop where
  continuous : ∀ s, ContinuousOn (U s) phases
  grazing : ∀ s, U s (-1) = circulation b ∧ U s 1 = 0
  exit : ∀ s, ∀ p ∈ momentum, U s p ∈ Ioo (0:ℝ) (circulation b) ∧
    (actualFlow b n (s,p) (actualExit b n (s,p))).1 = boundaryPoint b (s+U s p) ∧
    Calibration b n (boundaryPoint b s) (boundaryPoint b (s+U s p)) (actualExit b n (s,p))

theorem CalibratedExit.onto (h : CalibratedExit b n U) (s : ℝ) :
    SurjOn (U s) momentum (Ioo 0 (circulation b)) := by
  intro u hu
  obtain ⟨hl,hr⟩ := h.grazing s
  have hm : u ∈ Icc (U s 1) (U s (-1)) := by rw [hl,hr]; exact Ioo_subset_Icc_self hu
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) (h.continuous s) hm
  refine ⟨v,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne hv.1 (fun hh ↦ hu.2.ne (he.symm.trans (hh ▸ hl)))
  exact lt_of_le_of_ne hv.2 (fun hh ↦ hu.1.ne ((hh ▸ he).symm.trans hr).symm)

theorem CalibratedExit.chart (h : CalibratedExit b n U) (hb : 1 < b) (hn : SimpleDisc n b) :
    ExitChart b n U := by
  refine ⟨h.continuous,h.onto,?_⟩
  intro s p hp
  obtain ⟨hu,he,hc⟩ := h.exit s p hp
  have hf : flight n b (s,p) := all_flights hb hn s hp
  have ha : Admissible b (boundaryPoint b s) (boundaryPoint b (s+U s p))
      (normalized b n s p) := by
    refine ⟨hf.regular.contDiffOn,?_,?_,hf.resident hb⟩
    · rw [normalized,mul_zero,hf.start.1,position_eq]
    rw [normalized,mul_one]
    exact he
  exact ⟨hu,he,hc.minimum ha hf.length_eq⟩

#print axioms calibrated_length
#print axioms CalibratedExit.chart
end Helmholtz.Simple.Upper.Incoming
end
