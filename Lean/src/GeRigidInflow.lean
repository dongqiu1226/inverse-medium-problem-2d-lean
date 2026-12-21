import GeRigidSantalo

/-!
Lemma 5.3, lines 1573–1581. Classification C.
Fubini supplies the inner integrability for almost every s. No
pointwise Santaló assertion or regularity of a grazing ray is used.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Simple.PhaseLift (edgeMeasure)

variable {b : ℝ} {n m : Index} {U V : Traces} {X Y : Family}

theorem interior_ae : ∀ᵐ p ∂pMeasure, p ∈ momentum := by
  have h : ∀ᵐ p ∂pMeasure, p ∈ Ioc (-1:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hne : ∀ᵐ p ∂pMeasure, p ≠ (1:ℝ) := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := pMeasure) (1:ℝ))
  filter_upwards [h,hne] with p hp h₁
  exact ⟨hp.1,lt_of_le_of_ne hp.2 h₁⟩

theorem incoming_slice (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ)
    (hi : Integrable (fun p ↦ inflowSum n m X Y (s,p)) pMeasure) :
    (∫ p, inflowSum n m X Y (s,p) ∂pMeasure) ≤
      -(∫ t in (0:ℝ)..circulation b, mixed (difference b n m) s t) := by
  have hd := incoming_identity h g hb s
  have hw := h.slice g hb s
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  have hi₁ := ((h.2.2.trace_cont hw).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  have hi₂ := ((g.2.2.trace_cont hw).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  apply le_trans _ hd.le
  unfold averageIn
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,
    ← integral_sub hi₁ hi₂]
  exact integral_mono_ae hi (hi₁.sub hi₂)
    (interior_ae.mono fun _ hp ↦ ray_both h g s hp)

theorem mixed_bound (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (hs : SantaloFormula b n X) (ht : SantaloFormula b m Y) :
    2*π*opticalEnergy b n m ≤
      -PhaseLift.boxMass (circulation b) (mixed (difference b n m)) := by
  have hl := (circulation_pos (zero_lt_one.trans hb)).le
  obtain ⟨hi,ha⟩ := area_energy h.1 g.1 hs ht
  have hc := PhaseLift.joint_outer (joint_mixed (h.gap g hb)) hl
  have hk : IsCompact (Icc (0:ℝ) (circulation b)) := isCompact_Icc
  have hu := (hc.neg.continuousOn.integrableOn_compact (μ := volume) hk).mono_set Ioc_subset_Icc_self
  rw [← ha,integral_prod _ hi,PhaseLift.boxMass,intervalIntegral.integral_of_le hl,
    ← integral_neg]
  exact integral_mono_ae hi.integral_prod_left hu
    (hi.prod_right_ae.mono fun s hs' ↦ incoming_slice h g hb s hs')

#print axioms interior_ae
#print axioms incoming_slice
#print axioms mixed_bound
end Helmholtz.Simple.Rigidity
end
