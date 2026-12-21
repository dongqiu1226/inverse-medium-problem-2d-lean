import CnReversal
import Helmholtz.ScatteringPhysical
import WFA2Arc

/-!
Move the sign of the first incidence into the far field. The map on
the arc is the piecewise translation by ±π. Periodicity is proved for
the bilinear integral via its two far coefficients. Pointwise angular
representatives of L² densities are never extended periodically.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Set
open Helmholtz.Radial.Circle (ν)
open Helmholtz.Direct.Comparison (opposite opposite_meas)
open Helmholtz.ScatteringPhysical
open Helmholtz.Acoustic (incident direction)
open scoped Real

theorem opposite_preserving : MeasurePreserving opposite ν ν := by
  refine ⟨opposite_meas,?_⟩
  ext S hS
  have hπ := Real.pi_pos
  let X := Ioc (0:ℝ) π
  let Y := Ioc π (2*π)
  have hu : Ioc (0:ℝ) (2*π) = X ∪ Y := (Ioc_union_Ioc_eq_Ioc hπ.le (by linarith)).symm
  have hm (A : Set ℝ) (ha : MeasurableSet A) :
      volume (A ∩ Ioc 0 (2*π)) = volume (A ∩ X) + volume (A ∩ Y) := by
    have hd : Disjoint (A ∩ X) (A ∩ Y) :=
      Set.disjoint_left.mpr fun _ hx hy => hy.2.1.not_ge hx.2.2
    rw [hu,inter_union_distrib_left,measure_union hd (ha.inter measurableSet_Ioc)]
  have hx : opposite ⁻¹' S ∩ X = (fun t => t+π) ⁻¹' (S ∩ Y) := by
    ext t
    simp only [X,Y,mem_inter_iff,mem_preimage,mem_Ioc]
    constructor
    · rintro ⟨h,ht,ht'⟩
      rw [opposite,if_pos ht'] at h
      exact ⟨h,by linarith,by linarith⟩
    · rintro ⟨h,ht,ht'⟩
      rw [opposite,if_pos (by linarith : t ≤ π)]
      exact ⟨h,by linarith,by linarith⟩
  have hy : opposite ⁻¹' S ∩ Y = (fun t => t+(-π)) ⁻¹' (S ∩ X) := by
    ext t
    simp only [X,Y,mem_inter_iff,mem_preimage,mem_Ioc]
    constructor
    · rintro ⟨h,ht,ht'⟩
      rw [opposite,if_neg ht.not_ge,sub_eq_add_neg] at h
      exact ⟨h,by linarith,by linarith⟩
    · rintro ⟨h,ht,ht'⟩
      rw [opposite,if_neg (by linarith : ¬t ≤ π),sub_eq_add_neg]
      exact ⟨h,by linarith,by linarith⟩
  rw [Measure.map_apply opposite_meas hS,ν,Measure.restrict_apply (opposite_meas hS),
    Measure.restrict_apply hS,hm _ (opposite_meas hS),hm S hS,hx,hy,
    (measurePreserving_add_right volume π).measure_preimage
      (hS.inter measurableSet_Ioc).nullMeasurableSet,
    (measurePreserving_add_right volume (-π)).measure_preimage
      (hS.inter measurableSet_Ioc).nullMeasurableSet,add_comm]

abbrev turnPair := Prod.map opposite (id : ℝ → ℝ)

theorem pair_preserving : MeasurePreserving turnPair (ν.prod ν) Data.arcPair := by
  rw [Helmholtz.WFA2.pair_arc]
  letI := Helmholtz.Direct.Comparison.finite_arc
  exact opposite_preserving.prod (MeasurePreserving.id ν)

theorem opposite_single (k : ℝ) (a : Data.Medium) (v : ℝ → Plane → ℂ) (t d : ℝ) :
    single k a v (opposite t) d = single k a v (t-π) d := by
  have he : direction (opposite t + π) = direction (t-π+π) := by
    unfold opposite
    split_ifs
    · rw [antipodal,antipodal,neg_neg,sub_add_cancel]
    · rfl
  simp only [single,incident,he]

theorem turn_bilinear {k : ℝ} {x y : Data.Medium}
    {v w : ℝ → Plane → ℂ} {G : Plane → Plane → ℂ}
    (sym : ∀ a b, G a b = G b a)
    (hv : VolumeSolution k x v G) (hw : VolumeSolution k y w G)
    (hf : KernelFinite k x y v w G) (z : ℝ × ℝ) :
    productKernel k v w (mediumDifference x y) (turnPair z) =
      productKernel k v w (mediumDifference x y) (z.1-π,z.2) := by
  change productKernel k v w (mediumDifference x y) (opposite z.1,z.2) = _
  rw [← bilinear_identity sym hv hw hf,← bilinear_identity sym hv hw hf,
    opposite_single,opposite_single]

end Helmholtz.Nontrapping.ShellGain
end
