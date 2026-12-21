import CnPhysicalRows

/-!
Equation (identity), lines 493–505. Symmetry of the free volume kernel is
used in bilinear form. All factors are on the same open unit disk and the
diagonal singularity is integrable by CnGreenIntegrability.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)


variable {H : Profile} {k : ℝ} {a b : Field}

theorem spatial_integrable (ha : Continuous a) : Integrable a unitDisk :=
  (ha.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) 1)).mono_set
    Metric.ball_subset_closedBall

theorem unit_pair_ae :
    ∀ᵐ p ∂unitDisk.prod unitDisk, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  rw [unitDisk,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (ball_meas.prod ball_meas)] with p hp
  exact ⟨(mem_ball.mp hp.1).le,(mem_ball.mp hp.2).le⟩

theorem kernel_bilinear (h : Nicholson H) (d : Relations H) (hk : 0 < k)
    (ha : Continuous a) (hb : Continuous b) :
    Integrable (fun p : Plane × Plane ↦ a p.1*(freeKernel H k p.1 p.2*b p.2))
      (unitDisk.prod unitDisk) := by
  have hc : Continuous (fun p : Plane × Plane ↦ a p.1*b p.2) :=
    (ha.comp continuous_fst).mul (hb.comp continuous_snd)
  have hs := (isCompact_closedBall (0:Plane) 1).prod (isCompact_closedBall (0:Plane) 1)
  obtain ⟨p,_,hp⟩ := hs.exists_isMaxOn
    ⟨(0,0),Metric.mem_closedBall_self zero_le_one,Metric.mem_closedBall_self zero_le_one⟩
      hc.norm.continuousOn
  have hm : ∀ᵐ z ∂unitDisk.prod unitDisk, ‖a z.1*b z.2‖ ≤ ‖a p.1*b p.2‖ := by
    filter_upwards [unit_pair_ae] with z hz
    exact hp (show z ∈ Metric.closedBall (0:Plane) 1 ×ˢ Metric.closedBall (0:Plane) 1
      from ⟨by simpa [Metric.mem_closedBall] using hz.1,
        by simpa [Metric.mem_closedBall] using hz.2⟩)
  have he := (kernel_product h d hk).bdd_mul hc.aestronglyMeasurable hm
  exact he.congr (Eventually.of_forall fun p ↦ by dsimp; ring)

theorem symmetric_green (H : Profile) (k : ℝ) (x y : Plane) :
    freeKernel H k x y = freeKernel H k y x := by
  rw [freeKernel,freeKernel,norm_sub_rev]

theorem free_on_unit (H : Profile) (k : ℝ) (ha : InUnit a) (x : Plane) :
    freeField H k a x = ∫ y, freeKernel H k x y*a y ∂unitDisk :=
  InUnit.integral (f := fun y ↦ freeKernel H k x y*a y) (fun y hy ↦ by simp only [ha y hy,mul_zero])

theorem green_reciprocity (h : Nicholson H) (d : Relations H) (hk : 0 < k)
    (ha : Continuous a) (hb : Continuous b) (h₁ : InUnit a) (h₂ : InUnit b) :
    (∫ x, a x*freeField H k b x ∂unitDisk) =
      ∫ y, b y*freeField H k a y ∂unitDisk := by
  have hi := kernel_bilinear h d hk ha hb
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  have hf (y) : (∫ x, a x*(freeKernel H k x y*b y) ∂unitDisk) =
      b y*freeField H k a y := by
    rw [free_on_unit H k h₁,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [symmetric_green H k x y]
    ring
  have hg (x) : (∫ y, a x*(freeKernel H k x y*b y) ∂unitDisk) =
      a x*freeField H k b x := by
    rw [free_on_unit H k h₂,integral_const_mul]
  simpa only [hf,hg] using he

#print axioms spatial_integrable
#print axioms unit_pair_ae
#print axioms kernel_bilinear
#print axioms symmetric_green
#print axioms free_on_unit
#print axioms green_reciprocity

end Helmholtz.Direct.Comparison
end
