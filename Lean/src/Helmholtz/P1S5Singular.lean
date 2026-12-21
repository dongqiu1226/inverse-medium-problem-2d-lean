import Helmholtz.P1S5Gauss

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Absolute integrability of the physical Riesz pairing for every supported
L² sample. The kernel is restricted to differences of points in the disk.
-/
noncomputable section
namespace Helmholtz.P1S5Riesz
open Helmholtz.Data MeasureTheory Filter Set Metric
open Helmholtz.Interfaces.RayCompactness
set_option maxHeartbeats 900000

def localKernel : Plane → ℝ :=
  (closedBall (0:Plane) 2).indicator (fun x => ‖x‖⁻¹)

theorem local_int : Integrable localKernel := by
  have h : LocallyIntegrable (fun x : Plane => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [Plane]) (by simp [Plane]) ?_ continuous_norm.measurable.inv.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),one_mul,Real.rpow_neg_one]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (h.integrableOn_isCompact (isCompact_closedBall _ _))

def physical (w : Contrast) (p : Plane × Plane) :=
  w p.1 * w p.2 * ‖p.1-p.2‖⁻¹

theorem local_nonneg (x : Plane) : 0 ≤ localKernel x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem physical_int {w : Contrast} (hw : Supported w) :
    Integrable (physical w) (volume.prod volume) := by
  have hi : Integrable (fun x => (w x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp w).norm.integrable_sq
  have hs : Integrable (fun p : Plane × Plane => w p.2 ^2 * localKernel (p.1-p.2))
      (volume.prod volume) := hi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) local_int
  have hm := (Lp.stronglyMeasurable w).measurable
  refine (hs.add hs.swap).mono' ?_ ?_
  · exact (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
      (measurable_fst.sub measurable_snd).norm.inv).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw,
    Measure.quasiMeasurePreserving_snd.ae hw] with p hx hy
  change ‖physical w p‖ ≤ w p.2 ^2 * localKernel (p.1-p.2) +
    w p.1 ^2 * localKernel (p.2-p.1)
  by_cases hn : ‖p.1-p.2‖ ≤ 2
  · have hh : p.1-p.2 ∈ closedBall (0:Plane) 2 := by simpa using hn
    have hh' : p.2-p.1 ∈ closedBall (0:Plane) 2 := by simpa [norm_sub_rev p.2 p.1] using hn
    unfold localKernel
    rw [physical,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖p.1-p.2‖⁻¹),
      indicator_of_mem hh,indicator_of_mem hh',norm_sub_rev p.2 p.1,
      ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w p.1+w p.2)],by nlinarith [sq_nonneg (w p.1-w p.2)]⟩
  have hz : physical w p = 0 := by
    have hb : 1 ≤ ‖p.1‖ ∨ 1 ≤ ‖p.2‖ := by
      by_contra! h
      linarith [norm_sub_le p.1 p.2]
    rcases hb with h|h
    · simp [physical,hx h]
    simp [physical,hy h]
  rw [hz,norm_zero]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (local_nonneg _))
    (mul_nonneg (sq_nonneg _) (local_nonneg _))

theorem off_point (x : Plane) : ∀ᵐ y : Plane ∂volume, y ≠ x := by
  rw [ae_iff]
  simp

theorem off_diag : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1-p.2 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards with x
    filter_upwards [off_point x] with y hy
    exact sub_ne_zero.mpr (Ne.symm hy)
  exact (isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const).measurableSet

#print axioms local_int
#print axioms local_nonneg
#print axioms physical_int
#print axioms off_point
#print axioms off_diag
end Helmholtz.P1S5Riesz
end
