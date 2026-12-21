import P1S5JacobiIntegrand
import P1S5MassTransfer

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Cauchy–Schwarz in time for the actual differentiated ray.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

variable {b T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}

variable {A : RayCoeffs} {M : ℝ} {q : ℝ × ℝ}

theorem jacobi_fiber (hc : 0 < c) (hn : ∀ x, c ≤ n.n x)
    (ha : BoundedCoeffs A τ n q M) (hm : 0 < M)
    (ht : τ n q ≤ T)
    (hf : Integrable (fun t => liftFlight n u τ (sourceMass f) (q,t)) (timeBand T))
    (hi : IntegrableOn (jacobiIntegrand n u A f q) (Icc 0 (τ n q))) :
    (∫ t in Icc 0 (τ n q), jacobiIntegrand n u A f q t)^2 ≤
      ((timeBand T).real univ * (M / c)) *
      (∫ t, liftFlight n u τ (sourceMass f) (q,t) ∂timeBand T) := by
  let a := jacobiIntegrand n u A f q
  let g := fun t => sourceMass f (u n q t).1 / n.n (u n q t).1
  have hI : Integrable g (timeBand (τ n q)) := mass_fibers ht hf
  have hb : ∀ᵐ t ∂timeBand (τ n q), a t ^ 2 ≤ (M / c) * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htt
    exact jacobi_square hc hn ha hm u f htt
  have hi' : Integrable a (timeBand (τ n q)) := hi
  have hsq : Integrable (fun t => a t ^ 2) (timeBand (τ n q)) := by
    apply (hI.const_mul (M/c)).mono' (hi'.aestronglyMeasurable.pow 2)
    filter_upwards [hb] with t ht'
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact ht'
  have hL := mean_square ((memLp_two_iff_integrable_sq hi'.aestronglyMeasurable).mpr hsq)
  have he := integral_mono_ae hsq (hI.const_mul (M/c)) hb
  rw [integral_const_mul] at he
  rw [flight_integral q ht,mul_assoc]
  refine hL.trans (mul_le_mul ?_ he (integral_nonneg fun _ => sq_nonneg _) measureReal_nonneg)
  rw [timeBand,timeBand,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ]
  exact measureReal_mono (Icc_subset_Icc_right ht) measure_Icc_lt_top.ne

#print axioms jacobi_fiber
end Helmholtz.Interfaces.RayForms
end
