import P1S5SourceMass
import P1S5FlightMap

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Push the physical H¹ mass through Santaló before differentiating
the terminal data. The factor n from the optical phase measure
is already cancelled by the time integrand.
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

theorem mass_integral (h : FlightArea n b T u τ Q)
    (hf : TestSource f v) (hu : HOneCoordinate v U) :
    Integrable (liftFlight n u τ (sourceMass f)) (flightMeasure b T) ∧
    (∫ q, (∫ t, liftFlight n u τ (sourceMass f) (q,t) ∂timeBand T) ∂incomingMeasure b) ≤
      circle.real univ * (3 * ‖U‖^2) := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  let : IsFiniteMeasure (diskArea b) := finite_area b
  obtain ⟨hi,he⟩ := h.change (fun _ => sourceMass f)
    (hf.mass_continuous.measurable.comp measurable_snd)
  obtain ⟨hm,hE⟩ := hf.mass_energy hu
  have hI : Integrable (phaseIntegrand Q (fun _ => sourceMass f)) (phaseMeasure b) :=
    (hm.restrict (s:=ball (0:Plane) b)).comp_fst circle
  have hl := hi.mpr hI
  refine ⟨hl,?_⟩
  rw [integral_prod _ hl,integral_prod _ hI] at he
  unfold liftFlight
  rw [he]
  simp only [phaseIntegrand,integral_const,smul_eq_mul,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact (setIntegral_le_integral hm (Eventually.of_forall (sourceMass_nonnegative f))).trans hE

theorem mass_fibers {q : ℝ × ℝ} (ht : τ n q ≤ T)
    (hf : Integrable (fun t => liftFlight n u τ (sourceMass f) (q,t)) (timeBand T)) :
    IntegrableOn (fun t => sourceMass f (u n q t).1 / n.n (u n q t).1) (Icc 0 (τ n q)) := by
  have h₀ := (integrable_indicator_iff measurableSet_Icc).mp
    (show Integrable ((Icc 0 (τ n q)).indicator
      (fun t => sourceMass f (u n q t).1 / n.n (u n q t).1)) (timeBand T) from hf)
  rw [IntegrableOn,timeBand,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ht)] at h₀
  exact h₀

#print axioms mass_integral
#print axioms mass_fibers
end Helmholtz.Interfaces.RayForms
end
