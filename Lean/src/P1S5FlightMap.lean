import P1S5FlightArea

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642, 1667–1672.
The transform is the integral along the actual optical ray.
Santaló makes the value independent of the planar representative
and gives an L² function of the incoming coordinates.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000

variable {b r T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
  {f g : Plane → ℝ} {F : (ℝ × ℝ) → Plane → ℝ}

theorem flight_integral (q : ℝ × ℝ) (ht : τ n q ≤ T) (f : Plane → ℝ) :
    (∫ t, liftFlight n u τ f (q,t) ∂timeBand T) = rayIntegral n u τ f q := by
  change (∫ t, (Icc 0 (τ n q)).indicator
    (fun s => f (u n q s).1 / n.n (u n q s).1) t ∂timeBand T) = _
  rw [integral_indicator measurableSet_Icc,timeBand,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ht)]
  rfl

theorem FlightArea.ray_mem (h : FlightArea n b T u τ Q)
    (hf : Measurable f) (hl : MemLp f 2 volume) :
    MemLp (rayIntegral n u τ f) 2 (incomingMeasure b) := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  apply (average_mem (h.lift_mem hf hl)).ae_eq
  filter_upwards [h.duration_le] with q hq
  exact flight_integral q hq f

theorem FlightArea.lift_equal (h : FlightArea n b T u τ Q)
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    liftFlight n u τ f =ᵐ[flightMeasure b T] liftFlight n u τ g := by
  let a := fun x => |f x - g x|
  have ha : Measurable a := (hf.sub hg).abs
  have he' : ∀ᵐ x ∂diskArea b, a x = 0 := by
    filter_upwards [ae_restrict_of_ae he] with x hx
    simp [a,hx]
  have hp : phaseIntegrand Q (fun _ => a) =ᵐ[phaseMeasure b] 0 :=
    Measure.quasiMeasurePreserving_fst.ae he'
  have hi : Integrable (phaseIntegrand Q (fun _ => a)) (phaseMeasure b) :=
    (integrable_zero _ _ _).congr hp.symm
  obtain ⟨hI,hE⟩ := h.change (fun _ => a) (ha.comp measurable_snd)
  have hn : 0 ≤ flightIntegrand n u τ (fun _ => a) := by
    intro p
    change 0 ≤ (Icc 0 (τ n p.1)).indicator _ p.2
    apply indicator_nonneg
    intro t _
    exact div_nonneg (abs_nonneg _) (n.pos _).le
  have h0 := (integral_eq_zero_iff_of_nonneg hn (hI.mpr hi)).mp
    (hE.trans ((integral_congr_ae hp).trans (integral_zero _ _)))
  filter_upwards [h0] with p hp
  by_cases ht : p.2 ∈ Icc 0 (τ n p.1)
  · simp only [flightIntegrand,indicator_of_mem ht,Pi.zero_apply,a,
      div_eq_zero_iff,(n.pos _).ne',or_false,abs_eq_zero,sub_eq_zero] at hp
    simp only [liftFlight,flightIntegrand,indicator_of_mem ht,hp]
  simp only [liftFlight,flightIntegrand,indicator_of_notMem ht]

open Classical in
def opticalJ (b : ℝ) (u : Rays) (τ : ExitTimes) (n : Medium) (v : Contrast) : InData b :=
  if h : MemLp (rayIntegral n u τ v) 2 (incomingMeasure b) then h.toLp _ else 0

theorem FlightArea.optical_rep (h : FlightArea n b T u τ Q) (v : Contrast)
    (hf : Measurable f) (he : f =ᵐ[volume] (v : Plane → ℝ)) :
    ∀ᵐ q ∂incomingMeasure b,
      let g := fun t => f (u n q t).1 / n.n (u n q t).1
      IntegrableOn g (Icc 0 (τ n q)) ∧ opticalJ b u τ n v q = ∫ t in Icc 0 (τ n q), g t := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  have hm := (Lp.stronglyMeasurable v).measurable
  have hr := h.ray_mem hm (Lp.memLp v)
  have hi := (h.lift_mem hf ((Lp.memLp v).ae_eq he.symm)).integrable (by norm_num)
  have he' := Measure.ae_ae_of_ae_prod (h.lift_equal hf hm he)
  rw [opticalJ,dif_pos hr]
  filter_upwards [hr.coeFn_toLp,hi.prod_right_ae,he',h.duration_le] with q hq hi' hh ht
  refine ⟨?_,?_⟩
  · have h0 := (integrable_indicator_iff measurableSet_Icc).mp
      (show Integrable ((Icc 0 (τ n q)).indicator
        (fun t => f (u n q t).1 / n.n (u n q t).1)) (timeBand T) from hi')
    rw [IntegrableOn,timeBand,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right ht)] at h0
    exact h0
  exact hq.trans ((flight_integral (u:=u) q ht v).symm.trans
    ((integral_congr_ae (Filter.EventuallyEq.symm hh)).trans (flight_integral q ht f)))

theorem FlightArea.optical_tests (h : FlightArea n b T u τ Q) (r : ℝ) :
    TestRays r n b u τ (opticalJ b u τ) := by
  intro i f hf _ _ he
  exact h.optical_rep _ hf.continuous.measurable he.symm

theorem optical_representation {S : Set Medium}
    (h : ∀ n ∈ S, ∃ (T : ℝ) (Q : Entry), FlightArea n b T u τ Q) :
    RayRepresentation S b u τ (opticalJ b u τ) := by
  intro n hn v _ f hf he
  obtain ⟨_,_,ha⟩ := h n hn
  exact ha.optical_rep v hf he

#print axioms flight_integral
#print axioms FlightArea.ray_mem
#print axioms FlightArea.lift_equal
#print axioms FlightArea.optical_rep
#print axioms FlightArea.optical_tests
#print axioms optical_representation
end Helmholtz.Interfaces.RayForms
end
