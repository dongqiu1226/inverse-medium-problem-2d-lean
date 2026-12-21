import P1S5FlightArea

/-!
Class C. Lemma 5.5, source/main.tex 1633–1642.
Use only the usual Liouville measure identity for the map to
incoming ray and current point. The optical density is n(x) dx dθ.
The artificial upper time T may be any bound on the exit times.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000

def flightDomain (n : Medium) (τ : ExitTimes) :=
  {p : (ℝ × ℝ) × ℝ | p.2 ∈ Icc 0 (τ n p.1)}

def flightMap (n : Medium) (u : Rays) (p : (ℝ × ℝ) × ℝ) :=
  (p.1,(u n p.1 p.2).1)

def phaseMap (Q : Entry) (p : Plane × ℝ) := (Q p.1 p.2,p.1)

def opticalDensity (n : Medium) (p : Plane × ℝ) := ENNReal.ofReal (n.n p.1)

def opticalVolume (n : Medium) (b : ℝ) := (phaseMeasure b).withDensity (opticalDensity n)

structure Liouville (n : Medium) (b T : ℝ) (u : Rays) (τ : ExitTimes) (Q : Entry) : Prop where
  exit_le : ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T
  domain : MeasurableSet (flightDomain n τ)
  position : Measurable (flightMap n u)
  phase : Measurable (phaseMap Q)
  volume : Measure.map (flightMap n u) ((flightMeasure b T).restrict (flightDomain n τ)) =
    Measure.map (phaseMap Q) (opticalVolume n b)

variable {b r T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
  {f g : Plane → ℝ} {F : (ℝ × ℝ) → Plane → ℝ}

def scaledSource (n : Medium) (F : (ℝ × ℝ) → Plane → ℝ) (p : (ℝ × ℝ) × Plane) :=
  F p.1 p.2 / n.n p.2

theorem flight_as_indicator (n : Medium) (u : Rays) (τ : ExitTimes)
    (F : (ℝ × ℝ) → Plane → ℝ) :
    flightIntegrand n u τ F = (flightDomain n τ).indicator (scaledSource n F ∘ flightMap n u) := by
  funext p
  by_cases h : p.2 ∈ Icc 0 (τ n p.1)
  · rw [indicator_of_mem (show p ∈ flightDomain n τ from h)]
    exact indicator_of_mem h _
  rw [indicator_of_notMem (show p ∉ flightDomain n τ from h)]
  exact indicator_of_notMem h _

theorem cancel_density (n : Medium) (Q : Entry) (F : (ℝ × ℝ) → Plane → ℝ) :
    (fun x => (opticalDensity n x).toReal • (scaledSource n F ∘ phaseMap Q) x) =
      phaseIntegrand Q F := by
  funext x
  simp only [Function.comp_apply,opticalDensity,scaledSource,phaseMap,phaseIntegrand,
    ENNReal.toReal_ofReal (n.pos _).le,smul_eq_mul]
  rw [mul_comm,div_mul_cancel₀ _ (n.pos _).ne']

theorem Liouville.area (h : Liouville n b T u τ Q) : FlightArea n b T u τ Q := by
  refine ⟨h.exit_le,?_⟩
  intro F hF
  have hs : Measurable (scaledSource n F) :=
    hF.div (n.cont.measurable.comp measurable_snd)
  have hm : Measurable (opticalDensity n) :=
    (n.cont.measurable.comp measurable_fst).ennreal_ofReal
  have ht : ∀ᵐ p ∂phaseMeasure b, opticalDensity n p < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [flight_as_indicator]
  constructor
  · rw [integrable_indicator_iff h.domain,IntegrableOn,
      ← integrable_map_measure hs.aestronglyMeasurable h.position.aemeasurable,
      h.volume,integrable_map_measure hs.aestronglyMeasurable h.phase.aemeasurable,
      opticalVolume,integrable_withDensity_iff_integrable_smul' hm ht,cancel_density]
  rw [integral_indicator h.domain]
  refine Eq.trans (integral_map h.position.aemeasurable hs.aestronglyMeasurable).symm ?_
  rw [h.volume,integral_map h.phase.aemeasurable hs.aestronglyMeasurable,opticalVolume]
  refine Eq.trans (integral_withDensity_eq_integral_toReal_smul hm ht
    (scaledSource n F ∘ phaseMap Q)) ?_
  rw [cancel_density]

#print axioms flight_as_indicator
#print axioms cancel_density
#print axioms Liouville.area
end Helmholtz.Interfaces.RayForms
end
