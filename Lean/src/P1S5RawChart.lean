import P1S5Liouville
import P1S5FlightSantalo
import P1S5NormalLift

/-!
Class C. Lemma 5.5, source/main.tex 1633–1642.
The Liouville identity is stated on the full flight domain. A later
compactness argument produces one time interval for the entire class.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000
open Helmholtz.P1S5Polar (Coeffs)

variable {b r T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
  {f g : Plane → ℝ} {F : (ℝ × ℝ) → Plane → ℝ}

structure FullLiouville (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes) (Q : Entry) : Prop where
  domain : MeasurableSet (flightDomain n τ)
  position : Measurable (flightMap n u)
  phase : Measurable (phaseMap Q)
  law : Measure.map (flightMap n u)
    (((incomingMeasure b).prod volume).restrict (flightDomain n τ)) =
    Measure.map (phaseMap Q) (opticalVolume n b)

theorem FullLiouville.bounded (h : FullLiouville n b u τ Q)
    (ht : ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T) : Liouville n b T u τ Q := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  refine ⟨ht,h.domain,h.position,h.phase,?_⟩
  have he : flightMeasure b T =
      ((incomingMeasure b).prod volume).restrict (univ ×ˢ Icc 0 T) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [he,Measure.restrict_restrict h.domain]
  have he' : (flightDomain n τ ∩ (univ ×ˢ Icc 0 T) : Set ((ℝ × ℝ) × ℝ)) =ᵐ[(incomingMeasure b).prod volume]
      flightDomain n τ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ:=incomingMeasure b) (ν:=(volume:Measure ℝ))).ae ht] with p hp
    apply propext
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,mem_univ _,hx.1,hx.2.trans hp⟩⟩
  rw [Measure.restrict_congr_set he']
  exact h.law

def RawChart (n : Medium) (r b : ℝ) (u : Rays) (τ : ExitTimes) (g : Coeffs) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Kernel),
    FullLiouville n b u τ Q ∧ Through n τ Q P ∧
    InteriorPolar r n u τ Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) ∧ OpticalIdentity r n j g

theorem RawChart.derive {G : Coeffs} (h : RawChart n r b u τ G) (hb : 1 ≤ b)
    (ht : ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T) :
    Chart n r b u τ G ∧ ∃ Q, FlightArea n b T u τ Q := by
  obtain ⟨Q,P,j,ha,hp,hl,hm,hy,he⟩ := h
  have hF := (ha.bounded ht).area
  have hq := hF.pullback hb
  exact ⟨⟨Q,P,j,T,hq,hp,hF.santalo hb,hl,hm,hy,hq _ ht,he⟩,Q,hF⟩

#print axioms FullLiouville.bounded
#print axioms RawChart.derive
end Helmholtz.Interfaces.RayForms
end
