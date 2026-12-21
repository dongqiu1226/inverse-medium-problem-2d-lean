import FinishB2Contraction
import P1S5TravelPair

/-! main.tex, Lemma B.2, lines 2951–3002. The three analytic
inputs below have their full statements in CloseRegular. They are
the C⁰ mapping-space omega lemma (Abraham–Marsden–Ratiu), the
parameter-dependent contraction theorem (Banach implicit function
theorem), and local ODE dependence (Teschl, Theorem 2.11). They do
not involve the distance, a threshold, or any of its derivatives.
The contraction principle is also proved in FinishB2Contraction.
The contraction, containment, minimizing property and normalization
are applied before the all-order stationary comparison. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2400000

theorem simple_endpoint (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue) :
    SimpleEndpoint :=
  simple_of_affine (affine_from_analysis ho hi hd)

theorem lemma_B_2 (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue) :
    RealTravelGoal := by
  intro J m μ Φ h
  exact travel_all (simple_endpoint ho hi hd) h

theorem lemma_B_2_from_calculus (ho : PathOmega) (hd : SmoothInitialValue) :
    RealTravelGoal :=
  lemma_B_2 ho smooth_contraction hd

#print axioms lemma_B_2_from_calculus
#print axioms simple_endpoint
#print axioms lemma_B_2
end Helmholtz.Concentration.BTwo.Ge.BVP

namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1ChordArea
open Helmholtz.P1S5Cone Helmholtz.P1S5Angular MeasureTheory Set Real
open Helmholtz.Concentration.BTwo.Ge.BVP
open scoped ENNReal
set_option maxHeartbeats 2800000

/-- Both genuine input polynomials from the area construction are
evaluated at the same order and with the same contrast parameter.
No stationary coefficient or endpoint assumption is imposed. -/
theorem actual_B_2_pair (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    {J D r : ℕ} {c m : ℝ}
    (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r) (hr' : J+3 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hj : 0 < J) (hD' : 9*(J+3)+10 ≤ D)
    (hm : 5 ≤ m) (κ : ℝ) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (U V : ListField) (B C : ℝ),
      AreaWitness c r D q G ∧ 0 ≤ B ∧ 0 ≤ C ∧
      Built G κ m B J left U ∧ Built G κ m C J right V ∧
      TravelConclusion J (metric U) (phase U) ∧ TravelConclusion J (metric V) (phase V) ∧
      (∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → metric U h 1 z = profileOne q κ m h z ∧
        metric V h 1 z = -profileOne q κ m h z) ∧
      Oblique J (tsupport (lineIntegral q)) 1 (m-5/2) (phase U) (phase V) ∧
      Flat J (tsupport (lineIntegral q)) 1 (phase U) (phase V) := by
  obtain ⟨q,G,U,V,B,C,ha,hb,hc₁,w,v,hU,hV,hs⟩ :=
    actual_travel_pair hc hc' hr hr' hD hj hD' hm κ
  have H := lemma_B_2 ho hi hd
  exact ⟨q,G,U,V,B,C,ha,hb,hc₁,w,v,H _ _ _ _ hU,H _ _ _ _ hV,hs⟩

#print axioms actual_B_2_pair
end Helmholtz.P1S5Flow
end
