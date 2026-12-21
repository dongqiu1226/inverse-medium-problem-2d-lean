import P1S5Travel
import P1S5Restrict
import P1S5FullMetric

/-!
Class C. Lemma 5.9, source/main.tex 3086–3121, 3171–3218.
Choose one pair for both stationary comparisons and both genuine
TravelInput propositions. This construction is unconditional apart
from the numerical inequalities on the orders and parameters.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1ChordArea
open Helmholtz.P1S5Cone Helmholtz.P1S5Angular MeasureTheory Set Real
open scoped ENNReal
set_option maxHeartbeats 1950000

variable {J D r : ℕ} {κ c m h : ℝ}

theorem actual_travel_pair (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r) (hr' : J+3 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hj : 0 < J) (hd : 9*(J+3)+10 ≤ D) (hm : 5 ≤ m) (κ : ℝ) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (U V : ListField) (B C : ℝ),
      AreaWitness c r D q G ∧ 0 ≤ B ∧ 0 ≤ C ∧
      Built G κ m B J left U ∧ Built G κ m C J right V ∧
      TravelInput J m (metric U) (phase U) ∧ TravelInput J m (metric V) (phase V) ∧
      (∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → metric U h 1 z = profileOne q κ m h z ∧
        metric V h 1 z = -profileOne q κ m h z) ∧
      Oblique J (tsupport (lineIntegral q)) 1 (m-5/2) (phase U) (phase V) ∧
      Flat J (tsupport (lineIntegral q)) 1 (phase U) (phase V) := by
  obtain ⟨q,G,U,V,B,C,K,hw,hB,hC,_,hu,hv,he,_⟩ :=
    full_metric_pair hc hc' hr hD (J:=J+3) (by omega) (by omega) hm κ
  have hg := hw.2.2.2.2.2.2
  have hu' := hu.reduce hB (J:=J) (by omega)
  have hv' := hv.reduce hC (J:=J) (by omega)
  have h₁ := profileOne_rate hw.2.1 hw.2.2.1 hr' κ m
  refine ⟨q,G,U,V,B,C,hw,hB,hC,hu',hv',?_,?_,fun t ht => (he t ht).2.2,
    cone_oblique hg hc (by omega) hc' hu' hv' hB hC _,
    cone_flat hw (by omega) hc hc' hu' hv'⟩
  · apply hu.travel symbol_pair hg (by omega) hj le_rfl hm _ (fun h hh => (he h hh).1)
    apply (h₁ 1).congr
    intro t ht z hz
    rw [one_mul]
    exact ((he t ht).2.2 z hz).1.symm
  apply hv.travel symbol_inverse hg (by omega) hj le_rfl hm _ (fun h hh => (he h hh).2.1)
  apply (h₁ (-1)).congr
  intro t ht z hz
  rw [neg_one_mul]
  exact ((he t ht).2.2 z hz).2.symm

#print axioms actual_travel_pair
end Helmholtz.P1S5Flow
end
