import P1S5EikonalAll
import P1S5Realization

/-!
Class C. Lemma 5.9, source/main.tex 3102–3121, 3171–3218.
One common pair gives the full eikonal system, the exact first metric coefficients and
the comparison of all stationary values. The metric is computed
from the spatial gradients of those same phases.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1ChordArea
open Helmholtz.P1S5Cone Helmholtz.P1S5Angular MeasureTheory Set Real
open scoped ENNReal
set_option maxHeartbeats 1950000

variable {J D r : ℕ} {κ c m h : ℝ}

theorem full_metric_pair (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hj : 0 < J) (hd : 7*J+8 ≤ D) (hm : 5 ≤ m) (κ : ℝ) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (U V : ListField) (B C K : ℝ),
      AreaWitness c r D q G ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < K ∧
      Built G κ m B J left U ∧ Built G κ m C J right V ∧
      (∀ h ∈ Ioc 0 1, Eikonal (metric U h) (phase U h) J ∧
        Eikonal (metric V h) (phase V h) J ∧
        ∀ z : Plane, ‖z‖ < 1 → metric U h 1 z = profileOne q κ m h z ∧
          metric V h 1 z = -profileOne q κ m h z) ∧
      ∀ h ∈ Ioo 0 1, let E := tsupport (lineIntegral q);
        volume (valid \ safe E h) ≤ ENNReal.ofReal (8*h^2)*volume E ∧
        ∀ z ∈ safe E h, BoundAt J (phase U h) (phase V h) z h K := by
  have hw := constructed_area hc hr hD
  obtain ⟨B,C,U,V,hB,hC,hu,hv,ho,hf⟩ := build_comparison hw (J:=J) (by omega) hc hc' κ m
  obtain ⟨K,hK,h⟩ := combined_gain hm ho hf
  refine ⟨_,_,U,V,B,C,K,hw,hB,hC,hK,hu,hv,?_,fun t ht =>
    ⟨excluded_measure _ (isClosed_tsupport _).measurableSet ht.1,h t ht⟩⟩
  intro t ht
  have hg := hw.2.2.2.2.2.2
  have h₉ : 9 ≤ D := by omega
  have hl := first_left hu hj ht
  have hr' := first_right hv hj ht
  refine ⟨hu.eikonal pair_energy turn_left left_local left_involves hg (by omega) ht,
    hv.eikonal pair_inverse_energy turn_right right_local right_involves hg (by omega) ht,?_⟩
  intro z hz
  rw [metric_first hg hc h₉ hu hj ht hl hz,metric_first hg hc h₉ hv hj ht hr' hz,
    one_mul,neg_one_mul]
  exact ⟨rfl,rfl⟩

#print axioms full_metric_pair
end Helmholtz.P1S5Flow
end
