import P1S5ActualExterior
import P1S5TravelPair
import Helmholtz.P1S5RateSum

/-!
Class C. Lemma 5.9, source/main.tex 3086–3157, 3171–3218.
The profile is chosen before the amplitude. This order is crucial
for arbitrarily small prescribed Hölder radii. The higher coefficients
of degree at least two are bounded independently of the first profile.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

open Helmholtz.Concentration.Lines Helmholtz.P1ChordArea

def remainder (μ : ℝ → MetricJet) (J : ℕ) : RealField :=
  fun h z => ∑ j ∈ Finset.range (J-1), μ h (j+2) z

theorem Built.remainder {L : ℕ} (hu : Built G κ m B L F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*L+(N+1)+2)+L+4 ≤ D) (hl : J ≤ L) (hm : 5 ≤ m) :
    Rate N (2*m-4) (remainder (metric U) J) := by
  apply Rate.sum (u:=fun j h => metric U h (j+2))
  intro j hj
  have hj' := Finset.mem_range.mp hj
  apply (hu.metric_rate hf hg hd (n:=j+2) (by omega) (by omega)).relax
  unfold metricRate
  have hv : 2 ≤ ((j+2:ℕ):ℝ) := by norm_num
  nlinarith

theorem actual_prepared {r : ℕ}
    (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r) (hr' : J+3 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hj : 0 < J) (hd : 9*(J+3)+10 ≤ D)
    (hn : N ≤ J+3) (hm : 5 ≤ m) :
    ∃ (P : Plane → ℝ) (G : Plane → ℂ), AreaWitness c r D P G ∧
      ∀ κ : ℝ, ∃ U V : ListField,
        TravelInput J m (metric U) (phase U) ∧ TravelInput J m (metric V) (phase V) ∧
        (∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → metric U h 1 z = profileOne P κ m h z ∧
          metric V h 1 z = -profileOne P κ m h z) ∧
        Oblique J (tsupport (lineIntegral P)) 1 (m-5/2) (phase U) (phase V) ∧
        Flat J (tsupport (lineIntegral P)) 1 (phase U) (phase V) ∧
        ExteriorControl c m J (metric U) (metric V) ∧
        Rate N (2*m-4) (remainder (metric U) J) ∧
        Rate N (2*m-4) (remainder (metric V) J) := by
  have hw := constructed_area hc hr hD
  have hg := hw.2.2.2.2.2.2
  refine ⟨_,_,hw,?_⟩
  intro κ
  obtain ⟨B,C,U,V,hB,hC,hu,hv,_,_⟩ := build_comparison hw (J:=J+3) (by omega) hc hc' κ m
  have hu' := hu.reduce hB (J:=J) (by omega)
  have hv' := hv.reduce hC (J:=J) (by omega)
  have h₁ := profileOne_rate hw.2.1 hw.2.2.1 hr' κ m
  have he (h : ℝ) (hh : h ∈ Ioc 0 1) (z : Plane) (hz : ‖z‖ < 1) :=
    And.intro (metric_first hg hc (by omega) hu (by omega) hh (first_left hu (by omega) hh) hz)
      (metric_first hg hc (by omega) hv (by omega) hh (first_right hv (by omega) hh) hz)
  refine ⟨U,V,?_,?_,?_,cone_oblique hg hc (by omega) hc' hu' hv' hB hC _,
    cone_flat hw (by omega) hc hc' hu' hv',exterior_control hu' hv' hg hc (by omega) hm,
    hu.remainder symbol_pair hg (by omega) (by omega) hm,
    hv.remainder symbol_inverse hg (by omega) (by omega) hm⟩
  · exact hu.travel symbol_pair hg (by omega) hj le_rfl hm
      ((h₁ 1).congr (fun t ht y hy => (he t ht y hy).1.symm))
      (fun _ ht => hu.eikonal pair_energy turn_left left_local left_involves hg (by omega) ht)
  · exact hv.travel symbol_inverse hg (by omega) hj le_rfl hm
      ((h₁ (-1)).congr (fun t ht y hy => (he t ht y hy).2.symm))
      (fun _ ht => hv.eikonal pair_inverse_energy turn_right right_local right_involves hg (by omega) ht)
  intro t ht y hy
  simpa only [one_mul,neg_one_mul] using he t ht y hy

#print axioms Built.remainder
#print axioms actual_prepared
end Helmholtz.P1S5Flow
end
