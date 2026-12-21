import P1S5MetricRate
import P1S5PhaseRegular
import Helmholtz.P1S5MetricPolynomial

/-!
Class C. Lemma 5.9, source/main.tex 3086–3118, 3171–3218.
TravelInput includes joint angular and spatial smoothness, not merely
separate smoothness. Reserve three extra coefficients to obtain it.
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

variable {L : ℕ}

theorem Built.travel (hu : Built G κ m B L F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*L+(J+3+1)+2)+L+4 ≤ D)
    (hj : 1 ≤ J) (hl : J+3 ≤ L) (hm : 5 ≤ m)
    (h₁ : Rate (J+3) m (fun h => metric U h 1))
    (he : ∀ h ∈ Ioc 0 1, Eikonal (metric U h) (phase U h) L) :
    TravelInput J m (metric U) (phase U) := by
  have ht := metric_polynomial J (μ:=metric U) (metric_base U)
    (fun j hj' => hu.divided_rate hf hg hd hm h₁ (hj'.trans (show J ≤ L by omega)))
  obtain ⟨C,hC,hc⟩ := ht.uniform
  refine ⟨hj,hm,C,1,hC,zero_lt_one,?_⟩
  intro h hh
  have hh' : h ∈ Ioc 0 1 := ⟨hh.1,hh.2.le⟩
  refine ⟨?_,fun z _ t => rfl,fun j hj' => he h hh' j (by omega),?_⟩
  · intro j hj'
    have hL : j ≤ L := by omega
    refine ⟨?_,hu.phase_smooth hf hg (by omega) hL hl hh',fun z _ => phase_periodic U h j z⟩
    intro z hz
    by_cases hj0 : j = 0
    · subst j
      simp only [show metric U h 0 = fun _ => 1 from funext (metric_base U h)]
      exact contDiffWithinAt_const
    have hz' : ‖z‖ < 1 := lt_trans (mem_ball_zero_iff.mp hz) (by norm_num)
    exact ((hu.metric_rate hf hg hd hL (by omega)).1 h hh' z hz').contDiffWithinAt
  intro i hi j hj' z hz t ht
  exact hc h hh' i (by omega) j (by omega) z
    (lt_trans (mem_ball_zero_iff.mp hz) (by norm_num)) t ht

#print axioms Built.travel
end Helmholtz.P1S5Flow
end
