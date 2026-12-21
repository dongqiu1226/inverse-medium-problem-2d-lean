import P1S5Tails
import P1S5StripEqual
import Helmholtz.P1Exterior

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157.
ExteriorJets for the actual two eikonal metrics. All constants
remain uniform when a single larger cost is chosen afterwards.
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

open Helmholtz.P1Stretch
variable {C : ℝ} {V : ListField}

def ExteriorControl (c m : ℝ) (J : ℕ) (μ ν : ℝ → MetricJet) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ C : ℝ, A ≤ C → ∀ h ∈ Ioc 0 1,
    tailBound m C h (J-1) (μ h) ∧ tailBound m C h (J-1) (ν h) ∧
    ExteriorJets c C h J (μ h) (ν h)

theorem exterior_control (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hg : ConeDecay G c D) (hc : 0 < c) (hd : 7*J+10 ≤ D) (hm : 5 ≤ m) :
    ExteriorControl c m J (metric U) (metric V) := by
  obtain ⟨A,hA,ha⟩ := hu.tails symbol_pair hg hd hm
  obtain ⟨R,hR,hr⟩ := hv.tails symbol_inverse hg hd hm
  refine ⟨A+R,by positivity,?_⟩
  intro K hk h hh
  have hp := hh.1
  have ha' : A ≤ K := by linarith
  have hr' : R ≤ K := by linarith
  refine ⟨?_,?_,?_⟩
  · intro z hz j hj
    exact ((ha h hh).1 z hz j hj).trans (mul_le_mul_of_nonneg_right ha' (by positivity))
  · intro z hz j hj
    exact ((hr h hh).1 z hz j hj).trans (mul_le_mul_of_nonneg_right hr' (by positivity))
  intro z hz j hj
  refine ⟨fun he => strip_equal hu hv hg hc hd hh (by linarith) he (by omega),?_⟩
  intro he
  exact ⟨((ha h hh).2 z hz he j hj).trans (mul_le_mul_of_nonneg_right ha' (by positivity)),
    ((hr h hh).2 z hz he j hj).trans (mul_le_mul_of_nonneg_right hr' (by positivity))⟩

#print axioms exterior_control
end Helmholtz.P1S5Flow
end
