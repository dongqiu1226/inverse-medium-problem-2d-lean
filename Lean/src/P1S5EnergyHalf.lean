import P1S5EnergyMap

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3102–3112.
The interpolated half iterate and its inverse preserve the next
energy coefficient. Integer iterates and arbitrary interpolated
values use exactly the same finite angular reserve.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

variable {F : Family}

theorem EnergyMap.half (hf : EnergyMap F)
    (hk : ∀ a, killed (F a) (fun i => order i + 1)) (w : ℂ) :
    EnergyMap (halfIter F w) := by
  refine ⟨hf.1.half w,hf.2.1.half w,?_⟩
  intro z a x D m ha hi hx hm hl n hn t
  have hp := half_trace_poly hf.1 ha.1 hx.1 (hn.trans hm) t
  refine congrFun (hp.ext_nat (isPolynomial.const (traceC x z t n)) ?_) w
  intro j
  have he : halfIter F (j:ℂ) = fun b => (F b)^[j] := by
    funext b y
    exact orbit_nat (hk b) y j
  rw [he]
  exact (hf.iter j).2.2 ha hi hx hm hl n hn t

theorem joint_energy :
    EnergyMap (fun a x => action a (action (barData a) x)) :=
  action_energy.comp action_energy.bar

theorem joint_killed (a : GeneratorData) :
    killed (fun x => action a (action (barData a) x)) (fun i => order i + 1) :=
  ((action_tri a).comp (action_tri (barData a))).nilpotent

theorem pair_energy : EnergyMap (fun a => pairAction a) :=
  (joint_energy.half joint_killed (1/2)).comp inverse_energy.bar

theorem pair_inverse_energy : EnergyMap (fun a => (pairAction a).symm) :=
  action_energy.bar.comp (joint_energy.half joint_killed (-(1/2)))

#print axioms EnergyMap.half
#print axioms joint_energy
#print axioms joint_killed
#print axioms pair_energy
#print axioms pair_inverse_energy
end Helmholtz.P1S5Flow
end
