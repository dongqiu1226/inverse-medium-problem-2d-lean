import P1S5Unique

/-!
Class C. Lemma 5.9, source/main.tex 3050–3064.
The two correction phases of either medium are complex conjugates.
The symmetry of the interpolated transformation is used on the
retained jet, not on an unrestricted infinite-order solution.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 1250000

variable {G : Plane → ℂ} {J n q : ℕ} {h κ m B : ℝ} {z : Plane}
    {F : Family} {U : ListField} {x y : Orbit} {a : ℝ → GeneratorData}

theorem left_involves (a : GeneratorData) (x : AngularJet) :
    left a (reflect (left a x)) = reflect x := by
  change pairAction a (reflect (pairAction a x)) = _
  rw [(pair_identities a).1 x,Equiv.apply_symm_apply]

theorem right_involves (a : GeneratorData) (x : AngularJet) :
    right a (reflect (right a x)) = reflect x := by
  have he := (pair_identities a).1 ((pairAction a).symm x)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

theorem Solves.reflected (hu : Solves F a J x y) (hl : Local F)
    (he : ∀ a x, F a (reflect (F a x)) = reflect x) :
    Solves F a J (fun t => reflect (y t)) (fun t => reflect (x t)) := by
  refine ⟨hu.2.1.reflected,hu.1.reflected,?_⟩
  intro θ
  have hh := (hu.2.2 θ).reflected.map hl (a θ)
  rw [he] at hh
  exact hh.symm

theorem Built.reality (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (he : ∀ a x, F a (reflect (F a x)) = reflect x)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hn : n < J) (hq : q ≤ retained J n) (θ : ℝ) :
    iteratedDeriv q (negative U h (n+1) z) θ = conj (iteratedDeriv q (phase U h (n+1) z) θ) := by
  have hs := hu.solves hf hl hh hz
  exact (Solves.unique hl hs (hs.reflected hl he) θ).1 n hn q hq

#print axioms left_involves
#print axioms right_involves
#print axioms Solves.reflected
#print axioms Built.reality
end Helmholtz.P1S5Flow
end
