import Helmholtz.P1S4GreenIff

/-! Lemma 4.4, lines 1014–1034, C. Compare medium resolvents
by placing both coefficient differences on the reference state
and its free resolvent. No operator norm smallness is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Resolvent

variable {h C : ℝ} {K P : Op}

theorem Free.unique (hk : Free C h K) (hp : Free C h P) : K = P := by
  ext f : 1
  apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
  apply Lp.ext
  filter_upwards [hk f,hp f] with ξ h₁ h₂ using h₁.trans h₂.symm

namespace Model
variable {m n : Plane → ℝ} {c : ℝ} (L : Model m h c C) (N : Model n h c C)

def reference (f : State) := N.R (N.M f)
def error (f : State) := (L.M - N.M) f + (L.V - N.V) (N.reference f)

theorem green_diff (f g : State) :
    L.R f - N.R g = L.R (f-g + (L.V-N.V) (N.R g)) := by
  have h₁ := (L.green_iff _ _).mp (rfl : L.R f = L.R f)
  have h₂ := (N.green_iff _ _).mp (rfl : N.R g = N.R g)
  rw [N.action.unique L.action] at h₂
  symm
  apply (L.green_iff _ _).mpr
  rw [show f - g + (L.V - N.V) (N.R g) + L.V (L.R f - N.R g) =
      (f + L.V (L.R f)) - (g + N.V (N.R g)) by
      rw [sub_apply,map_sub]; abel,map_sub,h₁,h₂]

theorem difference (f : State) :
    L.J f - N.J f = L.M (L.R (L.error N f)) + (L.M-N.M) (N.reference f) := by
  change L.M (L.R (L.M f)) - N.M (N.R (N.M f)) = _
  rw [error,reference,sub_apply,← L.green_diff N,map_sub,sub_apply]
  abel

#print axioms green_diff
#print axioms difference
end Model
#print axioms Free.unique
end Helmholtz.P1S4Resolvent
end
