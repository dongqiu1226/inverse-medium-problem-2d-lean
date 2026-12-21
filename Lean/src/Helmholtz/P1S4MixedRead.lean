import Helmholtz.P1S4HalfModel
import Helmholtz.P1S4ReadKernel
import Helmholtz.P1S4KernelRows

/-! Lemmas 4.2 and 4.4, C. A kernel with distinct continuous
left and right rows. The modulus is measured directly on h r²
balls, so the lifting from L² tests is uniform in the spatial scale. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed
open scoped Real ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Resolvent

variable {K D : Op} {u v : Plane → State} {h A B C E F r : ℝ}

theorem Read.mixed (hu : Read K u A) (hv : Read D v B) (L : Op) :
    Continuous (kernel L u v) ∧ Represents (K * L * D†) (kernel L u v) := by
  refine ⟨(hu.continuous.comp continuous_fst).inner (𝕜:=ℂ)
    (L.continuous.comp (hv.continuous.comp continuous_snd)),?_⟩
  intro f _
  filter_upwards [hu.acts (L ((D†) f))] with x hx
  have he : (fun y => inner ℂ (D ((L†) (u x)) y) (f y)) =ᵐ[volume]
      (fun y => kernel L u v (x,y) * f y) := by
    filter_upwards [hv.acts ((L†) (u x))] with y hy
    rw [hy,RCLike.inner_apply,inner_conj_symm,adjoint_inner_left,mul_comm]
    rfl
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (D ((L†) (u x))) f).congr he,?_⟩
  change K (L ((D†) f)) x = _
  rw [hx,← adjoint_inner_left L,adjoint_inner_right D,L2.inner_def]
  exact integral_congr_ae he

theorem Read.variation (hu : Read K u (A/h)) (hv : Read D v (B/h))
    (hu' : Modulus u h E) (hv' : Modulus v h F) {L : Op} (hl : ‖L‖ ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {x y z w : Plane}
    (hx : dist x z ≤ h*r^2) (hy : dist y w ≤ h*r^2) :
    ‖kernel L u v (x,y)-kernel L u v (z,w)‖ ≤ (E*B+A*F)*C*r/h^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (u z) (L (v y))) _).trans ?_
  change ‖inner ℂ (u x) (L (v y)) - inner ℂ (u z) (L (v y))‖ +
    ‖inner ℂ (u z) (L (v y)) - inner ℂ (u z) (L (v w))‖ ≤ _
  rw [← inner_sub_left,← inner_sub_right,← map_sub L]
  refine (add_le_add (P1S4Rows.envelope (hu' r hr hr' _ _ hx) (hv.bound y) hl)
    (P1S4Rows.envelope (hu.bound z) (hv' r hr hr' _ _ hy) hl)).trans_eq ?_
  ring

#print axioms Read.mixed
#print axioms Read.variation
end Helmholtz.P1S4Resolvent
end
