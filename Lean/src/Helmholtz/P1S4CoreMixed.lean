import Helmholtz.P1S4MixedRead
import Helmholtz.P1S4Paired

/-! Lemma 4.4, C. Evaluation of the canonical row by a
resolvent at the input and a frozen-position Fourier filter
at the output. The factor h² is retained in this equality. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Embed Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Profile
open scoped Real ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Local

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}
    {D : Op} {v : Plane → State} {B h t : ℝ}

theorem integral_row (hv : Read D v B) (L : Op) (f w : State) :
    Integrable (fun y => inner ℂ w (L (v y)) * f y) ∧
    (∫ y, inner ℂ w (L (v y)) * f y) = inner ℂ w (L ((D†) f)) := by
  have he : (fun y => inner ℂ (D ((L†) w) y) (f y)) =ᵐ[volume]
      (fun y => inner ℂ w (L (v y)) * f y) := by
    filter_upwards [hv.acts ((L†) w)] with y hy
    rw [hy,RCLike.inner_apply,inner_conj_symm,adjoint_inner_left,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (D ((L†) w)) f).congr he,?_⟩
  rw [← integral_congr_ae he,← adjoint_inner_left L,adjoint_inner_right D,L2.inner_def]

theorem core_mixed (hb : Pure b) (hh : 0 < h)
    (hd : Decodes b χ (resolvent (m h) h) h (core m b χ h))
    (hc : ContinuousThree (core m b χ h)) (hv : Read D v B) {L : Op}
    (he : operator m χ h (h*tau t) = L * D†) (x y : Plane) :
    core m b χ h x y t = (h:ℂ)^2 * inner ℂ (fixedRow b h x) (L (v y)) := by
  apply sub_eq_zero.mp
  let w := fixedRow b h x
  have hp : Continuous (fun y => inner ℂ w (L (v y))) :=
    continuous_const.inner (𝕜:=ℂ) (L.continuous.comp hv.continuous)
  refine test_zero ((hc.row x t).sub (continuous_const.mul hp)) ?_ y
  intro f
  obtain ⟨hi,h₁⟩ := hd x t f
  obtain ⟨hj,h₂⟩ := integral_row hv L f w
  change Integrable (fun z => (core m b χ h x z t -
    (h:ℂ)^2 * inner ℂ w (L (v z))) * f z) ∧ (∫ z, (core m b χ h x z t -
    (h:ℂ)^2 * inner ℂ w (L (v z))) * f z) = 0
  simp only [sub_mul,mul_assoc]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),h₁,integral_const_mul,h₂,
    ← hb.pairs hh]
  change (h:ℂ)^2 * inner ℂ w (operator m χ h (h*tau t) f) - _ = 0
  rw [he]
  exact sub_self _

#print axioms integral_row
#print axioms core_mixed
end Helmholtz.P1S4Local
end
