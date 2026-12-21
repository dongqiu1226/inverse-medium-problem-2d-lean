import Helmholtz.P1S4ScreenFreq

/-! Lemma 4.4, C. Exact Fourier transform of every row
of the frozen-position Fourier multiplier. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Mode Helmholtz.P1S4Rows Helmholtz.P1S4Actual
open Helmholtz.P1S4Resolvent
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Local

variable {b : Symbol} {h : ℝ}

theorem section_row (hb : Pure b) (hh : 0 < h) (x : Plane) :
    ∃ u : Plane → State, Continuous u ∧
    (∀ f : State, ⇑(projection b h x f) =ᵐ[volume] fun z => inner ℂ (u z) f) ∧
    (∀ z, ∀ᵐ ξ ∂volume, (𝓕 (u z) : State) ξ = conj (mode z ξ) * (screen b h x ξ:ℂ)) ∧
    u x = fixedRow b h x := by
  obtain ⟨hc,hk⟩ := regular_screen hb hh x
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let a := fun ξ => (screen b h x ξ:ℂ)
  have ha : Continuous a := Complex.continuous_ofReal.comp hc
  have hA : MemLp a 2 volume := ha.memLp_of_hasCompactSupport (hk.comp_left Complex.ofReal_zero)
  let u := fun z => F.symm (P1S4Resolvent.packet ha hA z)
  have he (z) : ∀ᵐ ξ ∂volume, (𝓕 (u z) : State) ξ = conj (mode z ξ) * (screen b h x ξ:ℂ) := by
    rw [show 𝓕 (u z) = P1S4Resolvent.packet ha hA z from F.apply_symm_apply _]
    filter_upwards [packet_ae ha hA z] with ξ hξ
    rw [hξ,amplitude,map_mul]
    simp [a]
  refine ⟨u,F.symm.continuous.comp (packet_cont ha hA),?_,he,?_⟩
  · intro f
    have h₁ := projection_action hb hh x f
    have hi : Integrable (⇑(𝓕 (projection b h x f) : State)) :=
      (hA.integrable_mul (Lp.memLp (𝓕 f : State))).congr (by
        filter_upwards [h₁] with ξ hξ using hξ.symm)
    have hinv := P1Quarter.inverse_rep (𝓕 (projection b h x f)) hi
    rw [fourierInv_fourier_eq] at hinv
    filter_upwards [hinv] with z hz
    rw [hz,modulation ha hA _ f h₁,← Lp.inner_fourier_eq (u z)]
    exact congrArg (fun v => inner ℂ v (𝓕 f : State)) (F.apply_symm_apply _).symm
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  rw [fixed_row ht hh]
  apply F.injective
  change (𝓕 (u x) : State) = 𝓕 (P1S4Actual.packet ht hh x)
  apply Lp.ext
  filter_upwards [he x,packet_value ht hh x] with ξ hξ hξ'
  rw [hξ,hξ',conjugate]
  rfl

#print axioms section_row
end Helmholtz.P1S4Local
end
