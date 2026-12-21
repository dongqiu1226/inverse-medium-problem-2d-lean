import Helmholtz.P1S4Lifted
import Helmholtz.P1S4PacketBound
import Helmholtz.P1S4Ray

/-! Lemma 4.4, C. The representative of the actual cutoff is
a scaled packet. Its norm is bounded separately from the moment. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Embed Helmholtz.P1S4Centered
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R h : ℝ}

def packet (hb : Budget (lift b) A R) (hh : 0 < h) : Plane → State :=
  row hb.smooth h (div_pos hb.radius hh)

theorem conjugate (p ξ : Plane) :
    conj (P1S4Mode.mode p ξ) = phase p ξ := by
  rw [phase_eq,P1S4Mode.mode_eq,P1S4Mode.mode_eq,inner_neg_left,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem packet_value (hb : Budget (lift b) A R) (hh : 0 < h) (p : Plane) :
    ∀ᵐ ξ ∂volume, (𝓕 (packet hb hh p) : State) ξ =
      phase p ξ * (b p ((2*π*h) • ξ):ℂ) := by
  rw [packet,row,Function.comp_apply,ray_eq]
  filter_upwards [image_ae _] with ξ hξ
  rw [hξ,← conjugate,← Complex.conj_ofReal (b p _),← map_mul]
  change _ = conj (value (lift b) h p ξ)
  by_cases hξ' : ξ ∈ Ball (R/h)
  · simp only [P1S4Embed.extend,dif_pos hξ',P1S4Bundle.bundle_apply]
  simp only [P1S4Embed.extend,dif_neg hξ',hb.vanish hh p ξ hξ',map_zero]

theorem packet_scaled (hb : Budget (lift b) A R) (hh : 0 < h) (p : Plane) :
    Scaled p h (2*π*R) A (packet hb hh p) :=
  ⟨_,slice hb p,support_slice hb p,packet_value hb hh p⟩

theorem packet_norm (hb : Budget (lift b) A R) (hh : 0 < h) (p : Plane) :
    ‖packet hb hh p‖ ≤ A*R*Real.sqrt P1S4Mean.unitArea/h := by
  have hu := hb.uniform hh (packet hb hh p) p
  rw [← represent hb hh] at hu
  change ‖inner ℂ (packet hb hh p) (packet hb hh p)‖ ≤ _ at hu
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _),sq] at hu
  rcases (norm_nonneg (packet hb hh p)).eq_or_lt with h₀|h₀
  · rw [← h₀]
    have := hb.radius
    have := hb.pos
    positivity
  exact le_of_mul_le_mul_right hu h₀

#print axioms conjugate
#print axioms packet_value
#print axioms packet_scaled
#print axioms packet_norm
end Helmholtz.P1S4Actual
end
