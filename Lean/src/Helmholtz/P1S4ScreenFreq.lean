import Helmholtz.P1S4FixedRow
import Helmholtz.P1S4ReadRow

/-! Lemma 4.4, C. The Fourier projection with symbol b(x,ξ)
at a fixed observation point x, before spatial truncation.
The row at x agrees with the original left quantization. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Mode Helmholtz.P1S4Rows Helmholtz.P1S4Actual
open Helmholtz.P1S4Resolvent
open scoped Real ComplexConjugate Classical
namespace Helmholtz.P1S4Local

def screen (b : Symbol) (h : ℝ) (x ξ : Plane) := b x ((2*π*h) • ξ)

def FourierAction (s : Plane → ℝ) (B : Op) :=
  ∀ f : State, ∀ᵐ ξ ∂volume, (𝓕 (B f) : State) ξ = (s ξ:ℂ)*(𝓕 f : State) ξ

def multiplierOp (s : Plane → ℝ) : Op :=
  if H : ∃ T, Multiplier s T then H.choose else 0

def projection (b : Symbol) (h : ℝ) (x : Plane) : Op :=
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L multiplierOp (screen b h x) ∘L
    F.toContinuousLinearEquiv.toContinuousLinearMap

variable {b : Symbol} {h : ℝ} {s : Plane → ℝ}

theorem multiply (hc : Continuous s) (hk : HasCompactSupport s) :
    Multiplier s (multiplierOp s) := by
  obtain ⟨B,hB,ha⟩ := P1S4Short.bounded_cutoff hk hc
  obtain ⟨T,hT,_⟩ := multiplier hc.measurable hB.le (by simpa only [Real.norm_eq_abs] using ha)
  have H : ∃ T, Multiplier s T := ⟨T,hT⟩
  rw [multiplierOp,dif_pos H]
  exact H.choose_spec

theorem regular_screen (hb : Pure b) (hh : 0 < h) (x : Plane) :
    Continuous (screen b h x) ∧ HasCompactSupport (screen b h x) := by
  obtain ⟨A,R,hr⟩ := budget hb.smooth hb.compact
  refine ⟨hb.smooth.continuous.comp (show Continuous (fun ξ : Plane =>
    (x,(2*π*h) • ξ)) by fun_prop),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R/h))
  intro ξ hξ
  by_contra hn
  have he := hr.vanish hh x ξ hn
  rw [value] at he
  have hm : mode x ξ ≠ 0 := by rw [← norm_ne_zero_iff,mode_norm]; norm_num
  exact hξ (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm))

theorem projection_action (hb : Pure b) (hh : 0 < h) (x : Plane) :
    FourierAction (screen b h x) (projection b h x) := by
  obtain ⟨hc,hk⟩ := regular_screen hb hh x
  intro f
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  have he : 𝓕 (projection b h x f) = multiplierOp (screen b h x) (𝓕 f) := F.apply_symm_apply _
  rw [he]
  exact multiply hc hk _

#print axioms multiply
#print axioms regular_screen
#print axioms projection_action
end Helmholtz.P1S4Local
end
