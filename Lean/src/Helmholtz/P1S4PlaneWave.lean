import Helmholtz.P1S4SymbolTail
import Helmholtz.P1S4Ends

/-! Lemma 4.7, C. A Fourier mask on the output of a single
modulated slice. Its error is governed by a translated tail on
the complement of the plateau, uniformly in the carrier. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open Helmholtz.P1Short
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {β : 𝓢(Plane,ℂ)} {δ h : ℝ}

def carrier (b : Symbol) (h : ℝ) (ξ x : Plane) :=
  P1S4Rows.value (lift b) h x ξ

def Plateau (b : Symbol) (β : 𝓢(Plane,ℂ)) (δ : ℝ) : Prop :=
  ∀ p ξ ζ, b p ξ ≠ 0 → ‖ζ-ξ‖ ≤ 2*π*δ → β ζ = 1

theorem shifted (b : Symbol) (h : ℝ) (ξ η : Plane) :
    𝓕 (carrier b h ξ) η = 𝓕 (base b ((2*π*h) • ξ)) (η-ξ) := by
  rw [Real.fourier_eq,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [carrier,P1S4Rows.value,mode,base,inner_sub_right,
    show -(inner ℝ x η - inner ℝ x ξ) = -inner ℝ x η + inner ℝ x ξ by abel,
    AddChar.map_add_eq_mul,Circle.smul_def,Circle.coe_mul,smul_eq_mul,mul_assoc]

theorem carrier_info (hb : Pure b) (h : ℝ) (ξ : Plane) :
    Continuous (carrier b h ξ) ∧ Integrable (carrier b h ξ) ∧ Integrable (𝓕 (carrier b h ξ)) := by
  have hc : Continuous (carrier b h ξ) := (mode_continuous.comp
    (show Continuous (fun x : Plane => (x,ξ)) by fun_prop)).mul
    (hb.base_smooth _).continuous
  refine ⟨hc,hc.integrable_of_hasCompactSupport ((hb.base_compact _).mul_left),?_⟩
  have he : 𝓕 (carrier b h ξ) = (fun y => 𝓕 (base b ((2*π*h) • ξ)) (y-ξ)) :=
    funext (shifted _ _ _)
  rw [he]
  exact (𝓕 (hb.sectionAt ((2*π*h) • ξ))).integrable.comp_sub_right ξ

theorem Plateau.local_eq (hg : Plateau b β δ) (hh : 0 < h) (ξ η : Plane)
    (he : ‖η-ξ‖ ≤ δ/h) :
    mask β h η * 𝓕 (carrier b h ξ) η = 𝓕 (carrier b h ξ) η := by
  by_cases hn : ∃ p, b p ((2*π*h) • ξ) ≠ 0
  · obtain ⟨p,hp⟩ := hn
    have hm : mask β h η = 1 := by
      apply hg p _ _ hp
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hh).mp he) (by positivity)
    rw [hm,one_mul]
  push Not at hn
  have hz : carrier b h ξ = 0 := by funext x; simp [carrier,P1S4Rows.value,lift,hn]
  simp [hz,Real.fourier_eq]

#print axioms shifted
#print axioms carrier_info
#print axioms Plateau.local_eq
end Helmholtz.P1S4Actual
end
