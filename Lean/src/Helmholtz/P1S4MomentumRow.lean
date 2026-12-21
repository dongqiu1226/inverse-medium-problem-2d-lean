import Helmholtz.P1S4MaskMass
import Helmholtz.P1S4SymbolTail

/-! Lemma 4.4, C. Momentum slices of a physical cutoff;
identify the input row almost everywhere with its scaled
Schwartz kernel in the spatial variable. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open scoped Real SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {h : ℝ}

def exchange (b : Symbol) (ξ y : Plane) := b y ξ

theorem Pure.exchange (hb : Pure b) : Pure (P1S4Actual.exchange b) := by
  refine ⟨hb.smooth.comp (contDiff_snd.prodMk contDiff_fst),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (hb.compact.isCompact.image (continuous_snd.prodMk continuous_fst))
  rintro ⟨x,y⟩ hx
  exact ⟨(y,x),subset_tsupport _ hx,rfl⟩

theorem Pure.fixed_ae (hb : Pure b) (hh : 0 < h) (y : Plane) :
    ⇑(fixedRow b h y) =ᵐ[volume] (fun z =>
      conj (row (mask (hb.exchange.sectionAt y) h) y z)) := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  let β := hb.exchange.sectionAt y
  have hβ (ξ) : conj (β ξ) = β ξ := Complex.conj_ofReal _
  rw [fixed_row ht hh]
  have hi : Integrable (fun ξ => conj (mode y ξ) * mask β h ξ) := by
    have hc : Continuous (fun ξ => mode y ξ) :=
      mode_continuous.comp (continuous_const.prodMk continuous_id)
    exact (mass hh β).1.norm.mono'
      (hc.star.aestronglyMeasurable.mul (mass hh β).1.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by simp [mode_norm])
  have he : ⇑(𝓕 (packet ht hh y) : State) =ᵐ[volume] (fun ξ =>
      conj (mode y ξ) * mask β h ξ) := by
    filter_upwards [packet_value ht hh y] with ξ hξ
    rw [hξ,conjugate]
    rfl
  have hm := P1Quarter.inverse_rep _ (hi.congr he.symm)
  rw [fourierInv_fourier_eq] at hm
  filter_upwards [hm] with z hz
  rw [hz,row_symm hβ,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,row]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [hξ]
  simp only [Circle.smul_def,smul_eq_mul,inner_neg_right,neg_neg,real_inner_comm z]
  change mode z ξ * (conj (mode y ξ) * mask β h ξ) = mode (z-y) ξ * mask β h ξ
  rw [← mul_assoc,mul_comm (mode z ξ),difference]

#print axioms Pure.exchange
#print axioms Pure.fixed_ae
end Helmholtz.P1S4Actual
end
