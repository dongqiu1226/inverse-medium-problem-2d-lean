import NextA1Rows
import Helmholtz.P1S4GainPaired

/-!
Telescope the two normalized fields before integration. One tested
factor gives the gain in h, and the other is a bounded multiplier.
Only the positive-time paired row and negative-time restricted row
need pointwise estimates.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.P1ShortJoin (Term)

variable {S T h C D A Z : ℝ} {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ}
    {l : Plane → ℝ} {b d L N : Symbol} {F G P Q : Plane → ℂ}

theorem Tested.mul_right (ht : Tested F C) (hc : 0 ≤ C)
    (hg : Continuous G) (hd : 0 ≤ D) (hm : ∀ y, ‖G y‖ ≤ D) :
    Tested (fun y => F y * G y) (C*D) := by
  intro f
  obtain ⟨w,hw,hn⟩ := multiply_signal hg hd hm f
  have he : (fun y => F y * w y) =ᵐ[volume] fun y => F y * G y * f y := by
    filter_upwards [hw] with y hy
    rw [hy,mul_assoc]
  refine ⟨(ht w).1.congr he,?_⟩
  rw [← integral_congr_ae he,mul_assoc]
  exact (ht w).2.trans (mul_le_mul_of_nonneg_left hn hc)

theorem Tested.add (hf : Tested F C) (hg : Tested G D) :
    Tested (fun y => F y + G y) (C+D) := by
  intro f
  simp only [add_mul]
  refine ⟨(hf f).1.add (hg f).1,?_⟩
  rw [integral_add (hf f).1 (hg f).1]
  exact (norm_add_le _ _).trans (add_le_add (hf f).2 (hg f).2)

theorem multiply_error (hf : Tested (fun y => F y - P y) C)
    (hg : Tested (fun y => G y - Q y) D) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg' : Continuous G) (hp : Continuous P) (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hg'' : ∀ y, ‖G y‖ ≤ A) (hp' : ∀ y, ‖P y‖ ≤ Z) :
    Tested (fun y => F y * G y - P y * Q y) (C*A+D*Z) := by
  rw [show (fun y => F y * G y - P y * Q y) =
    (fun y => (F y-P y)*G y + (G y-Q y)*P y) by funext;ring]
  exact (hf.mul_right hc hg' ha hg'').add (hg.mul_right hd hp hz hp')

def restrictedRow (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (l : Plane → ℝ)
    (σ : ℝ → ℝ) : Term :=
  twist σ (fun z => (l z:ℂ)) (core m b χ)

def pairedRow (m : ℝ → Plane → ℝ) (b L : Symbol) (χ : ℝ → ℝ) (l : Plane → ℝ)
    (σ : ℝ → ℝ) : Term :=
  paired m b (trim l L) χ σ

theorem product_gain (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hd : Pure d) (hL : Pure L) (hN : Pure N)
    (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S) (hs' : ∀ x ∈ footprint d, ‖x‖+1 ≤ S)
    (hl : plateau l (3/2) 2) (hw : Broad m χ T S L) (hw' : Broad n χ T S N) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      |2*π*(h*t)| ≤ T → ∀ x, Tested (fun y =>
        restrictedRow m b χ l id h x y t * restrictedRow n d χ l Neg.neg h x y t -
        pairedRow m b L χ l id h x y t * pairedRow n d N χ l Neg.neg h x y t)
        (D*h^(k+2)) := by
  have hc := Complex.continuous_ofReal.comp hl.1.continuous
  have hneg : Continuous (Neg.neg : ℝ → ℝ) := continuous_id.neg
  have he := Late.trim_pure hl.1 hL
  have hf := core_freezing hn H hd
  obtain ⟨U,hU,hu⟩ := twist_bound hf.2.1 hc (mask_compact hl) Neg.neg
  obtain ⟨V,hV,hv⟩ := paired_bound m hb he H
  obtain ⟨A,hA,ha⟩ := row_gain hm H hb hL hs hl hw k
  obtain ⟨Z,hZ,hz⟩ := row_gain hn H hd hN hs' hl hw' k
  refine ⟨A*U+Z*V,by positivity,?_⟩
  filter_upwards [hu,hv,ha,hz,self_mem_nhdsWithin,hf.1.continuous hc hneg,
    paired_cont hm H hb he continuous_id] with s hu hv ha hz h₀ h₁ h₂ t ht x
  have hh : 0 < s := h₀
  have ht₁ : |s*tau (id t)| ≤ T := by
    rwa [show s*tau (id t) = 2*π*(s*t) by unfold tau;simp only [id_eq];ring]
  have ht₂ : |s*tau (-t)| ≤ T := by
    rwa [show s*tau (-t) = -(2*π*(s*t)) by unfold tau;ring,abs_neg]
  rw [show (A*U+Z*V)*s^(k+2) =
    s^2*(A*s^k)*U+s^2*(Z*s^k)*V by rw [pow_add];ring]
  exact multiply_error (ha id t ht₁ x) (hz Neg.neg t ht₂ x) (by positivity) (by positivity)
    (h₁.row x t) (h₂.row x t) hU.le hV.le (fun y => hu x y t) (fun y => hv x y t)

end Helmholtz.Nontrapping.ShellGain.Early
end
