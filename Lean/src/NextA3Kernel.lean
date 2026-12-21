import HourAClosure
import HourDiskSymbol
import ScLongPair
import ScLongLeak

/-! §4.8. Place the spatial plateau into the left variable of the two
input symbols. This is exact with the specified left quantization.
The kernel and the operator below use the same spectral cutoff, and
the time integral is in physical units. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter
open scoped Topology Real ContDiff InnerProduct ComplexConjugate
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.P1S4Actual (Pure fixedRow physical integralOp two lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Rows (series value)
open Helmholtz.P1S4Actual (tau)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)

def kernel (h T : ℝ) («ω» α : ℝ → ℝ) (l : Plane → ℝ) (W V : Kernel) (x y : Plane) :=
  piece h T (longWeight «ω» α) W V x y * ((l y : ℂ)^2)

def lateOp (m n : ℝ → Plane → ℝ) (B D L N : Symbol) (χ «ω» α : ℝ → ℝ)
    (l : Plane → ℝ) :=
  integralOp (two m n B D (trim l L) (trim l N) χ (cyclic (longWeight «ω» α)))

variable {m n : ℝ → Plane → ℝ} {B D L N : Symbol} {χ «ω» α : ℝ → ℝ}
    {l : Plane → ℝ} {h T : ℝ}

theorem trim_pure (hl : ContDiff ℝ ∞ l) (hL : Pure L) : Pure (trim l L) := by
  have he : Function.uncurry (trim l L) = (l ∘ Prod.fst) * Function.uncurry L := rfl
  constructor
  · rw [he]
    exact (hl.comp contDiff_fst).mul hL.smooth
  rw [he]
  exact hL.compact.mul_left

theorem trim_row (hl : ContDiff ℝ ∞ l) (hL : Pure L) (hh : 0 < h) (y : Plane) :
    fixedRow (trim l L) h y = (l y:ℂ) • fixedRow L h y := by
  apply ext_inner_right ℂ
  intro u
  rw [(trim_pure hl hL).pairs hh,inner_smul_left,Complex.conj_ofReal,hL.pairs hh,
    series,series,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [value,lift,trim,Complex.ofReal_mul]
  ring

theorem trim_field (hl : ContDiff ℝ ∞ l) (hL : Pure L) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (B : Symbol) (χ : ℝ → ℝ) (t : ℝ) (x y : Plane) :
    fieldKernel m B (trim l L) χ h t x y = (l y:ℂ)*fieldKernel m B L χ h t x y := by
  simp only [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,trim_row hl hL hh,
    map_smul,inner_smul_right]

theorem trim_piece (hl : ContDiff ℝ ∞ l) (hL : Pure L) (hN : Pure N) (hh : 0 < h) :
    piece h T (longWeight «ω» α) (fieldKernel m B (trim l L) χ h)
      (fieldKernel n D (trim l N) χ h) =
    kernel h T «ω» α l (fieldKernel m B L χ h) (fieldKernel n D N χ h) := by
  funext x y
  rw [kernel,piece,piece,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [pieceIntegrand,pieceIntegrand,trim_field hl hL hh,trim_field hl hN hh]
  ring

theorem mixed_joint (hm : Smoothing m) (hB : Pure B) (hL : Pure L) (H : Profile χ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), joint (fieldKernel m B L χ h) := by
  filter_upwards [self_mem_nhdsWithin,P1S4Actual.paired_cont hm H hB hL continuous_id]
    with h hh hc
  have hp : 0 < h := hh
  let F := fun z : ℝ × Plane × Plane => (z.2,z.1/(2*π*h))
  have hF : Continuous F := by unfold F; fun_prop
  have he (t : ℝ) : h*tau (t/(2*π*h)) = t := by unfold tau; field_simp
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine (continuous_const (y:=((h:ℂ)^2)⁻¹) |>.mul (hc.comp hF)).congr ?_
  intro z
  simp only [F,Pi.mul_apply,Function.comp_apply,P1S4Actual.paired,id_eq,he,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hn)]
  rfl

theorem mixed_support {S : Set Plane} (hb : Pure B) (hl : Pure L) (hh : 0 < h)
    (hB : footprint B ⊆ S) (hL : footprint L ⊆ S)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    supportedPair S (fieldKernel m B L χ h t) := by
  rintro x y (hx|hy)
  · simp [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,hb.fixed_zero hh (mt (@hB x) hx)]
  simp [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,hl.fixed_zero hh (mt (@hL y) hy)]

theorem realize (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure B) (hd : Pure D) (he : Pure L) (hf : Pure N)
    (hl : ContDiff ℝ ∞ l) (hw : ContDiff ℝ 1 «ω») (ha : ContDiff ℝ 1 α)
    (hs : ∀ t ∉ Icc (-T) T, «ω» t = 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      integralRep (lateOp m n B D L N χ «ω» α l h)
        (kernel h T «ω» α l (fieldKernel m B L χ h) (fieldKernel n D N χ h)) := by
  have hwt : ContDiff ℝ 1 (longWeight «ω» α) :=
    (contDiff_const.sub ha).mul (hw.pow 2)
  have hsup (t : ℝ) (ht : longWeight «ω» α t ≠ 0) : |t| ≤ T := by
    apply abs_le.mpr
    by_contra ht'
    exact ht (by simp [longWeight,hs t ht'])
  filter_upwards [self_mem_nhdsWithin,short_action hm hn H hb hd (trim_pure hl he)
    (trim_pure hl hf) hwt hsup] with h hh hr
  rw [← trim_piece hl he hf hh]
  exact hr

end Helmholtz.Nontrapping.ShellGain.Late
end
