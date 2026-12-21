import NextA1Realize
import HourShortAction
import HourGramFields

/-!
The principal part of the short branch, in the angular convention of
§4.4 and the cyclic convention of the project Fourier transform.
The multiplier is in the right spatial variable. The equality below
holds on the full signal space, since this multiplier has compact
support even when the argument of the operator does not.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open MeasureTheory Set Filter LongChain
open scoped Real Topology ContDiff
open EscapeGraph (integralRep)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (cutoff_l1 footprint)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual (quantization principal_quantization)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.Interfaces (Smoothing)

variable {h r R c : ℝ} {b d a : Symbol} {χ : ℝ → ℝ}
  {m n : ℝ → Plane → ℝ} {u v : Plane → ℝ} {L : Plane → ℂ} {Q : Op}

def symbolKernel (a : Symbol) (h : ℝ) (x y : Plane) :=
  Arc.physical (fun ζ => (a x ζ : ℂ)) h (x-y)

theorem row_eq (a : Symbol) (h : ℝ) (x y : Plane) :
    P1S4Mode.row (P1S4Quantize.scaled a h x) x y = symbolKernel a h x y := rfl

theorem cut_action (hh : 0 < h) (ha : ∀ x, Integrable (fun ξ => (a x ξ:ℂ)))
    (hl : HasCompactSupport L) (hq : Quantized a h L Q) :
    integralRep Q (fun x y => symbolKernel a h x y * L y) := by
  intro f
  obtain ⟨g,hg,he⟩ := hq f
  have hi : Integrable (fun y => g y) := by
    apply cutoff_l1 hl.isCompact
    filter_upwards [hg] with y hy hz
    rw [hy,image_eq_zero_of_notMem_tsupport hz,zero_mul]
  filter_upwards [he] with x hx
  have hp : 0 < 2*π*h := by positivity
  have hu : Integrable (P1S4Quantize.scaled a h x) := (ha x).comp_smul hp.ne'
  obtain ⟨ht,hf⟩ := P1S4Mode.physical x hu g hi
  have hrow : (fun y => P1S4Mode.row (P1S4Quantize.scaled a h x) x y * g y) =ᵐ[volume]
      (fun y => symbolKernel a h x y * L y * f y) := by
    filter_upwards [hg] with y hy
    rw [hy,row_eq,mul_assoc]
  exact ⟨ht.congr hrow,hx.trans (hf.trans (integral_congr_ae hrow))⟩

theorem symbol_zero {x : Plane} (hx : x ∉ footprint b) (u v : Plane → ℝ)
    (d : Symbol) (χ : ℝ → ℝ) (ξ : Plane) :
    principal u v b d χ x ξ = 0 := by
  have hz (p : Plane) : b x p = 0 := by
    by_contra h
    exact hx ⟨(x,p),subset_tsupport _ h,rfl⟩
  simp [ShortSymbol.principal,ShortSymbol.density,hz]

theorem leading_zero {x : Plane} (hx : x ∉ footprint b) (u v : Plane → ℝ)
    (d : Symbol) (χ : ℝ → ℝ) (h : ℝ) (y : Plane) :
    symbolKernel (principal u v b d χ) h x y = 0 := by
  simp [symbolKernel,Arc.physical,EscapeGraph.inverseIntegral,symbol_zero hx]

theorem joint_symbol (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ r R c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Continuous (Function.uncurry (principal (m h) (n h) b d χ)) := by
  obtain ⟨_,_,hu,_,h₁⟩ := hm.1
  obtain ⟨_,_,hv,_,h₂⟩ := hn.1
  filter_upwards [h₁,h₂] with s hs ht
  exact P1S4Representation.continuous_symbol hw hs.1.continuous ht.1.continuous
    (fun x => hu.trans_le (hs.2 x).1) (fun x => hv.trans_le (ht.2 x).1)

theorem leading_action (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ r R c)
    (hl : Continuous L) (hk : HasCompactSupport L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      integralRep (quantization L h (principal (m h) (n h) b d χ))
        (fun x y => symbolKernel (principal (m h) (n h) b d χ) h x y * L y) := by
  filter_upwards [self_mem_nhdsWithin,joint_symbol hm hn hw,
    principal_quantization hm hn hw hl hk] with s hh hs ht
  exact cut_action hh (P1S4Representation.rows hw hs) hk ht

end Helmholtz.Nontrapping.ShellGain.Early
end
