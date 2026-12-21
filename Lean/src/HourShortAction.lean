import ScGramRelative
import WFA3CommonWindow

/- Lemma 4.4 to Lemma 4.6. The short parametrix uses cyclic frequency
s and a factor h² in each field. Stone's product uses physical time
t = 2π h s. Keep these two normalizations separate up to the integral. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1ShortJoin (integrated)
open Helmholtz.P1S4Short (cut)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.WFA3 (LocalShort)

def fieldKernel (m : ℝ → Plane → ℝ) (b e : Symbol) (χ : ℝ → ℝ) (h : ℝ) : Kernel :=
  fun t x y => Helmholtz.P1S4Actual.physical m b e χ h t (x,y)

def cyclic (a : ℝ → ℝ) (s : ℝ) : ℂ := a (2*π*s)

variable {m n : ℝ → Plane → ℝ} {χ a «ω» α : ℝ → ℝ} {h T τ : ℝ} {b d e f : Symbol}

theorem cyclic_cont (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (cyclic a) :=
  Complex.ofRealCLM.contDiff.comp (ha.comp (contDiff_const.mul contDiff_id))

theorem cyclic_bound (ha : ∀ t, a t ≠ 0 → |t| ≤ T) (s : ℝ) (hs : cyclic a s ≠ 0) :
    |s| ≤ T/(2*π) := by
  have h := ha (2*π*s) (fun h => hs (by simp [cyclic,h]))
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

theorem cyclic_compact (ha : ∀ t, a t ≠ 0 → |t| ≤ T) : HasCompactSupport (cyclic a) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(T/(2*π))) (b := T/(2*π)))
  intro s hs
  by_contra hn
  exact hs (abs_le.mp (cyclic_bound ha s hn))

theorem short_integrated (hh : 0 < h) (ha : ∀ t, a t ≠ 0 → |t| ≤ T)
    (m n : ℝ → Plane → ℝ) (b d e f : Symbol) (χ : ℝ → ℝ) (x y : Plane) :
    integrated (two m n b d e f χ (cyclic a)) h (x,y) =
      piece h T a (fieldKernel m b e χ h) (fieldKernel n d f χ h) x y := by
  let W := fieldKernel m b e χ h
  let V := fieldKernel n d f χ h
  let G := pieceIntegrand h a W V x y
  have hz : ∀ t ∉ Icc (-T) T, G t = 0 := by
    intro t ht
    have h₀ : a t = 0 := by
      by_contra hn
      exact ht (abs_le.mp (ha t hn))
    simp [G,pieceIntegrand,h₀]
  have hp : 0 < 2*π*h := by positivity
  have hc : (∫ t, G t) = ((2*π*h:ℝ):ℂ) * ∫ s, G (2*π*h*s) := by
    rw [Measure.integral_comp_mul_left G (2*π*h),abs_of_pos (inv_pos.mpr hp),
      Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  change ((h⁻¹^2:ℝ):ℂ) * (∫ s, two m n b d e f χ (cyclic a) h x y s) =
    ∫ t in Icc (-T) T, G t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,hc,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp only [two,cut,Helmholtz.P1S4Actual.paired,cyclic,id_eq,tau,G,pieceIntegrand,W,V,fieldKernel,Helmholtz.P1S4Actual.physical,
    P1S4Embed.kernel,show h*(2*π*s) = 2*π*h*s by ring,
    show h*(2*π*(-s)) = -(2*π*h*s) by ring,
    show 2*π*(h*s) = 2*π*h*s by ring]
  push_cast
  field_simp
  <;> ring

theorem short_action (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Helmholtz.P1S4Actual.Pure b) (hd : Helmholtz.P1S4Actual.Pure d) (he : Helmholtz.P1S4Actual.Pure e) (hf : Helmholtz.P1S4Actual.Pure f)
    (ha : ContDiff ℝ 1 a) (hs : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), kernelAction (integralOp (two m n b d e f χ (cyclic a)) h)
      (piece h T a (fieldKernel m b e χ h) (fieldKernel n d f χ h)) := by
  filter_upwards [self_mem_nhdsWithin,paired_cont hm H hb he continuous_id,
    paired_cont hn H hd hf (show Continuous (Neg.neg : ℝ → ℝ) from continuous_id.neg),
    paired_support hb he m χ id] with h hh hu hv hp
  have hA := integral_action hh hu hv (cyclic_cont ha).continuous (cyclic_compact hs) hp
  have heq : piece h T a (fieldKernel m b e χ h) (fieldKernel n d f χ h) =
      fun x y => integrated (two m n b d e f χ (cyclic a)) h (x,y) :=
    funext fun x => funext fun y => (short_integrated hh hs m n b d e f χ x y).symm
  rw [heq]
  exact hA

theorem local_short_operator (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Helmholtz.P1S4Actual.Pure b) (hd : Helmholtz.P1S4Actual.Pure d) (he : Helmholtz.P1S4Actual.Pure e) (hf : Helmholtz.P1S4Actual.Pure f)
    (loc : LocalShort m n χ b d τ) (ha : ContDiff ℝ 1 a)
    (hz : a 0 = 1) (hs : ∀ t, a t ≠ 0 → |t| ≤ T)
    (ht : ∀ t, a t ≠ 0 → |t| ≤ 2*π*τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Q : Op,
      kernelAction Q (piece h T a (fieldKernel m b e χ h) (fieldKernel n d f χ h)) ∧ ‖Q‖ ≤ K := by
  have hτ (s : ℝ) (h : cyclic a s ≠ 0) : |s| ≤ τ := by
    have hh := cyclic_bound ht s h
    rwa [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hh
  have goal := loc e f he hf (fun _ => 0) continuous_const HasCompactSupport.zero
    (cyclic a) (cyclic_cont ha) (cyclic_compact hs) (by simp [cyclic,hz]) hτ
  obtain ⟨K,hK,h⟩ := goal.2.2.2.1
  refine ⟨K,hK,?_⟩
  filter_upwards [h,short_action hm hn H hb hd he hf ha hs] with h hk hq
  exact ⟨_,hq,hk⟩

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
