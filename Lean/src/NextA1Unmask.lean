import NextA1Quantize
import ScFilterBump
import ScCompactSchur

/-!
§4.4. Remove the input mask only after forming the principal part.
The gap between the footprint and the inner plateau is fixed even as
the wavelength goes to zero. One moment in the Schur envelope suffices.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Filter MeasureTheory LongChain
open scoped Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (plateau plateau_compact subtract_kernel footprint)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual (quantization)
open Helmholtz.Interfaces (Smoothing)
open EscapeGraph (integralRep)

variable {h C ρ r R c β : ℝ} {l : Plane → ℝ} {K : Plane → Plane → ℂ}
  {b d : Symbol} {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ}

def maskSq (l : Plane → ℝ) (x : Plane) : ℂ := (l x : ℂ)^2

theorem mask_compact (hl : plateau l β 2) :
    HasCompactSupport (fun x => (l x:ℂ)) := by
  refine HasCompactSupport.intro (plateau_compact hl).isCompact ?_
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem maskSq_compact (hl : plateau l β 2) :
    HasCompactSupport (maskSq l) := by
  refine HasCompactSupport.intro (plateau_compact hl).isCompact ?_
  intro x hx
  simp [maskSq,image_eq_zero_of_notMem_tsupport hx]

theorem maskSq_cont (hl : plateau l β 2) : Continuous (maskSq l) :=
  (Complex.continuous_ofReal.comp hl.1.continuous).pow 2

theorem maskSq_loss (hl : plateau l β 2) (y : Plane) :
    ‖maskSq l y - 1‖ ≤ 1 := by
  rw [maskSq,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  obtain ⟨hu,hv⟩ := hl.2.1 y
  constructor
  · nlinarith [sq_nonneg (l y)]
  · nlinarith [mul_le_mul_of_nonneg_left hv hu]

theorem inner_plateau (hl : plateau l (7/4) 2) : plateau l (3/2) 2 :=
  ⟨hl.1,hl.2.1,hl.2.2.1,fun x hx => hl.2.2.2.1 x (by linarith),hl.2.2.2.2⟩

theorem separated (E : Envelope h C) (hl : plateau l (7/4) 2) (hρ : ρ < 7/4)
    (hz : ∀ x y, ρ < ‖x‖ → K x y = 0) (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) (x y : Plane) :
    ‖K x y * maskSq l y - K x y‖ ≤ (7/4 - ρ)⁻¹ * E.q (x-y) := by
  have hu : 0 < 7/4-ρ := sub_pos.mpr hρ
  have hv : 0 ≤ (7/4 - ρ)⁻¹ * E.q (x-y) := mul_nonneg (by positivity) (E.nonneg _)
  by_cases hx : ρ < ‖x‖
  · simpa [hz x y hx] using hv
  by_cases hy : ‖y‖ ≤ 7/4
  · simpa [maskSq,hl.2.2.2.1 y hy] using hv
  have hg : 7/4 - ρ ≤ ‖x-y‖ := by
    have ht := norm_sub_norm_le y x
    rw [norm_sub_rev] at ht
    linarith
  rw [← mul_sub_one,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (maskSq_loss hl y)).trans ?_
  rw [← div_eq_inv_mul,le_div_iff₀ hu,mul_comm]
  exact (mul_le_mul hg (hp x y) (norm_nonneg _) (norm_nonneg _)).trans (E.first _)

theorem unmask (E : Envelope h C) (hc : 0 < C) (hh : 0 < h)
    (hl : plateau l (7/4) 2) (hρ : ρ < 7/4)
    {P Q : Op} (ht : integralRep P (fun x y => K x y * maskSq l y)) (hq : integralRep Q K)
    (hk : Continuous (Function.uncurry K)) (hz : ∀ x y, ρ < ‖x‖ → K x y = 0)
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) :
    ‖P-Q‖ ≤ (7/4-ρ)⁻¹ * C * h := by
  let G := fun x y => K x y * maskSq l y - K x y
  have hg : Continuous (Function.uncurry G) :=
    (hk.mul ((maskSq_cont hl).comp continuous_snd)).sub hk
  have hd : integralRep (P-Q) G :=
    subtract_kernel (K:=fun x y => K x y * maskSq l y) (L:=K) ht hq
  have hu : 0 < 7/4-ρ := sub_pos.mpr hρ
  have hi : (∫ u, (7/4-ρ)⁻¹ * E.q u) ≤ (7/4-ρ)⁻¹*C*h := by
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left E.mass' (by positivity)
  refine (P-Q).opNorm_le_bound (by positivity) ?_
  intro v
  exact difference_schur G hg _ (E.finite'.const_mul _) (separated E hl hρ hz hp)
    (by positivity) hi v _ ((hd v).mono fun _ hx => hx.2)

theorem principal_unmask (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ r R c)
    (hl : plateau l (7/4) 2) (hρ : ρ < 7/4) (hs : ∀ x ∈ footprint b, ‖x‖ ≤ ρ)
    (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E : Envelope h C,
      let a := principal (m h) (n h) b d χ
      Continuous (Function.uncurry (symbolKernel a h)) →
      (∀ x y, ‖symbolKernel a h x y‖ ≤ E.p (x-y)) →
      ∃ Q : Op, integralRep Q (symbolKernel a h) ∧
        ‖quantization (maskSq l) h a - Q‖ ≤ (7/4-ρ)⁻¹ * C * h := by
  filter_upwards [self_mem_nhdsWithin,
    leading_action hm hn hw (maskSq_cont hl) (maskSq_compact hl)] with s hh ht
  intro E a hk hp
  obtain ⟨Q,hq⟩ := realize E hc hk hp
  refine ⟨Q,hq,unmask E hc hh hl hρ ht hq hk ?_ hp⟩
  intro x y hx
  exact leading_zero (fun hz => hx.not_ge (hs x hz)) _ _ _ _ _ _

end Helmholtz.Nontrapping.ShellGain.Early
end
