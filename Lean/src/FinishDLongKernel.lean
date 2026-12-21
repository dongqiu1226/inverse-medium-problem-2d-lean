import FinishDLongLocalization
import NextA3Passage

/-! Lemma 4.8. Fix the actual time integral as a representative of
the kernel before choosing the decay order. The spatial factor can
have any smooth profile supported inside the disk of radius two. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory LongChain
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Fn)

structure LongEstimate (f : Fn) (γ h C : ℝ) (k : ℕ) (P A : Op)
    (K : Plane → Plane → ℂ) : Prop where
  action : integralRep A K
  measurable : Measurable (Function.uncurry K)
  support : ∀ x y, 2 < ‖x‖ ∨ 2 < ‖y‖ → K x y = 0
  bounded : ‖A‖ ≤ C
  ordered : ∀ x y, f y < f x + 2*γ → ‖K x y‖ ≤ h^k
  annular : ‖A - A.comp P‖ ≤ h^k

def timePart (m n : ℝ → Plane → ℝ) (B J L R : Symbol) (χ «ω» α : ℝ → ℝ)
    (l : Plane → ℝ) (T h : ℝ) :=
  kernel h T «ω» α l (fieldKernel m B L χ h) (fieldKernel n J R χ h)

variable {w f : Fn} {Z : Set Phase} {z : Phase} {τ T d γ s γ₀ : ℝ}
  {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {B J L R : Symbol}
  {l : Plane → ℝ} {P : ℝ → Op}

theorem Stage.long_estimate (S : Stage w f Z 2 τ T d γ s m n χ «ω» α B J z)
    (hL : Pure L) (hR : Pure R) (hl : ContDiff ℝ ∞ l)
    (hr : ∀ x, 2 ≤ ‖x‖ → l x = 0) (hγ : γ₀ ≤ γ) (hP : Pad P d)
    {D : ℝ} (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖lateOp m n B J L R χ «ω» α l h‖ ≤ D) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ D,
      LongEstimate f γ₀ h C k (P h) (lateOp m n B J L R χ «ω» α l h)
        (timePart m n B J L R χ «ω» α l T h) := by
  obtain ⟨m₀⟩ := S.first
  obtain ⟨n₀⟩ := S.second
  have hu := trim_pure hl hL
  have hv := trim_pure hl hR
  have hx := trim_inside hr L
  have hy := trim_inside hr R
  filter_upwards [self_mem_nhdsWithin,hb,S.rapid_annulus hL hR hl hr hP k,
    S.tail hu hv hx hy (k:ℝ),
    short_action m₀.smooth n₀.smooth S.profile S.left S.right hu hv
      S.time.smooth_weight S.time.ends,
    mixed_joint m₀.smooth S.left hu S.profile,
    mixed_joint n₀.smooth S.right hv S.profile]
    with h hh hD hs ht ha hw hw' C hC
  have eq : timePart m n B J L R χ «ω» α l T h =
      partK m n B J (trim l L) (trim l R) χ (longWeight «ω» α) T h :=
    (trim_piece hl hL hR hh).symm
  rw [eq]
  refine ⟨ha,piece_measurable h T S.time.smooth_weight.continuous hw hw',?_,
    hD.trans hC,?_,hs⟩
  · intro x y hxy
    apply part_zero hh S.left hu
    exact hxy.imp (fun h₁ h₂ => h₁.not_ge (S.inside x h₂))
      (fun h₁ h₂ => h₁.not_ge (hx y h₂))
  intro x y hxy
  rw [← Real.rpow_natCast]
  exact ht x y (hxy.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hγ (by norm_num))))

end Helmholtz.Nontrapping.ShellGain.Late
end
