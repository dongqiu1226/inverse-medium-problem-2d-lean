import FinishAUniformTime
import NextA1Window

/-! §4.4. Keep the two input conventions at the same short time.
The spatial multiplier enters twice on the right, including in the
quantization. Its operator bound follows from its own rapid product,
independently of the approximation by the principal term. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual Helmholtz.P1S4Short
open Helmholtz.ShortSymbol (Symbol ShortGoal principal)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.P1ShortJoin (integrated rapid uniform_op)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Moving (Calculus)
variable {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ}
    {b d : Symbol} {T l R c : ℝ}
set_option maxHeartbeats 2600000

def BothInputs (m n : ℝ → Plane → ℝ) (χ a : ℝ → ℝ) (T : ℝ)
    (b d e f : Symbol) (L : Plane → ℝ) :=
  let q := fun h => principal (m h) (n h) b d χ
  let P := two m n b d e f χ (cyclic a)
  let V := restricted m n b d χ (fun y => (L y:ℂ)) (cyclic a)
  ShortGoal m n b d χ (integralOp P) (integralOp V) (quantization (maskSq L)) ∧
  rapid P ∧ rapid V ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖restrictedOp m n b d χ a L h‖ ≤ C) ∧
  (∀ᶠ h in 𝓝[>] (0:ℝ),
    kernelAction (integralOp P h) (piece h T a (fieldKernel m b e χ h)
      (fieldKernel n d f χ h)) ∧
    kernelAction (restrictedOp m n b d χ a L h) (fun x y => integrated V h (x,y)) ∧
    Quantized (q h) h (maskSq L) (quantization (maskSq L) h (q h)))

theorem short_time (hc : Calculus) (M : Motion m) (N : Motion n)
    (hw : Cutoffs b d χ l R c) (hp : tsupport χ ⊆ Ioi 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ e f : Symbol, Pure e → Pure f →
      ∀ L : Plane → ℝ, Continuous L → HasCompactSupport L →
      ∀ (a : ℝ → ℝ) (T : ℝ), ContDiff ℝ 1 a → a 0 = 1 →
      (∀ t, a t ≠ 0 → |t| ≤ T) → (∀ s, cyclic a s ≠ 0 → |s| ≤ σ) →
      BothInputs m n χ a T b d e f L := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  have hb : Pure b := ⟨hw.bSmooth,hw.bCompact⟩
  have hd : Pure d := ⟨hw.dSmooth,hw.dCompact⟩
  have hm := M.smooth
  have hn := N.smooth
  have h₁ := hc.gain hm M.unique M.solves hb H
  have h₂ := hc.gain hn N.unique N.solves hd H
  obtain ⟨σ,hσ,ha⟩ := gain_product hm hn hw
  refine ⟨σ,hσ,?_⟩
  intro e f he hf L hl hlk a T had haz ht hs
  let F := fun y => (L y:ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp hl
  have hfk : HasCompactSupport F := hlk.comp_left Complex.ofReal_zero
  have hfk' : HasCompactSupport (maskSq L) := by
    change HasCompactSupport (fun x => F x ^ 2)
    simp only [sq]
    exact hfk.mul_left
  have hω := cyclic_cont had
  have hk := cyclic_compact ht
  have hzero : cyclic a 0 = 1 := by simp [cyclic,haz]
  have hP : rapid (two m n b d e f χ (cyclic a)) :=
    ha _ _ (paired_clamp m χ hb he) (paired_bound m hb he H) (paired_bound n hd hf H)
      (h₁.paired hm hb he H) (h₂.paired hn hd hf H) _ hω.continuous hk hs
  have hV : rapid (restricted m n b d χ F (cyclic a)) :=
    ha _ _ (twist_clamp hm H hb hfk)
      (twist_bound (core_freezing hm H hb).2.1 hF hfk id)
      (twist_bound (core_freezing hn H hd).2.1 hF hfk id)
      (h₁.twist hF hfk) (h₂.twist hF hfk) _ hω.continuous hk hs
  have hu := (core_freezing hm H hb).1
  have hv := (core_freezing hn H hd).1
  have hU := hu.continuous hF continuous_id
  have hW := hv.continuous hF (show Continuous (Neg.neg : ℝ → ℝ) from continuous_id.neg)
  have hS := hu.support hb hfk id
  have hR := represents_cut hU hW hω.continuous hk hS
  refine ⟨short_actual hm hn hw hp he hf hF hfk hω hk hzero hP hV,hP,hV,
    uniform_op _ _ hV hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,hU,hW,hS,short_action hm hn H hb hd he hf had ht,
    principal_quantization hm hn hw (hF.pow 2) hfk'] with h hh h₃ h₄ h₅ h₆ h₇
  exact ⟨h₆,integral_action hh h₃ h₄ hω.continuous hk h₅,h₇⟩

theorem lemma_4_4 (hc : Calculus) (M : Motion m) (N : Motion n)
    (hw : Cutoffs b d χ l R c) (hp : tsupport χ ⊆ Ioi 0) (clock : TimeGap.Clock «ω» T) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → (∀ t, |t| ≤ τ → α t = 1) →
      (∀ t, 2*τ ≤ |t| → α t = 0) →
      ∀ e f : Symbol, Pure e → Pure f → ∀ L : Plane → ℝ,
      Continuous L → HasCompactSupport L → BothInputs m n χ (shortWeight «ω» α) T b d e f L := by
  obtain ⟨σ,hσ,h⟩ := short_time hc M N hw hp
  refine ⟨π*σ,by positivity,?_⟩
  intro τ hτ hτ' α hα h₁ h₂ e f he hf L hl hlk
  apply h e f he hf L hl hlk
  · exact (hα.of_le (by simp)).mul ((clock.smooth.of_le (by simp)).pow 2)
  · simp [shortWeight,clock.unit,h₁ 0 (by simpa using hτ.le)]
  · intro t ht
    by_contra! ht'
    exact ht (by simp [shortWeight,clock.stop _ ht'.le])
  have hb (t : ℝ) (ht : shortWeight «ω» α t ≠ 0) : |t| ≤ 2*π*σ := by
    have hs : |t| < 2*τ := lt_of_not_ge (fun hu => ht (by simp [shortWeight,h₂ _ hu]))
    linarith
  intro s hs
  have hu := cyclic_bound hb s hs
  rwa [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hu

#print axioms lemma_4_4
end Helmholtz.Nontrapping.ShellGain.Early
end
