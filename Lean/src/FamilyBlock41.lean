import PhysicalBlock41
import CnPaperSobolev
import CnOpticalFlow
import HourDGeometry

/-! Exact family and quantifier order for main.tex 755–767.
The three family definitions reduce to those in FinishCrossMain.
The transfer only uses uniqueness at strictly positive frequencies. -/
noncomputable section
namespace Helmholtz.Main.Block41
open Set MeasureTheory Helmholtz.Data Helmholtz.Acoustic
open Helmholtz.HourD (limits)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Nontrapping)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy lifted contrast)
open Helmholtz.Nontrapping (window mediumProfile quarterClosed negativeNorm)
open Helmholtz.Nontrapping.LongChain (Op SymbolOf)

def C11 (M : ℝ) (u : Medium) :=
  ContDiff ℝ 1 u.n ∧ ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ A+B+D ≤ M ∧
    (∀ x, |u.n x-1| ≤ A) ∧ (∀ x, ‖fderiv ℝ u.n x‖ ≤ B) ∧
    ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ D*‖x-y‖

def H52 (M : ℝ) (u : Medium) :=
  let E := powerEnergy (5/2) (lifted (contrast u.n))
  Integrable E ∧ Real.sqrt (∫ ξ, E ξ) ≤ M

def Family (S : Set Medium) (prior : ℝ → Medium → Prop) :=
  ∃ a b M : ℝ, 0 < a ∧ 0 ≤ M ∧
    (∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b) ∧
    (∀ m ∈ limits S a b, Nontrapping m) ∧ (∀ n ∈ S, prior M n)

def Uniform (S : Set Medium) (ℓ : ℝ → ℂ) : Prop :=
  ∃ (T : ℝ → Op) (a b C d L : ℝ), SymbolOf T (fun z => ℓ ‖z‖) ∧
    0 < a ∧ a < b ∧ 0 < C ∧ 0 < d ∧ 0 < L ∧
    ∀ F : Forward, ForwardProblem S F →
    ∀ u ∈ S, ∀ v ∈ S, ∀ h : ℝ, 0 < h → h < d →
      IntegrableOn (fun k => mismatch F u v k ^ 2) (Icc (a/h) (b/h)) ∧
      ‖T h (Helmholtz.Nontrapping.contrast u v)‖ ≤
        C * Real.sqrt h * window (mismatch F u v) a b h +
        C * Real.sqrt h * (quarterClosed (mediumProfile u v) (L/h) +
          negativeNorm (mediumProfile u v))

def Proposition41 : Prop :=
  ∀ S, Family S C11 ∨ Family S H52 → ∀ ℓ, Cut ℓ → Uniform S ℓ

theorem specialize (p : Proposition41) {S : Set Medium} (hs : Family S C11 ∨ Family S H52) :
    Statement S := by
  intro F hf ℓ cut
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H⟩ := p S hs ℓ cut
  exact ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H F hf⟩

theorem independent {S : Set Medium} {F : Forward} {ℓ : ℝ → ℂ}
    (hf : ForwardProblem S F)
    (rellich : ∀ n ∈ S, ∀ k : ℝ, 0 < k → ∀ θ v w,
      solution n k θ v → solution n k θ w → v = w)
    (est : Bound S F ℓ) : Uniform S ℓ := by
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H⟩ := est
  refine ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,?_⟩
  intro G hg u hu v hv h hh hs
  have uniq := forward_unique hf hg rellich
  have eq : EqOn (fun k => mismatch F u v k ^ 2) (fun k => mismatch G u v k ^ 2)
      (Icc (a/h) (b/h)) := by
    intro k hk
    have pos := (div_pos ha hh).trans_le hk.1
    simp only [mismatch,uniq u hu k pos,uniq v hv k pos]
  obtain ⟨integ,ine⟩ := H u hu v hv h hh hs
  refine ⟨integ.congr_fun eq measurableSet_Icc,?_⟩
  unfold window at ine ⊢
  rw [setIntegral_congr_fun measurableSet_Icc eq] at ine
  exact ine

#print axioms independent
#print axioms specialize
end Helmholtz.Main.Block41
end
