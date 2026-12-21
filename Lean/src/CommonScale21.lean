import Map21
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical Real
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (Trajectory Pair Kernel Op Cutoff separatedAt Represents)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.StaticConstruction.Standard
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual
open Helmholtz.ShortSymbol (Symbol principal RegularLevel)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.P1ShortJoin (integrated)
namespace Helmholtz.Main.Evaluation
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {A : Set Medium} {G U : Set Arc.Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {Y : Radial.Profile} {D : HourD.Operators} {l u L S₀ K k₀ δ : ℝ}

def CommonScale (A : Set Medium) (μ : Measure Plane) (Q : Quantizer) : Prop :=
  ∃ J : ℝ, 0 < J ∧ ∀ r R η : ℝ, 0 < r → 0 < R → 0 < η →
    ∃ τ : ℝ, 0 < τ ∧ ∀ (b d : Symbol) (χ : ℝ → ℝ), Profile χ →
    Cutoffs b d χ r R η → (∀ x ξ, d x ξ ≠ 0 → ‖ξ‖ ≤ R) →
    ∀ e f : Symbol, Pure e → Pure f → ∀ W : Plane → ℂ, Continuous W → HasCompactSupport W →
    ∀ w : ℝ → ℂ, ContDiff ℝ 1 w → HasCompactSupport w → w 0 = 1 →
    (∀ t, w t ≠ 0 → |t| ≤ τ) →
    let m := fun v : A => smoothAt μ v.val.n
    let a := fun (i : ↥A × ↥A) h => principal (m i.1 h) (m i.2 h) b d χ
    let T := fun (i : ↥A × ↥A) => two (m i.1) (m i.2) b d e f χ w
    let V := fun (i : ↥A × ↥A) => restricted (m i.1) (m i.2) b d χ W w
    let F := fun x => W x ^ 2
    ∃ Z : Set Pair, IsCompact Z ∧ (∀ i h x ξ, (x,ξ) ∉ Z → a i h x ξ = 0) ∧
    ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ j : ℕ, ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : ↥A × ↥A,
      (∀ x ζ, ∀ ξ ∈ ShortSymbol.common (m i.1 h) (m i.2 h) x ζ, b x ξ ≠ 0 → d x (ζ-ξ) ≠ 0 →
        2*(r*η)/J ≤ ShortSymbol.jac (m i.1 h) (m i.2 h) x ζ ξ) ∧
      (∀ x ξ, ContDiffAt ℝ ∞ (a i h x) ξ ∧
        DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x ∧
        ‖iteratedFDeriv ℝ j (a i h x) ξ‖ ≤ B ∧
        ‖fderiv ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x‖ ≤ B) ∧
      Quantized (a i h) h F (quantization F h (a i h)) ∧
      ‖integralOp (V i) h - quantization F h (a i h)‖ ≤ c * h ^ ν ∧
      RegularLevel (m i.1 h) (m i.2 h) b d χ ∧
      All (integralOp (T i) h) (integrated (T i) h) ∧
      All (integralOp (V i) h) (integrated (V i) h) ∧
      ‖integralOp (T i) h‖ ≤ c ∧
      ∀ y : Interfaces.State, ∃ g : Interfaces.State, (∀ᵐ x ∂volume, g x = F x * y x) ∧
        ‖integralOp (V i) h y - Q h (lift (a i h)) g‖ ≤ c * h ^ ν * ‖y‖

theorem common_scale (P : Arc.Experiment A G U μ Y D l u L S₀ K k₀ δ)
    {Q : Quantizer} (q : Fixed.Left Q) : CommonScale A μ Q := by
  obtain ⟨J,hJ,jac⟩ := physical_jacobian_family P.flight
  refine ⟨J,hJ,?_⟩
  intro r R η hr hR hη
  obtain ⟨τ,hτ,h⟩ := physical_short_family P hr hR hη
  refine ⟨τ,hτ,?_⟩
  intro b d χ H hw hd e f he hf W hW hk w hw' hkw hzero htime m a T V F
  obtain ⟨⟨Z,hZ,car⟩,sym⟩ := physical_symbol_family P.flight hw
  refine ⟨Z,hZ,car,?_⟩
  intro ν hν hν' j
  obtain ⟨B₁,hB₁,diff⟩ := sym j
  obtain ⟨all,⟨B,hB,hb⟩,err⟩ := h b d χ H hw hd e f he hf W hW hk w hw' hkw hzero htime
  obtain ⟨C,hC,hc⟩ := err ν hν hν'
  have hkF : HasCompactSupport F := by
    simp only [F,sq]
    exact hk.mul_left
  refine ⟨max B C,B₁,hB.trans_le (le_max_left _ _),hB₁,?_⟩
  filter_upwards [jac,diff,all,hb,hc,principal_same_quantizer P.flight q,self_mem_nhdsWithin]
    with k hjac hdiff hall h₁ h₂ hq hpos i
  obtain ⟨hi,hj,hl,hquant⟩ := hall i
  have herror := (h₂ i).trans (mul_le_mul_of_nonneg_right (le_max_right B C)
    (Real.rpow_nonneg (le_of_lt (show 0 < k from hpos)) ν))
  refine ⟨hjac i.1 i.2 b d χ r R η hw,hdiff i,hquant,herror,hi,hj,hl,(h₁ i).trans (le_max_left _ _),?_⟩
  intro y
  obtain ⟨g,hg,eq⟩ := hq i.1 i.2 b d χ r R η hw F (hW.pow 2) hkF y
  refine ⟨g,hg,?_⟩
  change quantization F k (a i k) y = Q k (lift (a i k)) g at eq
  rw [← eq,← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((h₂ i).trans (mul_le_mul_of_nonneg_right (le_max_right B C)
      (Real.rpow_nonneg (le_of_lt (show 0 < k from hpos)) ν))) (norm_nonneg _))


#print axioms common_scale
end Helmholtz.Main.Evaluation

namespace Helmholtz.Main
open Helmholtz.Data
variable {Y : Radial.Profile} {F : Forward} {Q : Quantizer} {A : Set Medium} {l u M : ℝ}
  {Z : Set Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Phase}

theorem JointFamily.common_scale (joint : JointFamily Y F Q A l u M Z) (q : Fixed.Left Q) :
    Evaluation.CommonScale A Arc.stencilLaw Q := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,E⟩,_⟩ := joint
  exact Evaluation.common_scale E q

#print axioms JointFamily.common_scale
end Helmholtz.Main
end
