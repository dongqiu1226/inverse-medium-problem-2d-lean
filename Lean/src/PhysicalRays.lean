import RoughSeparation
import ObservationFromCalculus
import PhysicalQuantizer

/-! Section 4 for one signed stencil, one physical experiment and one
left quantization. All separation tests below use unsmoothed coefficients. -/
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

def RoughDecay (A : Set Medium) (μ : Measure Plane) : Prop :=
  ∀ {b d : Kernel} {B C : ℝ → Op}, Cutoff b B → Cutoff d C →
    ∀ {χ : ℝ → ℝ}, Profile χ → ∀ {S : Set Pair}, IsCompact S →
    ∀ {T ε : ℝ}, 0 < T → 0 < ε →
    let m := fun v : A => smoothAt μ v.val.n
    let P := fun v => operator (m v) χ
    let F := fun v h t => (B h).comp ((P v h t).comp (ContinuousLinearMap.adjoint (C h)))
    let sep := fun v : A => separatedAt (fun _ => v.val.n) (fun _ => orbit v.val.n) b d χ ε
    FamilyPropagation m b d B C χ S T ε ∧
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v t, |t| ≤ T → sep v h t →
      ∀ p ∈ S, ContDiffAt ℝ ∞ (physicalKernel (F v h t)) p) ∧
    ∀ j N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v t, |t| ≤ T →
      sep v h t → ∀ p ∈ S, ‖iteratedFDeriv ℝ j (physicalKernel (F v h t)) p‖ ≤ c*h^N

theorem rough_decay (P : Arc.Experiment A G U μ Y D l u L S₀ K k₀ δ)
    (e : Interior) {a : ℝ} (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ a) :
    RoughDecay A μ := by
  intro b d B C hb hd χ H S hS T ε ht he m V F sep
  have tr := P.flight.transfer_separation (b:=b) P.co.lower hu hd H ht.le he
  have h := physical_propagation_family P.flight P.reference e hb hd H hS ht (half_pos he)
  refine ⟨physical_propagation_family P.flight P.reference e hb hd H hS ht he,?_,?_⟩
  · filter_upwards [tr,h.2.1] with k hk h' v t ht' hs
    exact (h' v t ht').2.2.2.2 (hk v t ht' hs)
  intro j N
  obtain ⟨c,hc,hj⟩ := h.2.2.2 j N
  refine ⟨c,hc,?_⟩
  filter_upwards [tr,hj] with k hk h' v t ht' hs
  exact h' v t ht' (hk v t ht' hs)

def ShortAction (A : Set Medium) (μ : Measure Plane) (Q : Quantizer) : Prop :=
  ∀ r R η : ℝ, 0 < r → 0 < R → 0 < η →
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
    ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : ↥A × ↥A,
      RegularLevel (m i.1 h) (m i.2 h) b d χ ∧
      All (integralOp (T i) h) (integrated (T i) h) ∧
      All (integralOp (V i) h) (integrated (V i) h) ∧
      ‖integralOp (T i) h‖ ≤ c ∧
      ∀ y : Interfaces.State, ∃ g : Interfaces.State, (∀ᵐ x ∂volume, g x = F x * y x) ∧
        ‖integralOp (V i) h y - Q h (lift (a i h)) g‖ ≤ c * h ^ ν * ‖y‖

theorem short_action (P : Arc.Experiment A G U μ Y D l u L S₀ K k₀ δ)
    {Q : Quantizer} (q : Fixed.Left Q) : ShortAction A μ Q := by
  intro r R η hr hR hη
  obtain ⟨τ,hτ,h⟩ := physical_short_family P hr hR hη
  refine ⟨τ,hτ,?_⟩
  intro b d χ H hw hd e f he hf W hW hk w hw' hkw hzero htime m a T V F ν hν hν'
  obtain ⟨all,⟨B,hB,hb⟩,err⟩ := h b d χ H hw hd e f he hf W hW hk w hw' hkw hzero htime
  obtain ⟨C,hC,hc⟩ := err ν hν hν'
  have hkF : HasCompactSupport F := by
    simp only [F,sq]
    exact hk.mul_left
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [all,hb,hc,principal_same_quantizer P.flight q,self_mem_nhdsWithin]
    with k hall h₁ h₂ hq hpos i
  obtain ⟨hi,hj,hl,_⟩ := hall i
  refine ⟨hi,hj,hl,(h₁ i).trans (le_max_left _ _),?_⟩
  intro y
  obtain ⟨g,hg,eq⟩ := hq i.1 i.2 b d χ r R η hw F (hW.pow 2) hkF y
  refine ⟨g,hg,?_⟩
  change quantization F k (a i k) y = Q k (lift (a i k)) g at eq
  rw [← eq,← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((h₂ i).trans (mul_le_mul_of_nonneg_right (le_max_right B C)
      (Real.rpow_nonneg (le_of_lt (show 0 < k from hpos)) ν))) (norm_nonneg _))

#print axioms rough_decay
#print axioms short_action
end Helmholtz.Main.Evaluation
end
