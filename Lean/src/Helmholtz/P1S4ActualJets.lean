import Helmholtz.P1S4Slice
import Helmholtz.P1S4AllRapid
import Helmholtz.P1S4KernelJet

/-! Lemma 4.2, lines 895–898, C. The derivative budget now
follows solely from compact phase support, the left quantization
formula, boundedness of the middle operator, and the identity
of the continuous kernel. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Embed Helmholtz.P1S4Sandwich
open scoped ContDiff
namespace Helmholtz.P1S4Mean

variable {T d : ℝ} {p q : Pair} {b c : Kernel} {B D : ℝ → Op}
  {A : ℝ → ℝ → Op} {W U : ℝ → ℝ → Pair → ℂ} {sep : ℝ → ℝ → Prop}

theorem PairData.smooth (H : PairData T d p q b c B D A W) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ContDiff ℝ ∞ (W h t) := by
  obtain ⟨_,_,h₁⟩ := realizations H.cutoffB H.localB 0
  obtain ⟨_,_,h₂⟩ := realizations H.cutoffD H.localD 0
  filter_upwards [h₁,h₂,H.actual] with h hu hv hW t ht
  obtain ⟨u,hu,_⟩ := hu
  obtain ⟨v,hv,_⟩ := hv
  rw [identify hu hv (hW t ht).1 (hW t ht).2]
  exact smooth_kernel hu hv _

theorem PairData.order (H : PairData T d p q b c B D A W) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ x, ‖iteratedFDeriv ℝ j (W h t) x‖ ≤ C*(h^(j+2))⁻¹ := by
  obtain ⟨E,hE,h₁⟩ := realizations H.cutoffB H.localB j
  obtain ⟨F,hF,h₂⟩ := realizations H.cutoffD H.localD j
  obtain ⟨C,hC,h₃⟩ := H.bounded
  have hc : 0 ≤ comb j := by unfold comb; positivity
  refine ⟨1+C*comb j*(E*F),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,H.actual,h₃] with h hh hu hv hW hA t ht x
  have hp : 0 < h := hh
  obtain ⟨u,hu,h₄⟩ := hu
  obtain ⟨v,hv,h₅⟩ := hv
  rw [identify hu hv (hW t ht).1 (hW t ht).2]
  refine (derivative_bound hu.smooth hv.smooth (A h t) hp hE j h₄ h₅ x).trans ?_
  refine (mul_le_mul_of_nonneg_right (hA t ht) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem PairData.jets (H : PairData T d p q b c B D A W) : Jets W T :=
  ⟨H.smooth,fun j => ⟨j+2,H.order j⟩⟩

theorem PairData.propagation (H : PairData T d p q b c B D A W)
    (ha : P1S4Kernel.Rapid (localized B D A) sep T) (S : Set Pair)
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ x, ‖U h t x‖ ≤ C/h^2) :
    PropagationBounds U W sep S T :=
  H.jets.propagation (H.point_rapid ha) S hu

#print axioms PairData.smooth
#print axioms PairData.order
#print axioms PairData.jets
#print axioms PairData.propagation
end Helmholtz.P1S4Mean
end
