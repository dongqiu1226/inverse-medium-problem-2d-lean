import ScInsertionNorm

/-!
Lemma 4.8, line 1241. For a fixed spatial factor and
fixed enlargement, a polynomial loss in the L¹ spectral
amplitude is absorbed at every positive real order.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {a p : Plane → ℂ} {δ R M H B : ℝ}

theorem atom_signal (ha : Continuous a) (hk : HasCompactSupport a) (hp : Integrable p) :
    Integrable (conjugateAtom a p) ∧
    ∃ u : Signal, ∀ᵐ x : Plane, u x = conjugateAtom a p x := by
  have hc : Continuous (conjugateAtom a p) :=
    Complex.continuous_conj.comp (ha.mul (incoming_cont hp))
  have hs : HasCompactSupport (conjugateAtom a p) := by
    refine (show IsCompact (tsupport a) from hk).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    intro x hx he
    exact hx (by simp [conjugateAtom,he])
  have h₂ : HasCompactSupport (fun x ↦ ‖conjugateAtom a p x‖^2) := by
    refine (show IsCompact (tsupport (conjugateAtom a p)) from hs).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    intro x hx he
    exact hx (by simp [he])
  have hm : MemLp (conjugateAtom a p) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrable_of_hasCompactSupport h₂)
  exact ⟨hc.integrable_of_hasCompactSupport hs,hm.toLp _,hm.coeFn_toLp⟩

theorem inserted_rapid (fw : ForwardCompact) (inv : InverseL1 physicalFrame)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) (hd : 0 < δ) (hr : 0 ≤ R)
    (hB : 0 < B) (hH : 0 ≤ H) (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ β : Plane → ℝ, Continuous β → HasCompactSupport β →
      (∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1) →
      ∀ P : ℝ → Op, Acts physicalFrame P (complexSymbol β) →
      ∀ h, 0 < h → ∀ p : Plane → ℂ, Integrable p →
      insideBall h R p → spectralL1 p ≤ B*h^(-H) → expanded h δ p β →
      ∀ u : Signal, (∀ᵐ x : Plane, u x = conjugateAtom a p x) →
      rowSize (fun y ↦ a y*incomingRow p y - incomingRow (inserted h β u) y) (A*h^M) := by
  obtain ⟨D,hD,ht⟩ := atom_leak ha hk hd hr (add_pos_of_pos_of_nonneg hM hH)
  obtain ⟨W,hW,hw⟩ := plane_tail
  have h₁ : Integrable (fun ξ : Plane ↦ radialTail ‖ξ‖) ∧
      (∫ ξ : Plane, radialTail ‖ξ‖) ≤ W := by simpa using hw 0
  refine ⟨D*B*Real.sqrt W,by positivity,?_⟩
  intro β hc hb hβ P hP h hh p hp hs hm he u hu
  have hf := fw _ (atom_signal ha.continuous hk hp).1 u hu
  have hp' : 0 ≤ spectralL1 p := integral_nonneg (fun _ ↦ norm_nonneg _)
  apply inserted_size inv hh hc hb hP ha.continuous hp hu
  refine (multiplier_leak hh (by positivity : 0 ≤ D*h^(M+H)*spectralL1 p)
    h₁.1 h₁.2 hβ hP ?_).trans ?_
  · filter_upwards [hf] with ξ hx
    intro hx'
    rw [hx]
    exact ht h hh p hp hs β he ξ hx'
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_neg hh.le]
  have hh' := (Real.rpow_pos_of_pos hh H).ne'
  field_simp [hh'] <;> ring

#print axioms atom_signal
#print axioms inserted_rapid

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
