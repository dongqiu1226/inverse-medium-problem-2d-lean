import ScFreeKernelGraph

/-!
Lemma 4.2, line 825. Choose the constant for all
media, all admissible cutoffs and both time directions.
L is the ordinary left quantization of H_p a.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


theorem commutator_825 (api : FreeTestCalculus) {α D : ℝ}
    (hα : 0 < α) (hD : 0 < D) (C : ℝ) (J₂ : Plane → List Plane → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
      ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
      (∀ v vs x, |along (step m v) vs x| ≤ J₂ v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ p : Weights m, ∀ a, Regular a → KernelBudget a D →
      ∀ A L : Op, kernelAction A (leftPhase h a) →
        kernelAction L (leftPhase h (hamiltonAction m a)) →
      ∃ J : Op, kernelAction J (commKernel h (principalCoeff m) (conjugatePotential m) a) ∧
        ∀ σ : ℝ, |σ| = 1 → CommutesOnGraph (operator p h) σ h A ((σ:ℂ) • J) ∧
          ‖(σ:ℂ) • J - (σ:ℂ) • L‖ ≤ K*micro h := by
  obtain ⟨K,hK,ho⟩ := uniform_commutator hα hD C J₂
  obtain ⟨B,hB,g⟩ := axial_from_smoothing C J₂
  refine ⟨K,hK,?_⟩
  intro h hh hu hs m hm hf hp hj p a ha hd A L hA hL
  let M := 1+α⁻¹
  have hM : 0 < M := by unfold M; positivity
  have hi (x : Plane) : (m x)⁻¹ ≤ M^2 := by
    have h₁ := one_div_le_one_div_of_le hα (hp x)
    rw [one_div,one_div] at h₁
    have h₂ : α⁻¹ ≤ M := le_add_of_nonneg_left zero_le_one
    have h₃ : 1 ≤ M := le_add_of_nonneg_right (by positivity)
    exact h₁.trans (h₂.trans (by nlinarith))
  have hp' (x : Plane) := hα.trans_le (hp x)
  have hb := zero_lt_one.trans_le hB
  have hx := reciprocal_bounds (g h hh m hm hf hj) hp' hM hb (rough_lower hh hu) hi
  have h₀ : 0 < rootSize M B := by unfold rootSize; positivity
  obtain ⟨J,hJ,hg⟩ := physical_graph_commutator api hh p hp' hm h₀
    (zero_lt_one.trans_le (rough_lower hh hu)) hx ha hA
  refine ⟨J,hJ,?_⟩
  intro σ hσ
  refine ⟨hg σ,?_⟩
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,hσ,one_mul]
  exact ho h hh hu hs m hm hf hp hj a ha hd J L hJ hL

theorem commutator_fixed (api : FreeTestCalculus) {α : ℝ} (hα : 0 < α)
    (C : ℝ) (J₂ : Plane → List Plane → ℝ) {a : Phase → ℝ} (ha : Regular a) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
      ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
      (∀ v vs x, |along (step m v) vs x| ≤ J₂ v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ p : Weights m, ∀ A L : Op, kernelAction A (leftPhase h a) →
        kernelAction L (leftPhase h (hamiltonAction m a)) →
      ∃ J : Op, CommutesOnGraph (operator p h) 1 h A J ∧ ‖J-L‖ ≤ K*micro h := by
  obtain ⟨D,hD,hd⟩ := kernel_budget ha
  obtain ⟨K,hK,hj⟩ := commutator_825 api hα hD C J₂
  refine ⟨K,hK,?_⟩
  intro h hh hu hs m hm hf hp hv p A L hA hL
  obtain ⟨J,_,he⟩ := hj h hh hu hs m hm hf hp hv p a ha hd A L hA hL
  exact ⟨J,by simpa using he 1 (by norm_num)⟩

#print axioms commutator_825
#print axioms commutator_fixed

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
