import CnCut
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Lemma 2.2. Invert the equation on truncated data before constructing
a perturbed solution. The only kernel condition here is uniqueness at
the same positive frequency. The compactness argument will use weak
subsequences of the unit ball of L².
-/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ComplexConjugate
open Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

theorem source_inverse {B G : Resolvent} (hc : IsCompactOperator G)
    (hu : ∀ x, B (G x) = x → x = 0) :
    ∃ J : Resolvent, ∀ x, J x - B (G (J x)) = x := by
  have h : IsCompactOperator (B * G) := hc.clm_comp B
  rcases h.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with he|hr
  · obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have e : B (G v) = (1 : ℂ) • v := hv.apply_eq_smul
    rw [one_smul] at e
    exact (hv.2 (hu v e)).elim
  rw [spectrum.mem_resolventSet_iff, map_one] at hr
  obtain ⟨J,hJ,_⟩ := isUnit_iff_exists.mp hr
  exact ⟨J, fun x ↦ DFunLike.congr_fun hJ x⟩

theorem weak_subsequence (f : ℕ → Space) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ u : Space, ‖u‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ L : Space →L[ℂ] ℂ, Tendsto (fun n ↦ L (f (φ n))) atTop (𝓝 (L u)) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology Space := by infer_instance
  let D := toDual ℂ Space
  let g := fun n ↦ StrongDual.toWeakDual (D (f n))
  have hg : ∀ n, g n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ Space) 1 := by
    intro n
    change D (f n) ∈ Metric.closedBall (0 : StrongDual ℂ Space) 1
    simpa [Metric.mem_closedBall] using hf n
  obtain ⟨a,ha,φ,hφ,ht⟩ := WeakDual.isSeqCompact_closedBall ℂ Space
    (0 : StrongDual ℂ Space) 1 hg
  let u := D.symm a.toStrongDual
  refine ⟨u, ?_, φ, hφ, ?_⟩
  · change a.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ Space) 1 at ha
    simpa [u, Metric.mem_closedBall] using ha
  intro L
  let y := D.symm L
  have he := (WeakDual.eval_continuous y).continuousAt.tendsto.comp ht
  have hu : D u = a.toStrongDual := D.apply_symm_apply _
  change Tendsto (fun n ↦ D (f (φ n)) y) atTop (𝓝 (a.toStrongDual y)) at he
  rw [← hu] at he
  have hv (x : Space) : conj (D x y) = L x := by
    change conj (inner ℂ x y) = _
    rw [inner_conj_symm]
    exact (toDual_symm_apply (𝕜 := ℂ) (y := L))
  simpa only [Function.comp_def, hv] using Complex.continuous_conj.continuousAt.tendsto.comp he

#print axioms source_inverse
#print axioms weak_subsequence
end Helmholtz.WFA2
end
