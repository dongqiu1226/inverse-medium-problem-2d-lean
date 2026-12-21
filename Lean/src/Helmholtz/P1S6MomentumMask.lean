import Mathlib.LinearAlgebra.Basis.VectorSpace
import Helmholtz.P1S6SequenceTransfer
import Helmholtz.P1S6AvgSequence

/-! Lemma 6.3, lines 2513–2555. Class C. A genuine linear extension on all algebraic slices. Every evaluation in a symbol estimate is on bounded smooth functions, where the extension equals the explicit convolution. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Cutoff
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

abbrev Mask (E : Type) := ℝ → Slice E →ₗ[ℝ] Slice E

def Realizes (μ : Measure E) (φ : E → ℝ) (K : Mask E) :=
  ∀ t, ∀ f : Slice E, Continuous f → (∃ C, ∀ x, ‖f x‖ ≤ C) → K t f = avg μ φ t f

variable {φ : E → ℝ} {K : Mask E}

theorem exists_mask (hφ : Density μ φ) : ∃ K : Mask E, Realizes μ φ K := by
  let p : Submodule ℝ (Slice E) :=
    { carrier := {f | Continuous f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C}
      zero_mem' := ⟨continuous_const,0,fun _ => (norm_zero).le⟩
      add_mem' := by
        rintro a d ⟨ha,C,hc⟩ ⟨hd,D,hD⟩
        exact ⟨ha.add hd,C+D,fun x => (norm_add_le _ _).trans (add_le_add (hc x) (hD x))⟩
      smul_mem' := by
        rintro c a ⟨ha,C,hc⟩
        refine ⟨continuous_const.smul ha, ‖c‖*C,fun x => ?_⟩
        rw [Pi.smul_apply,norm_smul]
        exact mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _) }
  let B (t : ℝ) : p →ₗ[ℝ] Slice E :=
    { toFun := fun f => avg μ φ t f.val
      map_add' := by
        intro f g
        obtain ⟨hf,C,hc⟩ := f.property
        obtain ⟨hg,D,hd⟩ := g.property
        funext x
        simp only [Submodule.coe_add,Pi.add_apply,avg,smul_add]
        exact integral_add (avg_integrable hφ.integrable hf hc t x)
          (avg_integrable hφ.integrable hg hd t x)
      map_smul' := by
        intro c f
        funext x
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply,avg]
        simp_rw [smul_comm (φ _ ) c]
        rw [integral_smul] }
  choose K h using fun t => (B t).exists_extend
  refine ⟨K,fun t f hf hb => ?_⟩
  exact LinearMap.congr_fun (h t) (⟨f,hf,hb⟩ : p)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem mask_apply (hk : Realizes μ φ K)
    {w : E × E → ℝ} {a : ℕ → Slice E} (ha : SymbolSequence w a) (hw : Good w)
    (t : ℝ) (i : ℕ) : K t (a i) = avg μ φ t (a i) := by
  obtain ⟨C,h⟩ := global_bound (f:=a) ha hw.range
  exact hk t _ (ha.1 i).continuous ⟨C,h i⟩


#print axioms Mask
#print axioms Realizes
#print axioms exists_mask
#print axioms mask_apply
end Cutoff
end Helmholtz.Instability.P1Flow

