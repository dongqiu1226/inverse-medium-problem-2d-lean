import Mathlib.Analysis.Calculus.ParametricIntegral
import Helmholtz.P1S6BoundedJets

/-! Lemma 6.3, lines 2513–2555. Class C. Momentum convolution corresponding to a fixed spatial kernel cutoff. Differentiate on the full phase space, using global_bound bounds at every order. -/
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

def shift (t : ℝ) (y : E) : E × E := (0,t • y)
def avg (μ : Measure E) (φ : E → ℝ) (t : ℝ) (f : E × E → F) (x : E × E) : F :=
  ∫ y, φ y • f (x - shift t y) ∂μ
def delta (μ : Measure E) (φ : E → ℝ) (t : ℝ) (f : E × E → F) :=
  f - avg μ φ t f

variable {w : E × E → ℝ} {φ : E → ℝ} {f : ℕ → E × E → F}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem shift_cont (t : ℝ) : Continuous (shift (E:=E) t) :=
  continuous_const.prodMk (continuous_const.smul continuous_id)

theorem avg_integrable (hφ : Integrable φ μ) {g : E × E → F} (hg : Continuous g)
    {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) (t : ℝ) (x : E × E) :
    Integrable (fun y => φ y • g (x - shift t y)) μ := by
  refine (hφ.norm.mul_const C).mono'
    (hφ.aestronglyMeasurable.smul
      (hg.comp (continuous_const.sub (shift_cont t))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem global_bound (ha : BoundedJets w f) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    ∃ C : ℝ, ∀ i x, ‖f i x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := ha.upto (fun x => (hw x).1) 0
  refine ⟨C,fun i x => ?_⟩
  have hi := h i x 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hi
  exact hi.trans (mul_le_of_le_one_right hC (hw x).2)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem derivative (ha : BoundedJets w f) : BoundedJets w (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => (contDiff_infty_iff_fderiv.mp (ha.1 i)).2,fun n => ?_⟩
  obtain ⟨C,h⟩ := ha.2 (n+1)
  exact ⟨C,fun i x => norm_iteratedFDeriv_fderiv.trans_le (h i x)⟩

theorem avg_derivative (ha : BoundedJets w f) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hφ : Integrable φ μ) (i : ℕ) (t : ℝ) (x : E × E) :
    HasFDerivAt (avg μ φ t (f i)) (avg μ φ t (fderiv ℝ (f i)) x) x := by
  obtain ⟨C,h⟩ := global_bound ha hw
  obtain ⟨D,hd⟩ := global_bound (derivative ha) hw
  have hq (z : E × E) : Continuous fun y => z-shift t y := continuous_const.sub (shift_cont t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z y => φ y • f i (z-shift t y))
    (F':=fun z y => φ y • fderiv ℝ (f i) (z-shift t y))
    (bound:=fun y => ‖φ y‖*D) (s:=Set.univ) univ_mem
    (Eventually.of_forall (fun z => hφ.aestronglyMeasurable.smul
      ((ha.1 i).continuous.comp (hq z)).aestronglyMeasurable))
    (avg_integrable hφ (ha.1 i).continuous (h i) t x)
    (hφ.aestronglyMeasurable.smul
      (((derivative ha).1 i).continuous.comp (hq x)).aestronglyMeasurable)
    (ae_of_all _ fun y z _ => ?_) (hφ.norm.mul_const D) (ae_of_all _ fun y z _ => ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hd i _) (norm_nonneg _)
  · have hi := (contDiff_infty_iff_fderiv.mp (ha.1 i)).1
    have he := (hi (z-shift t y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (shift t y))
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using! he.const_smul (φ y)


#print axioms shift
#print axioms avg
#print axioms delta
#print axioms shift_cont
#print axioms avg_integrable
#print axioms global_bound
#print axioms derivative
#print axioms avg_derivative
end Cutoff
end Helmholtz.Instability.P1Flow

