import ScDoubleFourier

/-!
Paper 4.8, lines 1240–1244. Real even compact
annular symbol. Its support is separated from zero.
Only the common inner and outer radius enter this choice.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


structure SumAnnulus (r R : ℝ) (φ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  evenness : ∀ p, φ (-p) = φ p
  small : ∀ p, ‖p‖ ≤ r/4 → φ p = 0
  one : ∀ p, r ≤ ‖p‖ → ‖p‖ ≤ R → φ p = 1
  bound : ∀ p, |φ p| ≤ 1

variable {r R h : ℝ} {φ : Plane → ℝ}

theorem annulus_exists (hr : 0 < r) (hu : r ≤ R) :
    ∃ φ : Plane → ℝ, SumAnnulus r R φ := by
  obtain ⟨g,hg⟩ := plateau_exists (show 0 < r/4 by positivity)
    (show r/4 < r/2 by linarith)
  obtain ⟨f,hf⟩ := plateau_exists (hr.trans_le hu) (show R < 2*R by linarith)
  refine ⟨f-g,hf.1.sub hg.1,(plateau_compact hf).sub (plateau_compact hg),
    ?_,?_,?_,?_⟩
  · intro p
    rw [Pi.sub_apply,Pi.sub_apply,hf.2.2.1,hg.2.2.1]
  · intro p hp
    rw [Pi.sub_apply,hg.2.2.2.1 p hp,hf.2.2.2.1 p (by linarith),sub_self]
  · intro p hp hp'
    rw [Pi.sub_apply,hf.2.2.2.1 p hp',hg.2.2.2.2 p (by linarith),sub_zero]
  intro p
  rw [Pi.sub_apply]
  obtain ⟨h₁,h₂⟩ := hf.2.1 p
  obtain ⟨h₃,h₄⟩ := hg.2.1 p
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def complexSymbol (φ : Plane → ℝ) : Plane → ℂ := fun p ↦ (φ p:ℂ)

theorem annulus_data (hr : 0 < r) (hφ : SumAnnulus r R φ) :
    ContDiff ℝ ∞ (complexSymbol φ) ∧
      HasCompactSupport (complexSymbol φ) ∧ (0 : Plane) ∉ tsupport (complexSymbol φ) := by
  have hs : tsupport (complexSymbol φ) ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    exact fun he ↦ hx (by simp [complexSymbol,he])
  refine ⟨Complex.ofRealCLM.contDiff.comp hφ.smooth,
    (show IsCompact (tsupport φ) from hφ.compact).of_isClosed_subset isClosed_closure hs,?_⟩
  have hm : tsupport φ ⊆ {x : Plane | r/4 ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro x hx
    exact le_of_not_gt fun h ↦ hx (hφ.small x h.le)
  intro h
  have ht : r/4 ≤ ‖(0:Plane)‖ := hm (hs h)
  rw [norm_zero] at ht
  linarith

theorem annulus_operator (hφ : SumAnnulus r R φ) :
    ∃ P : ℝ → Op, Acts physicalFrame P (complexSymbol φ) ∧ ∀ h, ‖P h‖ ≤ 1 := by
  apply scaled_exists physicalFrame
    (Complex.continuous_ofReal.comp hφ.smooth.continuous).measurable zero_le_one
  intro ξ
  rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
  exact hφ.bound ξ

#print axioms annulus_exists
#print axioms annulus_data
#print axioms annulus_operator

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
