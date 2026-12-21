import Helmholtz.P1S4Both

/-! Lemma 4.7, C. The actual low-pass fields, after division
by the smoothed coefficients, are continuous and compactly
supported simultaneously for every L² test input. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Nontrapping Helmholtz.P1S4Budget Helmholtz.P1Low
open scoped SchwartzMap
namespace Helmholtz.P1S4Actual

variable {m n : ℝ → Plane → ℝ} {ε : ℝ}

structure Test (f : Plane → ℂ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

theorem divided_test (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : Signal, Test (divided m n θ β ε h v) := by
  obtain ⟨_,_,h₁⟩ := factor_derivatives hm hn θ 0
  filter_upwards [self_mem_nhdsWithin,h₁] with h hh h₂ v
  have hv : Continuous (𝓕⁻ (low β h ε v)) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg (low_bound β hh he v).1
  have hs : HasCompactSupport (factor m n θ h) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) (support m n θ h)
  exact ⟨h₂.1.continuous.mul hv,hs.mul_right⟩

theorem first_test (hm : Interfaces.Smoothing m)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : Signal, Test (first m θ β ε h v) := by
  filter_upwards [diagonal hm θ,divided_test hm hm θ β hk he] with h hh hu v
  have heq : first m θ β ε h v = divided m m θ β ε h v := by
    ext x : 1
    rw [first,divided,hh]
  rw [heq]
  exact hu v

#print axioms divided_test
#print axioms first_test
end Helmholtz.P1S4Actual
end
