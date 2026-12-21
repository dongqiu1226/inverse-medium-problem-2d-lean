import CoRowBound

/-! Paper 4.3. Time integration commutes with each actual cutoff by
compact support and joint continuity. Neither the input nor the output
of this lemma is an estimate on the spectral density. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

variable {g : Plane → ℂ} {F : ℝ → Plane → ℂ} {p : ℝ → ℂ}

theorem swap_weights (hg : Continuous g) (hgc : HasCompactSupport g)
    (hp : Continuous p) (hpc : HasCompactSupport p)
    (hf : Continuous (Function.uncurry F)) :
    (∫ z : Plane, g z * ∫ t : ℝ, p t * F t z) =
      ∫ t : ℝ, p t * ∫ z : Plane, g z * F t z := by
  let f := fun t z ↦ p t * (g z * F t z)
  have hc : Continuous (Function.uncurry f) :=
    (hp.comp continuous_fst).mul ((hg.comp continuous_snd).mul hf)
  have hs : HasCompactSupport (Function.uncurry f) := by
    apply (IsCompact.prod hpc hgc).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport p).prod (isClosed_tsupport g))
    rintro ⟨t,z⟩ h
    constructor
    · apply subset_closure
      intro hz
      exact h (by simp [Function.uncurry,f,show p t = 0 from hz])
    · apply subset_closure
      intro hz
      exact h (by simp [Function.uncurry,f,show g z = 0 from hz])
  have he := integral_integral_swap_of_hasCompactSupport (μ:=volume) (ν:=volume) hc hs
  symm
  simp_rw [← integral_const_mul]
  apply he.trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun t ↦ by unfold f; ring)

theorem row_integrates (x : Plane) (a : ℂ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hp : Continuous p) (hpc : HasCompactSupport p)
    (hf : Continuous (Function.uncurry F)) :
    evaluateRow x a g (fun z ↦ ∫ t : ℝ, p t * F t z) =
      ∫ t : ℝ, p t * evaluateRow x a g (F t) := by
  have hl : Integrable (fun t ↦ p t * (a * F t x)) volume :=
    (hp.mul (continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport (compact_factor hpc _)
  have hr : Integrable (fun t ↦ p t * ∫ z : Plane, g z * F t z) volume :=
    (hp.mul (integrated_cont hg hgc hf)).integrable_of_hasCompactSupport (compact_factor hpc _)
  unfold evaluateRow
  rw [swap_weights hg hgc hp hpc hf]
  simp only [mul_add]
  rw [integral_add hl hr,← integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

#print axioms swap_weights
#print axioms row_integrates
end Helmholtz.Paper.SmoothRows
end
