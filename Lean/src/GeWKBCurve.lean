import GeWKBFrame

/-!
Lemma 5.2, lines 1512–1514. Classification A/C.
Differentiate an actual scalar field along a twice differentiable path.
All hypotheses are local to the chart at the point of evaluation.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

abbrev ChartMap := ℝ → ℝ → Plane
abbrev Coordinates := ℝ × ℝ
def polarValue (X : ChartMap) (f : ScalarField) : Polar := fun t u ↦ f (X t u)

variable {f : ScalarField} {X : ChartMap} {s θ : ℝ}

theorem along_curve {γ : ℝ → Plane} {u : Plane}
    (hf : DifferentiableAt ℝ f (γ s)) (hg : HasDerivAt γ u s) :
    deriv (fun t ↦ f (γ t)) s = fderiv ℝ f (γ s) u :=
  (hf.hasFDerivAt.comp_hasDerivAt s hg).deriv

theorem along_twice {γ V : ℝ → Plane} {a : Plane}
    (hf : ∀ᶠ y in 𝓝 (γ s), DifferentiableAt ℝ f y)
    (hD : DifferentiableAt ℝ (fderiv ℝ f) (γ s))
    (hg : ∀ᶠ t in 𝓝 s, HasDerivAt γ (V t) t)
    (hv : HasDerivAt V a s) :
    deriv (deriv (fun t ↦ f (γ t))) s =
      fderiv ℝ (fderiv ℝ f) (γ s) (V s) (V s) + fderiv ℝ f (γ s) a := by
  have hs := hg.self_of_nhds
  have he : deriv (fun t ↦ f (γ t)) =ᶠ[𝓝 s] fun t ↦ fderiv ℝ f (γ t) (V t) := by
    filter_upwards [hs.continuousAt.tendsto.eventually hf,hg] with t ht ht'
    exact along_curve ht ht'
  have hd := hD.hasFDerivAt.comp_hasDerivAt s hs
  have hh := hd.hasFDerivAt.clm_apply hv.hasFDerivAt
  rw [he.deriv_eq]
  have hu := hh.hasDerivAt.deriv
  simpa only [Function.comp_def,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,ContinuousLinearMap.flip_apply,
    add_comm] using hu

def SmoothField (f : ScalarField) (x : Plane) :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) x

def SmoothChart (X : ChartMap) (s θ : ℝ) :=
  (∀ᶠ y in 𝓝 (s,θ), DifferentiableAt ℝ (Function.uncurry X) y) ∧
    ContDiffAt ℝ 2 (Function.uncurry X) (s,θ)

theorem horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → ℝ → E} (h : DifferentiableAt ℝ (Function.uncurry H) (s,θ)) :
    HasDerivAt (fun t ↦ H t θ)
      (fderiv ℝ (Function.uncurry H) (s,θ) (1,0)) s := by
  have hh : HasDerivAt (fun t ↦ (t,θ)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s θ)
  exact h.hasFDerivAt.comp_hasDerivAt s hh

theorem vertical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → ℝ → E} (h : DifferentiableAt ℝ (Function.uncurry H) (s,θ)) :
    HasDerivAt (H s)
      (fderiv ℝ (Function.uncurry H) (s,θ) (0,1)) θ := by
  have hh : HasDerivAt (fun u ↦ (s,u)) (0,1) θ :=
    (hasDerivAt_const θ s).prodMk (hasDerivAt_id' θ)
  exact h.hasFDerivAt.comp_hasDerivAt θ hh

#print axioms along_curve
#print axioms along_twice
#print axioms horizontal
#print axioms vertical
end Helmholtz.Paper.WKB
end
