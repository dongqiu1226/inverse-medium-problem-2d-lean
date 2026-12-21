import CoGenerator

/- Paper lines 3171–3186. Equal germs give all the required
real Taylor coefficients even when the gap from the support is tiny. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

def realGenerator (a : ℝ → ℝ → ℂ) (y : ℝ × ℝ) := a y.1 y.2
def flipGen (a : ℝ → ℝ → ℂ) (θ p : ℝ) := -starGen a θ p
def atPoint (a : ℝ → ℝ → ℂ) (j : ℕ) (z : Plane) (θ : ℝ) :=
  iteratedDeriv j (a θ) (intercept z θ)

theorem atPoint_congr {a b : ℝ → ℝ → ℂ} {θ : ℝ} {z : Plane}
    (he : realGenerator a =ᶠ[𝓝 (θ,intercept z θ)] realGenerator b) (j k : ℕ) :
    iteratedDeriv k (atPoint a j z) θ = iteratedDeriv k (atPoint b j z) θ := by
  have hf : Continuous (fun u => (u,intercept z u)) := by
    unfold intercept
    fun_prop
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hb := (hf.continuousAt (x:=θ)).eventually (eventually_eventually_nhds.mpr he)
  filter_upwards [hb] with u hu
  have hline : Continuous (fun p : ℝ => (u,p)) := continuous_const.prodMk continuous_id
  unfold atPoint
  apply Filter.EventuallyEq.iteratedDeriv_eq
  exact ((hline.continuousAt (x:=intercept z u)).eventually hu)

theorem generator_jets {c κ h m θ : ℝ} {r D : ℕ}
    {q : Plane → ℝ} {G : Plane → ℂ} (hw : AreaWitness c r D q G)
    (hh : 0 < h) (hc : Real.cos θ ≠ 0) (z : Plane)
    (hoff : slopePair h θ (intercept z θ) ∉ tsupport (lineIntegral q))
    (j k : ℕ) :
    iteratedDeriv k (atPoint (generator G κ h m) j z) θ =
    iteratedDeriv k (atPoint (flipGen (generator G κ h m)) j z) θ :=
  atPoint_congr (generator_agreement hw hh hc hoff) j k

theorem generator_invariant {h θ p : ℝ} {q : Plane → ℝ} :
    slopePair h (θ+Real.pi) (-p) ∈ tsupport (lineIntegral q) ↔
      slopePair h θ p ∈ tsupport (lineIntegral q) := by
  rw [reverse_pair]

#print axioms atPoint_congr
#print axioms generator_jets
#print axioms generator_invariant
end Helmholtz.Concentration.MetricPair
end
