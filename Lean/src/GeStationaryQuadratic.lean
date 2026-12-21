import GeStationarySquares

/-!
Lemma 5.7, lines 1864–1876. Classification C.
The physical bilinear form and the angular product are integrable
and equal. This is a signed identity before taking absolute values.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι}
  {μ : Space} {ν : Edge} [SFinite μ] [IsFiniteMeasure ν]
  {A B : ℝ} {U P : Probe} {g v : Scalar}

def angularForm (μ : Space) (χ : Cuts ι) (U P : Probe) (k : ℝ)
    (g v : Scalar) (p : PairY) := k*angularPair μ χ U P g v p

theorem product_swap (hχ : ArcSquare χ) (hU : BoundedProbe U A)
    (hP : BoundedProbe P B) (hg : Test μ g) (hv : Test μ v) :
    Integrable (formIntegrand (kernel ν U P χ 1) g v) (μ.prod μ) ∧
    Integrable (angularPair μ χ U P g v) (ν.prod ν) ∧
    pairing μ (kernel ν U P χ 1) g v = ∫ p, angularPair μ χ U P g v p ∂ν.prod ν := by
  have hi := product_integrable (ν := ν) hχ hU hP hg hv
  have he : formIntegrand (kernel ν U P χ 1) g v = fun q ↦
      Complex.reCLM (∫ p, product χ U P g v (q,p) ∂ν.prod ν) :=
    funext fun q ↦ (boundary_integral hχ hU hP g v q).symm
  have hh : angularPair μ χ U P g v = fun p ↦
      Complex.reCLM (∫ q, product χ U P g v (q,p) ∂μ.prod μ) :=
    funext fun p ↦ (interior_integral χ hU hP hg hv p).symm
  unfold pairing
  rw [he,hh]
  refine ⟨Complex.reCLM.integrable_comp hi.integral_prod_left,
    Complex.reCLM.integrable_comp hi.integral_prod_right,?_⟩
  rw [Complex.reCLM.integral_comp_comm hi.integral_prod_left,
    Complex.reCLM.integral_comp_comm hi.integral_prod_right,
    ← integral_prod _ hi,← integral_prod_symm _ hi]

theorem quadratic_identity (hχ : ArcSquare χ) (hU : BoundedProbe U A)
    (hP : BoundedProbe P B) (hg : Test μ g) (hv : Test μ v) (k : ℝ) :
    Integrable (formIntegrand (kernel ν U P χ k) g v) (μ.prod μ) ∧
    Integrable (angularForm μ χ U P k g v) (ν.prod ν) ∧
    pairing μ (kernel ν U P χ k) g v = ∫ p, angularForm μ χ U P k g v p ∂ν.prod ν := by
  obtain ⟨hi,hj,he⟩ := product_swap (ν := ν) hχ hU hP hg hv
  have hc : formIntegrand (kernel ν U P χ k) g v = fun q ↦
      k*formIntegrand (kernel ν U P χ 1) g v q := by
    funext q
    unfold formIntegrand kernel
    ring
  refine ⟨by rw [hc]; exact hi.const_mul k,hj.const_mul k,?_⟩
  unfold pairing angularForm
  rw [hc,integral_const_mul,integral_const_mul]
  exact congrArg (k*·) he

#print axioms product_swap
#print axioms quadratic_identity
end Helmholtz.Paper.Stationary
end
