import GeArcData

/-!
Lemma 5.7, lines 1848–1876. Classification C.
Z is defined directly by the Hilbert–Schmidt norm of the product
kernel. Its two arclength variables have the same measure. The
first spatial field in a pairing is on the test side.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

abbrev Probe := Plane → ℝ → ℂ
abbrev Scalar := Plane → ℝ
abbrev PairX := Plane × Plane
abbrev PairY := ℝ × ℝ
abbrev Cuts (ι : Type) := ι → ℝ → ℝ
abbrev Space := Measure Plane
abbrev Edge := Measure ℝ

def BoundedProbe (U : Probe) (A : ℝ) : Prop :=
  Measurable (Function.uncurry U) ∧ ∀ x y, ‖U x y‖ ≤ A

def Test (μ : Space) (g : Scalar) : Prop := Measurable g ∧ Integrable g μ

def ArcSquare {ι : Type} [Fintype ι] (χ : Cuts ι) :=
  (∀ i, Measurable (χ i)) ∧ (∀ i y, 0 ≤ χ i y) ∧ ∀ y, ∑ i, (χ i y)^2 = 1

def overlap {ι : Type} [Fintype ι] (χ : Cuts ι) (p : PairY) :=
  ∑ i, χ i p.1 * χ i p.2

def link (U P : Probe) (q : PairX) (s : ℝ) :=
  U q.1 s * conj (P q.2 s)

def columnProduct (P : Probe) (v : Scalar) (p : PairY) (x : Plane) :=
  conj (P x p.1) * (v x:ℂ) * P x p.2

def response (μ : Space) (P : Probe) (v : Scalar) (p : PairY) :=
  ∫ x, columnProduct P v p x ∂μ

def mass (μ : Space) (ν : Edge) (P : Probe) (v : Scalar) :=
  ∫ p, ‖response μ P v p‖^2 ∂ν.prod ν

def Z (μ : Space) (ν : Edge) (P : Probe) (k : ℝ) (v : Scalar) :=
  Real.sqrt k * Real.sqrt (mass μ ν P v)

def localIntegral (ν : Edge) (U P : Probe) (χ : ℝ → ℝ) (q : PairX) :=
  ∫ s, (χ s:ℂ)*link U P q s ∂ν

def kernel {ι : Type} [Fintype ι] (ν : Edge) (U P : Probe)
    (χ : Cuts ι) (k : ℝ) (q : PairX) :=
  k*∑ i, ‖localIntegral ν U P (χ i) q‖^2

def formIntegrand (B : PairX → ℝ) (g v : Scalar) (q : PairX) :=
  g q.1*v q.2*B q

def pairing (μ : Space) (B : PairX → ℝ) (g v : Scalar) :=
  ∫ q, formIntegrand B g v q ∂μ.prod μ

theorem mass_nonneg (μ : Space) (ν : Edge) (P : Probe) (v : Scalar) :
    0 ≤ mass μ ν P v :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem Z_sq {k : ℝ} (hk : 0 ≤ k) (μ : Space) (ν : Edge) (P : Probe) (v : Scalar) :
    Z μ ν P k v ^ 2 = k*mass μ ν P v := by
  rw [Z,mul_pow,Real.sq_sqrt hk,Real.sq_sqrt (mass_nonneg _ _ _ _)]

#print axioms mass_nonneg
#print axioms Z_sq
end Helmholtz.Paper.Stationary
end
