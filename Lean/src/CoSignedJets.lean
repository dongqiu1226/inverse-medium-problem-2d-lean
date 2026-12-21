import CoAverageJet

/-! Paper 772–779. Retain the same signed two-dilate formula as Section 4.
Track both its value and its actual Fréchet derivative at every radius. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {n m : Coef} {r D : ℝ}

def signedAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Plane) (r : ℝ) (f : Plane → F) (x : Plane) :=
  (2/3:ℝ) • (shifted μ (r/2) f x + shifted μ (-(r/2)) f x) -
  (1/6:ℝ) • (shifted μ r f x + shifted μ (-r) f x)

theorem mollify_signed (hn : FirstBound n D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) : mollify μ r n = signedAverage μ r n := by
  funext x
  have h (t : ℝ) := shift_int hn.cd.continuous
    (D:=D) (fun w ↦ by rw [Real.norm_eq_abs]; exact hn.bound w) μ t x
  unfold signedAverage shifted mollify
  simp only [smul_eq_mul]
  have hi := integral_sub (((h (r/2)).add (h (-(r/2)))).const_mul (2/3:ℝ))
    (((h r).add (h (-r))).const_mul (1/6:ℝ))
  simp only [Pi.add_apply] at hi
  rw [← integral_add (h (r/2)) (h (-(r/2))),← integral_add (h r) (h (-r)),
    ← integral_const_mul,← integral_const_mul,← hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [stencil,central,smul_smul,show (1/2:ℝ)*r = r/2 by ring,
    neg_smul,← sub_eq_add_neg]
  ring

theorem mollify_zero (μ : Measure Plane) [IsProbabilityMeasure μ] (n : Coef) :
    mollify μ 0 n = n := by
  funext x
  have he : ∀ y : Plane, stencil n x ((0:ℝ) • y) = n x := by
    intro y
    simp [stencil,central]
    <;> ring
  simp only [mollify,he]
  simp

theorem signed_smooth (hn : FirstBound n D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) : ContDiff ℝ 1 (mollify μ r n) := by
  rw [mollify_signed hn]
  unfold signedAverage
  have h := shift_smooth hn μ
  exact ((contDiff_const (c := (2/3:ℝ))).smul ((h (r/2)).add (h (-(r/2))))).sub
    ((contDiff_const (c := (1/6:ℝ))).smul ((h r).add (h (-r))))

theorem signed_derivative (hn : FirstBound n D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) :
    fderiv ℝ (mollify μ r n) = signedAverage μ r (fderiv ℝ n) := by
  rw [mollify_signed hn]
  funext x
  have h (t : ℝ) := shift_derivative hn μ t x
  exact ((((h (r/2)).add (h (-(r/2)))).const_smul (2/3:ℝ)).sub
    (((h r).add (h (-r))).const_smul (1/6:ℝ))).fderiv

#print axioms mollify_signed
#print axioms mollify_zero
#print axioms signed_smooth
#print axioms signed_derivative
end Helmholtz.Paper.SmoothFamily
end
