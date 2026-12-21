import CoUnitPatch

/-! Paper 907–915 and 1048–1092. Both multipliers may differ, and each
may have a spatial component. No assertion of positivity is made about
a cross kernel. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

def localizedAB (h : ℝ) (κ : Kernel) (A B : Mask) (U : Evol) : Evol :=
  fun t x y ↦ rightTest h κ B y (fun z ↦ leftTest h κ A x (fun w ↦ U t w z))

def sidesAB (h : ℝ) (κ : Kernel) (A B : Mask) (x y : Plane) (H : Kernel) :=
  rightTest h κ B y (fun z ↦ leftTest h κ A x (fun w ↦ H w z))

def rowCost (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) :=
  |A.1 x| + ∫ y : Plane, ‖left h κ A.2 x y‖

def GoodRow (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) (K : Set Plane) :=
  x ∈ K ∧ Continuous (left h κ A.2 x) ∧ HasCompactSupport (left h κ A.2 x) ∧
    ∀ y ∉ K, left h κ A.2 x y = 0

def kernelCont (U : Evol) :=
  Continuous (fun p : ℝ × Plane × Plane ↦ U p.1 p.2.1 p.2.2)

theorem rowCost_nonneg (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) :
    0 ≤ rowCost h κ A x :=
  add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

theorem sides_same (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) (H : Kernel) :
    sidesAB h κ A A x x H = twoSides h κ A x H := rfl

theorem localized_same (h : ℝ) (κ : Kernel) (A : Mask) (U : Evol) :
    localizedAB h κ A A U = localized h κ A U := rfl

#print axioms rowCost_nonneg
#print axioms sides_same
#print axioms localized_same
end Helmholtz.Paper.SmoothRows
end
