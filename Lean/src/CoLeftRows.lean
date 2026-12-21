import CoSpatialCover
import CoFiniteRows

/- Lines 794–796, 903, 1049–1059. Work with a properly supported
left quantization. The localized row represents the conjugate field.
Include the spatial part separately, so the identity cut has no
distributional Fourier integral in this model. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


abbrev Kernel := Plane → Plane → ℂ
abbrev Spatial := Plane → ℝ
abbrev Mask := Spatial × Sym

def phaseFactor (h : ℝ) (x y ξ : Plane) : ℂ :=
  Complex.exp (((inner ℝ (x-y) ξ/h:ℝ):ℂ)*Complex.I)

def left (h : ℝ) (κ : Kernel) (a : Sym) (x y : Plane) : ℂ :=
  (κ x y / (((2*Real.pi*h)^2:ℝ):ℂ)) *
    (∫ ξ : Plane, phaseFactor h x y ξ * (a (x,ξ):ℂ))

def rightRow (h : ℝ) (κ : Kernel) (a : Sym) (w : RowFamily) (x y : Plane) : CircleL2 :=
  conj (left h κ a x y) • w y

def applyMask (h : ℝ) (κ : Kernel) (A : Mask) (w : RowFamily) (x : Plane) : CircleL2 :=
  (A.1 x) • w x + ∫ y : Plane, rightRow h κ A.2 w x y

def spatialPatch (a : Sym) : Mask := (0,a)
def residual («λ₀» : Spatial) (a : Sym) : Mask := («λ₀»,-a)

def weighted (m : Medium) (r : RowFamily) : RowFamily :=
  fun x => Real.sqrt (m x) • r x

theorem left_neg (h : ℝ) (κ : Kernel) (a : Sym) (x y : Plane) :
    left h κ (-a) x y = -left h κ a x y := by
  simp [left,integral_neg]

theorem left_sum {I : Finset Phase} {f : Phase → Sym} {h : ℝ} {x y : Plane} (κ : Kernel)
    (hf : ∀ i ∈ I, Integrable (fun ξ : Plane => phaseFactor h x y ξ * (f i (x,ξ):ℂ))) :
    left h κ (∑ i ∈ I, f i) x y = ∑ i ∈ I, left h κ (f i) x y := by
  simp only [left,Finset.sum_apply,Complex.ofReal_sum,Finset.mul_sum]
  rw [integral_finsetSum _ hf,Finset.mul_sum]

theorem rightRow_sum {I : Finset Phase} {f : Phase → Sym} {h : ℝ} {x y : Plane}
    (κ : Kernel) (w : RowFamily)
    (hf : ∀ i ∈ I, Integrable (fun ξ : Plane => phaseFactor h x y ξ * (f i (x,ξ):ℂ))) :
    rightRow h κ (∑ i ∈ I, f i) w x y = ∑ i ∈ I, rightRow h κ (f i) w x y := by
  simp only [rightRow,left_sum κ hf,map_sum,Finset.sum_smul]

theorem exact_partition {I : Finset Phase} {f : Phase → Sym} {h : ℝ} {x : Plane}
    {κ : Kernel} {w : RowFamily} {«λ₀» : Spatial} (hx : «λ₀» x = 1)
    (hf : ∀ y, ∀ i ∈ I, Integrable (fun ξ : Plane => phaseFactor h x y ξ * (f i (x,ξ):ℂ)))
    (hw : ∀ i ∈ I, Integrable (rightRow h κ (f i) w x)) :
    w x = (∑ i ∈ I, applyMask h κ (spatialPatch (f i)) w x) +
      applyMask h κ (residual «λ₀» (∑ i ∈ I, f i)) w x := by
  have he : rightRow h κ (-(∑ i ∈ I, f i)) w x =
      fun y => -(∑ i ∈ I, rightRow h κ (f i) w x y) := by
    funext y
    rw [← rightRow_sum κ w (hf y)]
    simp [rightRow,left_neg]
  simp only [spatialPatch,residual,applyMask,Pi.zero_apply,zero_smul,zero_add,hx,
    one_smul,he,integral_neg,integral_finsetSum _ hw]
  abel

#print axioms left_neg
#print axioms left_sum
#print axioms rightRow_sum
#print axioms exact_partition
end Helmholtz.Paper.SmoothRows
end
