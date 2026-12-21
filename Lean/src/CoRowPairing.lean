import CoLeftRows

/- Eq. density after the two cutoffs. The inner product is the
one in the unnormalized ambient L². The pairing below restores dσ.
The adjoint on the right conjugates the kernel weight. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


def leftTest (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) (u : Plane → ℂ) : ℂ :=
  (A.1 x:ℂ)*u x + ∫ y : Plane, left h κ A.2 x y * u y

def rightTest (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) (u : Plane → ℂ) : ℂ :=
  (A.1 x:ℂ)*u x + ∫ y : Plane, conj (left h κ A.2 x y) * u y

def twoSides (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane) (H : Kernel) : ℂ :=
  rightTest h κ A x (fun z => leftTest h κ A x (fun y => H y z))

theorem leftTest_mul (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane)
    (c : ℂ) (u : Plane → ℂ) :
    leftTest h κ A x (fun y => c * u y) = c * leftTest h κ A x u := by
  have he : (fun y => left h κ A.2 x y * (c * u y)) =
      fun y => c * (left h κ A.2 x y * u y) := by funext; ring
  rw [leftTest,leftTest,he,integral_const_mul]
  ring

theorem rightTest_mul (h : ℝ) (κ : Kernel) (A : Mask) (x : Plane)
    (c : ℂ) (u : Plane → ℂ) :
    rightTest h κ A x (fun y => c * u y) = c * rightTest h κ A x u := by
  have he : (fun y => conj (left h κ A.2 x y) * (c * u y)) =
      fun y => c * (conj (left h κ A.2 x y) * u y) := by funext; ring
  rw [rightTest,rightTest,he,integral_const_mul]
  ring

theorem apply_first {h : ℝ} {κ : Kernel} {A : Mask} {x : Plane} {w : RowFamily}
    (hi : Integrable (rightRow h κ A.2 w x)) (v : CircleL2) :
    inner ℂ (applyMask h κ A w x) v =
      leftTest h κ A x (fun y => inner ℂ (w y) v) := by
  rw [applyMask,inner_add_left,
    ← inner_conj_symm (𝕜:=ℂ) (∫ y, rightRow h κ A.2 w x y) v,
    ← integral_inner hi,← integral_conj]
  simp_rw [inner_conj_symm]
  rw [← algebraMap_smul ℂ (A.1 x) (w x), inner_smul_left]
  simp [leftTest,rightRow,inner_smul_left]

theorem apply_second {h : ℝ} {κ : Kernel} {A : Mask} {x : Plane} {w : RowFamily}
    (hi : Integrable (rightRow h κ A.2 w x)) (v : CircleL2) :
    inner ℂ v (applyMask h κ A w x) =
      rightTest h κ A x (fun y => inner ℂ v (w y)) := by
  rw [applyMask,inner_add_right,← integral_inner hi]
  rw [← algebraMap_smul ℂ (A.1 x) (w x), inner_smul_right]
  simp [rightTest,rightRow,inner_smul_right]

theorem localized_density {h : ℝ} {κ S : Kernel} {A : Mask} {x : Plane} {w : RowFamily}
    (hi : Integrable (rightRow h κ A.2 w x))
    (hS : ∀ y z, gram (w y) (w z) = ((4*Real.pi*h^2:ℝ):ℂ)*S y z) :
    gram (applyMask h κ A w x) (applyMask h κ A w x) =
      ((4*Real.pi*h^2:ℝ):ℂ)*twoSides h κ A x S := by
  let d : ℂ := (2*Real.pi:ℝ)
  let c : ℂ := (4*Real.pi*h^2:ℝ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he (y z : Plane) : inner ℂ (w y) (w z) = (d*c)*S y z := by
    have h₁ : inner ℂ (w y) (w z) / d = c*S y z := hS y z
    rw [(div_eq_iff hd).mp h₁]
    ring
  unfold gram
  rw [apply_second hi]
  simp_rw [apply_first hi,he,leftTest_mul,rightTest_mul]
  change d * c * twoSides h κ A x S / d = c * twoSides h κ A x S
  field_simp

#print axioms leftTest_mul
#print axioms rightTest_mul
#print axioms apply_first
#print axioms apply_second
#print axioms localized_density
end Helmholtz.Paper.SmoothRows
end
