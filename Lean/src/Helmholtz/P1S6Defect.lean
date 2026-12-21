import Helmholtz.P1S6WeylSlice
import Helmholtz.P1S6WeylScale

/-! Lemma 6.3, lines 2513–2555. Class C. The unscaled composition defect of two opposite-order symbols. Homogeneity holds before invoking any analytic estimate. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

abbrev CSlice (E : Type) := E × E → ℂ
abbrev Op (E F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] := ℝ → CSlice E →ₗ[ℂ] F
abbrev CompOp (E F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ℝ → Slice E →ₗ[ℝ] Slice E →ₗ[ℝ] F

variable (e : Fin 2 → E)

def expand (r : ℕ) (h : ℝ) (a d : Slice E) (x : E × E) : ℂ :=
  ∑ j ∈ Finset.range r, ((h:ℂ)*scale)^j * (sliceWeyl e j a d x : ℂ)

def defect (A : Op E F) (P : CompOp E F) (r : ℕ) (h : ℝ) (a d : Slice E) : F :=
  P h a d - A h (expand e r h a d)

omit [FiniteDimensional ℝ E] in
theorem word_scale (a : Phase E → ℝ) (l : List (Phase E)) (c : ℝ) :
    word l (c • a) = c • word l a := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    rw [word,ih]
    dsimp only
    rw [fderiv_const_smul_field]
    rfl

omit [FiniteDimensional ℝ E] in
theorem slice_scale (j : ℕ) (a d : Slice E) (x : E × E) (c : ℝ) :
    sliceWeyl e j (c • a) (c • d) x = c^2 * sliceWeyl e j a d x := by
  change weyl e j (c • (a ∘ project)) (c • (d ∘ project)) (pin 0 x) = _
  unfold sliceWeyl weyl
  rw [mul_left_comm (c^2)]
  apply congrArg (fun t : ℝ => (j.factorial:ℝ)⁻¹ * t)
  simp only [Finset.mul_sum,orderedTerm,word_scale,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro s _
  ring

omit [FiniteDimensional ℝ E] in
theorem expand_scale (r : ℕ) (h : ℝ) (a d : Slice E) (c : ℝ) :
    expand e r h (c • a) (c • d) = (c^2) • expand e r h a d := by
  funext x
  simp only [expand,Pi.smul_apply,Complex.real_smul,slice_scale,ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [FiniteDimensional ℝ E] in
theorem defect_scale (A : Op E F) (P : CompOp E F) (r : ℕ) (h : ℝ) (a d : Slice E) (c : ℝ) :
    defect e A P r h (c • a) (c • d) = (c^2) • defect e A P r h a d := by
  rw [defect,defect,expand_scale,(A h).map_smul_of_tower (c^2),smul_sub,(P h).map_smul,
    LinearMap.smul_apply,(P h a).map_smul,smul_smul,pow_two]


#print axioms CSlice
#print axioms Op
#print axioms CompOp
#print axioms expand
#print axioms defect
#print axioms word_scale
#print axioms slice_scale
#print axioms expand_scale
#print axioms defect_scale
end Model
end Helmholtz.Instability.P1Flow

