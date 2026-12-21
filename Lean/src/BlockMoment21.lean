import CompositionTests21

/-! A matrix estimate gives a one-sided operator estimate at a cost
of two powers of the degree. The sum is over degree spaces. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


theorem degree_weight_sum : Summable degreeWeight := by
  convert! (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num) using 1
  funext i
  rw [degreeWeight,Real.rpow_two,sq_abs]

def mass : ℝ := ∑' i, degreeWeight i

theorem mass_nonneg : 0 ≤ mass :=
  tsum_nonneg (fun i => by unfold degreeWeight; positivity)

section Abstract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : SphereChart E}

def MatrixBound (Z : SphereChart E) (T : E →L[ℂ] E) (l : ℕ) (C : ℝ) : Prop :=
  ∀ i j : ℕ, ∀ x ∈ Z.D i, ∀ y ∈ Z.D j,
    (1+(i:ℝ)+j)^l * ‖inner ℂ (T x) y‖ ≤ C*‖x‖*‖y‖

theorem one_side (d : Resolution Z) {T : E →L[ℂ] E} {l : ℕ} {C : ℝ}
    (hc : 0 ≤ C) (h : MatrixBound Z T (l+2) C) (i : ℕ) (x : E) (hx : x ∈ Z.D i) :
    (1+(i:ℝ))^l * ‖T x‖ ≤ C * mass * ‖x‖ := by
  have est (j : ℕ) :
      ‖inner ℂ (T x) (d.mode j (T x))‖ ≤
        (C*‖x‖*‖T x‖/(1+(i:ℝ))^l) * degreeWeight j := by
    have hj : ‖d.mode j (T x)‖ ≤ ‖T x‖ :=
      ((d.mode j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (isolate d j).1)
    rw [degreeWeight,div_mul_div_comm,mul_one,le_div_iff₀ (by positivity),mul_comm]
    have hi : (1+(i:ℝ))^l * ((j:ℝ)+1)^2 ≤ (1+(i:ℝ)+j)^(l+2) := by
      rw [pow_add]
      gcongr ?_ ^ l * ?_ ^ 2
      · exact le_add_of_nonneg_right (by positivity)
      · linarith [Nat.cast_nonneg (α:=ℝ) i]
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans
      ((h i j x hx _ (d.degree j _)).trans (mul_le_mul_of_nonneg_left hj (by positivity)))
  have sum := (innerSL ℂ (T x)).hasSum (d.synthesis (T x))
  have he := (tsum_of_norm_bounded
    (degree_weight_sum.hasSum.mul_left (C*‖x‖*‖T x‖/(1+(i:ℝ))^l)) est)
  have ht : ∑' j, inner ℂ (T x) (d.mode j (T x)) = inner ℂ (T x) (T x) := sum.tsum_eq
  rw [ht,show ‖inner ℂ (T x) (T x)‖ = ‖T x‖^2 by simp [inner_self_eq_norm_sq_to_K],
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  by_cases hz : T x = 0
  · rw [hz,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hc mass_nonneg) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  unfold mass
  linarith only [he]

variable [CompleteSpace E]

theorem MatrixBound.star_bound {T : E →L[ℂ] E} {l : ℕ} {C : ℝ}
    (h : MatrixBound Z T l C) : MatrixBound Z (adjoint T) l C := by
  intro i j x hx y hy
  rw [adjoint_inner_left,norm_inner_symm,show 1+(i:ℝ)+j = 1+(j:ℝ)+i by ring]
  exact (h j i y hy x hx).trans_eq (by ring)

theorem moment_product (d : Resolution Z) {U V : E →L[ℂ] E} {l : ℕ} {C D : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : MatrixBound Z U (l+2) C)
    (hv : MatrixBound Z V (l+2) D) :
    MatrixBound Z (U.comp V) l (C*D*mass^2) := by
  intro i j x hx y hy
  rw [comp_apply,← adjoint_inner_right]
  have ht : (1+(i:ℝ)+j)^l ≤ (1+(i:ℝ))^l * (1+(j:ℝ))^l := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) j)]
  refine (mul_le_mul ht (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact (mul_le_mul (one_side d hd hv i x hx) (one_side d hc hu.star_bound j y hy)
    (by positivity) (mul_nonneg (mul_nonneg hd mass_nonneg) (norm_nonneg _))).trans_eq (by ring)

end Abstract
#print axioms moment_product
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
