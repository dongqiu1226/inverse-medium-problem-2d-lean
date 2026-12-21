import Helmholtz.P1S6Generator

/-! Section 6, lines 2281–2294 and 2489–2510, C. The normalized
flux pairing in the unnormalized arc-length convention. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.Instability.P1HS
variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X)

def gamma : ℂ := Complex.I / (4 * (Real.pi:ℂ))

theorem gamma_norm : ‖gamma‖ ≤ 1 := by
  rw [gamma,norm_div,Complex.norm_I,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  rw [show ‖(4:ℂ)‖ = 4 by norm_num]
  have := Real.pi_gt_three
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem gamma_star : star gamma = -gamma := by
  simp [gamma,neg_div]

theorem include_smul (a : ℂ) (v : Columns ι Y) :
    includeHS b (a • v) = a • includeHS b v := by
  apply eq_of_columns b
  intro i
  rw [smul_apply,column,column]
  rfl

theorem normalized :
    ∃ pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X,
      (∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v)) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖includeHS b u‖ * ‖v‖) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖) := by
  obtain ⟨p,hp,ha,hb⟩ := pairing (Y := Y) b
  have h (u v) : ‖gamma • p u v‖ ≤ ‖p u v‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right gamma_norm (norm_nonneg _)).trans_eq (one_mul _)
  refine ⟨gamma • p, ?_, fun u v => (h u v).trans (ha u v),
    fun u v => (h u v).trans (hb u v)⟩
  intro u v
  change includeHS b (gamma • p u v) = _
  rw [include_smul,hp]

variable {pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X}
  (hp : ∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v))

include hp in
theorem pair_skew (u v : Columns ι Y) :
    star (includeHS b (pair u v)) = -includeHS b (pair v u) := by
  rw [hp,hp,star_smul,gamma_star,neg_smul,star_eq_adjoint,adjoint_comp,adjoint_adjoint]

include hp in
theorem pair_right {u v w : Columns ι Y} (A : X →L[ℂ] X)
    (hw : includeHS b w = includeHS b v ∘L A) :
    includeHS b (pair u w) = includeHS b (pair u v) * A := by
  rw [hp,hw,hp,smul_mul_assoc]
  rfl

include hp in
theorem pair_adjoint {u v w z : Columns ι Y} (G : Y →L[ℂ] Y)
    (hu : includeHS b u = G ∘L includeHS b w)
    (hz : includeHS b z = G† ∘L includeHS b v) :
    pair u v = pair w z := by
  apply faithful b
  rw [hp,hp,hu,hz,adjoint_comp]
  rfl

include hp in
theorem pair_jump {I u v w z : Columns ι Y} (G : Y →L[ℂ] Y) (k : ℝ)
    (hj : G - G† = ((k:ℂ)^2 * gamma) • (includeHS b I ∘L (includeHS b I)†))
    (hu : includeHS b u = G ∘L includeHS b w)
    (hv : includeHS b v = G† ∘L includeHS b w)
    (hz : includeHS b z =
      includeHS b I ∘L includeHS b ((k^2:ℝ) • pair I w)) :
    u - v = z := by
  apply faithful b
  rw [map_sub,hu,hv,hz,← sub_comp,hj,map_smul,hp,← Complex.coe_smul,
    Complex.ofReal_pow,smul_smul]
  ext x
  simp

#print axioms gamma_norm
#print axioms gamma_star
#print axioms include_smul
#print axioms normalized
#print axioms pair_skew
#print axioms pair_right
#print axioms pair_adjoint
#print axioms pair_jump
end Helmholtz.Instability.P1HS
