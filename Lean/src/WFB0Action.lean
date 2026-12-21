import P1AffineEndpoint

/- Affine endpoint problem for Appendix B.2. A time-dependent quadratic
correction to the first variation controls all comparison velocities. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set MeasureTheory Metric
open scoped RealInnerProductSpace

theorem action_bound {s m n d : ℝ} {v b w P D : Plane}
    (hs : s ∈ seg) (hn : 1/2 ≤ n) (hv : ‖v‖ ≤ 1)
    (hp : P = m • v) (hd : d^2 = m * ‖v‖^2)
    (hl : |n-m| ≤ ‖b‖ / 1024)
    (ht : 2 * ⟪D,b⟫ ≤ (n-m) * ‖v‖^2 + ‖b‖^2 / 1024) :
    d^2 + 2 * (⟪D,b⟫ + ⟪P,w⟫) -
      (‖b‖^2 + s * (⟪w,b⟫ + ⟪b,w⟫)) / 16 ≤ n * ‖v+w‖^2 := by
  have h₁ : |(n-m)*⟪v,w⟫| ≤ ‖b‖ / 1024 * ‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul hl ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)) (abs_nonneg _) (by positivity)
  have h₂ : |s*⟪w,b⟫| ≤ ‖w‖ * ‖b‖ := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_real_inner_le_norm _ _)
  rw [hd,hp,real_inner_smul_left,real_inner_comm w b,norm_add_sq_real]
  linarith only [ht,(abs_le.mp h₁).1,(abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_right hn (sq_nonneg ‖w‖),
    sq_nonneg (‖b‖ - 2*‖w‖), sq_nonneg ‖w‖, sq_nonneg ‖b‖,
    mul_nonneg (norm_nonneg b) (norm_nonneg w)]

#print axioms action_bound
end Helmholtz.Concentration.BTwo.Ge
end

