import ConnectingRays

/- Lower bound on the energy of a comparison curve. The constants
correspond to the same small-perturbation neighborhood used for the
two-point estimates. All velocities and positions are vectors in the
physical plane. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

theorem remainder_estimate {m : Plane → ℝ} (hm : Differentiable ℝ m)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (x y : Plane) :
    |m y-m x-fderiv ℝ m x (y-x)| ≤ ‖y-x‖^2/2000 := by
  let G := fun z => m z-fderiv ℝ m x (z-x)
  let D := closedBall x ‖y-x‖
  have hh (z : Plane) : HasFDerivAt G (fderiv ℝ m z-fderiv ℝ m x) z := by
    have hl := (fderiv ℝ m x).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)
    simpa [G,Function.comp_def,Pi.sub_def] using ((hm z).hasFDerivAt.sub hl)
  have hf (z : Plane) (_ : z ∈ D) : DifferentiableAt ℝ G z :=
    (hh z).differentiableAt
  have hb (z : Plane) (hz : z ∈ D) : ‖fderiv ℝ G z‖ ≤ ‖y-x‖/2000 := by
    rw [(hh z).fderiv]
    have ht : dist z x ≤ ‖y-x‖ := hz
    rw [dist_eq_norm] at ht
    exact (hd z x).trans (by linarith)
  have hx : x ∈ D := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ D := by simp [D,mem_closedBall,dist_eq_norm]
  have hi := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le hf hb hx hy
  simp only [G,sub_self,map_zero,sub_zero,Real.norm_eq_abs] at hi
  rw [sub_right_comm]
  exact hi.trans_eq (by ring)

theorem calibration_scalar {a b H d s V Z U A B : ℝ}
    (hb : 1/2 ≤ b) (hd : 0 ≤ d) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ V) (hV : V ≤ 6) (hz : 0 ≤ Z) (hu : 0 ≤ U)
    (h₁ : |b-a| ≤ Z/2000) (h₂ : |b-a-H| ≤ Z^2/2000)
    (h₃ : |A| ≤ V*U) (h₄ : |B| ≤ Z*U) :
    0 ≤ b*U^2 + 2*d*(b-a)*A + d^2*(b-a-H)*V^2 +
          (d*Z)^2/8 + d*s*B/4 := by
  have hI : -(6*Z*U/2000) ≤ (b-a)*A := by
    have h := mul_le_mul h₁ (h₃.trans (mul_le_mul_of_nonneg_right hV hu))
      (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  have hII : -(36*Z^2/2000) ≤ (b-a-H)*V^2 := by
    have h := mul_le_mul h₂ (pow_le_pow_left₀ hv hV 2) (sq_nonneg _) (by positivity)
    rw [← abs_of_nonneg (sq_nonneg V),← abs_mul] at h
    linarith [(abs_le.mp h).1]
  have hIII : -(Z*U) ≤ s*B := by
    have h := mul_le_mul (show |s| ≤ 1 by rw [abs_of_nonneg hs.1]; exact hs.2)
      h₄ (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at h
    exact (abs_le.mp h).1
  have hq : 0 ≤ (1/2:ℝ)*U^2 - 12/2000*(d*Z)*U - 36/2000*(d*Z)^2 +
      (d*Z)^2/8 - d*Z*U/4 := by
    linarith [sq_nonneg (U-(32/125)*d*Z),sq_nonneg (d*Z)]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg U),
    mul_le_mul_of_nonneg_left hI hd, mul_le_mul_of_nonneg_left hII (sq_nonneg d),
    mul_le_mul_of_nonneg_left hIII hd]

theorem calibration_vectors {m : Plane → ℝ} (hm : Differentiable ℝ m)
    (hl : ∀ z, 1/2 ≤ m z)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hg : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    {s d : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (x y V W : Plane) (hv : ‖V‖ ≤ 6) :
    m x*‖V‖^2*d^2 + d*(2*m x*inner ℝ V W + d*‖V‖^2*fderiv ℝ m x (y-x)
      - d*‖y-x‖^2/8 - s*inner ℝ (y-x) W/4) ≤ m y*‖d • V + W‖^2 := by
  have h₁ : |inner ℝ V W| ≤ ‖V‖*‖W‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have h₂ : |inner ℝ (y-x) W| ≤ ‖y-x‖*‖W‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have h := calibration_scalar (hl y) hd hs (norm_nonneg _) hv (norm_nonneg _)
    (norm_nonneg _) (hf y x) (remainder_estimate hm hg x y) h₁ h₂
  have he : ‖d • V + W‖^2 = d^2*‖V‖^2 + 2*d*inner ℝ V W + ‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm W V,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  linarith

#print axioms remainder_estimate
#print axioms calibration_scalar
#print axioms calibration_vectors
end Helmholtz.Concentration.Virial
end
