import Helmholtz.P1S4Diagonal

/-! Lemma 4.4, C. Replace the absolute angle of the second
momentum by the relative angle. Translation preserves the
unnormalized angular integral over a full period. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.P1S4Circle
open scoped Real
namespace Helmholtz.P1S4Radial

def rotate (ξ : Plane) (r θ : ℝ) : Plane :=
  coord.symm (circleMap 0 r θ * coord ξ)

theorem shift (ξ : Plane) (r θ : ℝ) :
    rotate ξ r θ = ray (r*‖ξ‖) (θ + Complex.arg (coord ξ)) := by
  unfold rotate ray
  apply congrArg coord.symm
  simp only [circleMap,zero_add,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  have he := Complex.norm_mul_exp_arg_mul_I (coord ξ)
  rw [LinearIsometryEquiv.norm_map] at he
  conv_lhs => rw [← he]
  ring

theorem period (g : Plane → ℂ) (R t : ℝ) :
    (∫ θ in Ioc (-π) π, g (ray R (θ+t))) = ∫ θ in Ioc (-π) π, g (ray R θ) := by
  let F := fun u => g (ray R u)
  have hF : Function.Periodic F (2*π) := by
    intro x
    simp only [F,ray,periodic_circleMap 0 R x]
  have h := hF.intervalIntegral_add_eq (-π+t) (-π)
  rw [show -π+t+2*π = π+t by ring,show -π+2*π = π by ring] at h
  rw [← intervalIntegral.integral_comp_add_right F t,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at h
  exact h

theorem relative {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (g : Plane → ℂ) (ξ : Plane) :
    shell n g (‖ξ‖^2/m) =
      (n:ℂ)/2 * ∫ θ in Ioc (-π) π, g (rotate ξ (Real.sqrt (n/m)) θ) := by
  have he : Real.sqrt (n * (‖ξ‖^2/m)) = Real.sqrt (n/m) * ‖ξ‖ := by
    rw [show n * (‖ξ‖^2/m) = n/m * ‖ξ‖^2 by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]
  simp_rw [shell,he,shift,period]

theorem sum_coord (ξ : Plane) (r θ : ℝ) :
    coord (ξ + rotate ξ r θ) = circleMap 1 r θ * coord ξ := by
  rw [map_add,rotate,LinearIsometryEquiv.apply_symm_apply]
  simp [circleMap,add_mul]

theorem undo {r θ : ℝ} (hu : circleMap 1 r θ ≠ 0) (ξ : Plane) :
    param (ξ + rotate ξ r θ) r θ = ξ := by
  rw [param,sum_coord,mul_div_cancel_left₀ _ hu,LinearIsometryEquiv.symm_apply_apply]

theorem similarity (d : ℂ) (g : Plane → ℂ) :
    (∫ ξ, g (coord.symm (d * coord ξ))) = (‖d‖^2)⁻¹ • ∫ ζ, g ζ := by
  let U := (coord.trans (rotation (Circle.exp (Complex.arg d)))).trans coord.symm
  have h (ξ : Plane) : coord.symm (d * coord ξ) = ‖d‖ • U ξ := by
    change coord.symm (d * coord ξ) = ‖d‖ • coord.symm
      (rotation (Circle.exp (Complex.arg d)) (coord ξ))
    rw [← map_smul,rotation_apply,Circle.coe_exp,Complex.real_smul,
      ← mul_assoc,Complex.norm_mul_exp_arg_mul_I]
  simp_rw [h]
  have hs := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun η => g (‖d‖ • η))
  refine hs.trans ?_
  rw [Measure.integral_comp_smul_of_nonneg volume g ‖d‖ (hR := norm_nonneg _),
    finrank_euclideanSpace_fin]

#print axioms shift
#print axioms period
#print axioms relative
#print axioms sum_coord
#print axioms undo
#print axioms similarity
end Helmholtz.P1S4Radial
end
