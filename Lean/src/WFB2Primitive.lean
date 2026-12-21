import Mathlib

/-! Unit-interval integration as a bounded linear map, for the
geodesic equation and the normalized velocity near the diagonal. -/
noncomputable section
namespace Helmholtz.WFB2.Paths
open MeasureTheory Set
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def clamp (s : ℝ) : I := projIcc 0 1 zero_le_one s

theorem clamp_continuous : Continuous clamp := continuous_projIcc (h:=zero_le_one)

theorem clamp_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : clamp s = ⟨s,hs⟩ :=
  projIcc_of_mem zero_le_one hs

def primitive (f : C(I,E)) : C(I,E) where
  toFun t := ∫ s in (0:ℝ)..(t:ℝ), f (clamp s)
  continuous_toFun :=
    (intervalIntegral.continuous_primitive (μ:=volume)
      (f:=fun s => f (clamp s))
      (fun a b => (f.continuous.comp clamp_continuous).intervalIntegrable a b) 0).comp
      continuous_subtype_val

theorem primitive_pointwise (f : C(I,E)) (t : I) :
    ‖primitive f t‖ ≤ ‖f‖ * (t:ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(t:ℝ)) (f:=fun s => f (clamp s)) (fun s _ => f.norm_coe_le_norm _)
  rwa [sub_zero,abs_of_nonneg t.property.1] at h

theorem primitive_bound (f : C(I,E)) : ‖primitive f‖ ≤ ‖f‖ := by
  apply ((primitive f).norm_le (norm_nonneg _)).mpr
  intro t
  exact (primitive_pointwise f t).trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

def primitiveLinear : C(I,E) →ₗ[ℝ] C(I,E) where
  toFun := primitive
  map_add' f g := by
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_add
      ((f.continuous.comp clamp_continuous).intervalIntegrable 0 (t:ℝ))
      ((g.continuous.comp clamp_continuous).intervalIntegrable 0 (t:ℝ))
  map_smul' c f := by
    apply ContinuousMap.ext
    intro t
    change (∫ s in (0:ℝ)..(t:ℝ), c • f (clamp s)) =
      c • ∫ s in (0:ℝ)..(t:ℝ), f (clamp s)
    rw [intervalIntegral.integral_smul]

def integrate : C(I,E) →L[ℝ] C(I,E) :=
  primitiveLinear.mkContinuous 1 fun f => by rw [one_mul]; exact primitive_bound f

theorem integrate_apply (f : C(I,E)) (t : I) :
    integrate f t = ∫ s in (0:ℝ)..(t:ℝ), f (clamp s) := rfl

theorem integrate_bound : ‖(integrate : C(I,E) →L[ℝ] C(I,E))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact primitive_bound f

theorem integrate_derivative (z : ℝ → E) (f : C(I,E))
    (hz : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt z (f (clamp s)) s) (t : I) :
    integrate f t = z (t:ℝ) - z 0 := by
  rw [integrate_apply]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact hz s ⟨hs.1,hs.2.trans t.property.2⟩
  exact (f.continuous.comp clamp_continuous).intervalIntegrable _ _

#print axioms clamp_continuous
#print axioms clamp_mem
#print axioms primitive_pointwise
#print axioms primitive_bound
#print axioms integrate_apply
#print axioms integrate_bound
#print axioms integrate_derivative
end Helmholtz.WFB2.Paths
end
