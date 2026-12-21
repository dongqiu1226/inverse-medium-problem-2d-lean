import WFB2Primitive

/-! Lemma 5.5. Turn a curve of linearized optical fields into an
operator on phase paths. The operator depends continuously in operator
norm on the coefficient curve. Its pointwise bound is the hypothesis
needed in the factorial Volterra estimate. -/
noncomputable section
namespace Helmholtz.WFB2.Paths
open scoped unitInterval
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def act (D : C(I,E →L[ℝ] E)) (f : C(I,E)) : C(I,E) where
  toFun t := D t (f t)
  continuous_toFun := D.continuous.clm_apply f.continuous

theorem act_estimate (D : C(I,E →L[ℝ] E)) (f : C(I,E)) (t : I) :
    ‖act D f t‖ ≤ ‖D‖ * ‖f t‖ :=
  ((D t).le_opNorm (f t)).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg _))

def actLinear (D : C(I,E →L[ℝ] E)) : C(I,E) →ₗ[ℝ] C(I,E) where
  toFun := act D
  map_add' f g := ContinuousMap.ext fun t => map_add (D t) (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t => map_smul (D t) c (f t)

theorem act_bound (D : C(I,E →L[ℝ] E)) (f : C(I,E)) : ‖act D f‖ ≤ ‖D‖ * ‖f‖ := by
  apply ((act D f).norm_le (mul_nonneg (norm_nonneg D) (norm_nonneg f))).mpr
  intro t
  exact (act_estimate D f t).trans
    (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg D))

def multiplier (D : C(I,E →L[ℝ] E)) : C(I,E) →L[ℝ] C(I,E) :=
  (actLinear D).mkContinuous ‖D‖ (act_bound D)

def multiplyLinear : C(I,E →L[ℝ] E) →ₗ[ℝ] (C(I,E) →L[ℝ] C(I,E)) where
  toFun := multiplier
  map_add' D F := by
    apply ContinuousLinearMap.ext
    intro f
    exact ContinuousMap.ext fun t => rfl
  map_smul' c D := by
    apply ContinuousLinearMap.ext
    intro f
    exact ContinuousMap.ext fun t => rfl

private theorem multiply_bound (D : C(I,E →L[ℝ] E)) :
    ‖multiplyLinear D‖ ≤ 1 * ‖D‖ := by
  rw [one_mul]
  exact (multiplier (E:=E) D).opNorm_le_bound (norm_nonneg D) (act_bound D)

def multiply : C(I,E →L[ℝ] E) →L[ℝ] (C(I,E) →L[ℝ] C(I,E)) :=
  ⟨multiplyLinear, AddMonoidHomClass.continuous_of_bound (multiplyLinear (E:=E)) 1
    (multiply_bound (E:=E))⟩

theorem multiply_eval (D : C(I,E →L[ℝ] E)) (f : C(I,E)) (t : I) :
    multiply D f t = D t (f t) := rfl

variable [CompleteSpace E]

theorem variational_continuous :
    Continuous (fun D : C(I,E →L[ℝ] E) => (integrate : C(I,E) →L[ℝ] C(I,E)).comp (multiply D)) :=
  continuous_const.clm_comp (multiply (E:=E)).continuous

theorem variational_perturbation (D F : C(I,E →L[ℝ] E)) (f g : C(I,E)) :
    ‖integrate (multiply D f) - integrate (multiply F g)‖ ≤
      ‖D - F‖ * ‖f‖ + ‖F‖ * ‖f - g‖ := by
  rw [← map_sub]
  have h : multiply D f - multiply F g = multiply (D - F) f + multiply F (f - g) := by
    rw [map_sub, map_sub (multiply F)]
    change multiply D f - multiply F g = (multiply D f - multiply F f) + (multiply F f - multiply F g)
    abel
  rw [h]
  exact (primitive_bound _).trans ((norm_add_le _ _).trans
    (add_le_add (act_bound (D - F) f) (act_bound F (f - g))))

#print axioms variational_perturbation
#print axioms act_estimate
#print axioms act_bound
#print axioms multiply_eval
#print axioms variational_continuous
end Helmholtz.WFB2.Paths
end
