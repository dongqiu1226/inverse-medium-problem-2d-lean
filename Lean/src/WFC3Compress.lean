import Helmholtz.Data

/-! TeX 2191–2199. Vertical rescaling on the Euclidean plane and the
Lebesgue Jacobian, including the norm inequality needed for H^(5/2). -/
noncomputable section
open Filter MeasureTheory Set Helmholtz.Data
open scoped Topology FourierTransform Real
namespace Helmholtz.Instability.Strip

def compress (v : ℝ) : Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin !![1,0;0,v]).toContinuousLinearMap

theorem compress_apply (v : ℝ) (z : Plane) : compress v z = !₂[z 0,v*z 1] := by
  change Matrix.toEuclideanLin !![1,0;0,v] z = _
  ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin_apply,dotProduct,Fin.sum_univ_two]

theorem compress_det (v : ℝ) : (compress v).det = v := by
  change LinearMap.det (Matrix.toEuclideanLin !![1,0;0,v]) = v
  rw [Matrix.toEuclideanLin_eq_toLin,LinearMap.det_toLin,Matrix.det_fin_two]
  simp

theorem compress_inner (v : ℝ) (x y : Plane) :
    inner ℝ (compress v x) y = inner ℝ x (compress v y) := by
  rw [compress_apply,compress_apply,PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,
    Fin.sum_univ_two]
  change inner ℝ (x 0) (y 0) + inner ℝ (v*x 1) (y 1) =
    inner ℝ (x 0) (y 0) + inner ℝ (x 1) (v*y 1)
  simp only [Real.inner_apply]
  ring

theorem compress_bijective {v : ℝ} (hv : 0 < v) : Function.Bijective (compress v) := by
  have hi : Function.LeftInverse (compress v⁻¹) (compress v) := by
    intro z
    rw [compress_apply,compress_apply]
    ext i
    fin_cases i
    · rfl
    · exact inv_mul_cancel_left₀ hv.ne' (z 1)
  have hj : Function.RightInverse (compress v⁻¹) (compress v) := by
    intro z
    rw [compress_apply,compress_apply]
    ext i
    fin_cases i
    · rfl
    · exact mul_inv_cancel_left₀ hv.ne' (z 1)
  exact ⟨hi.injective,hj.surjective⟩

theorem compress_norm {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) (z : Plane) :
    v * ‖z‖ ≤ ‖compress v z‖ := by
  have hs : (v * ‖z‖)^2 ≤ ‖compress v z‖^2 := by
    rw [compress_apply,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two,Fin.sum_univ_two]
    change v^2 * (‖z 0‖^2 + ‖z 1‖^2) ≤ ‖z 0‖^2 + ‖v*z 1‖^2
    rw [norm_mul,mul_pow,Real.norm_of_nonneg hv.le,mul_add]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hv.le hu)) le_rfl
  nlinarith [norm_nonneg (compress v z)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compress_integral {v : ℝ} (hv : 0 < v) (f : Plane → E) :
    (∫ z : Plane, f z) = v • ∫ z : Plane, f (compress v z) := by
  have hb := compress_bijective hv
  have he := integral_image_eq_integral_abs_det_fderiv_smul (f:=compress v)
    (f':=fun _ => compress v) volume (MeasurableSet.univ : MeasurableSet (Set.univ : Set Plane))
    (fun _ _ => (compress v).hasFDerivAt.hasFDerivWithinAt) hb.1.injOn f
  rw [image_univ,hb.2.range_eq,setIntegral_univ,setIntegral_univ] at he
  simpa only [compress_det,abs_of_pos hv,integral_smul] using he

theorem compress_integrable {v : ℝ} (hv : 0 < v) {f : Plane → E} (hf : Integrable f) :
    Integrable (fun z => f (compress v z)) := by
  have hb := compress_bijective hv
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f:=compress v)
    (f':=fun _ => compress v) volume (MeasurableSet.univ : MeasurableSet (Set.univ : Set Plane))
    (fun _ _ => (compress v).hasFDerivAt.hasFDerivWithinAt) hb.1.injOn f
  rw [image_univ,hb.2.range_eq,integrableOn_univ,integrableOn_univ] at he
  have ht := he.mp hf
  simp only [compress_det,abs_of_pos hv] at ht
  change Integrable (v • (fun z => f (compress v z))) at ht
  simpa only [inv_smul_smul₀ hv.ne'] using ht.smul v⁻¹

theorem compress_fourier {v : ℝ} (hv : 0 < v) {f g : Plane → ℂ}
    (hg : ∀ z : Plane, f (compress v z) = (v:ℂ)^2 * g z) (ξ : Plane) :
    𝓕 f ξ = (v:ℂ)^3 * 𝓕 g (compress v ξ) := by
  rw [Real.fourier_eq',Real.fourier_eq',compress_integral hv,Complex.real_smul]
  simp_rw [compress_inner,hg,smul_eq_mul]
  rw [pow_succ (v:ℂ) 2,mul_comm ((v:ℂ)^2),mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

#print axioms compress_apply
#print axioms compress_det
#print axioms compress_inner
#print axioms compress_bijective
#print axioms compress_norm
#print axioms compress_integral
#print axioms compress_integrable
#print axioms compress_fourier
end Helmholtz.Instability.Strip
end
