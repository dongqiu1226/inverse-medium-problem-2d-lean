import HourDCone
import WaDual

/-!
The weighted remainder in the positive time integral. A separate
choice of a weighted representative for every time need not be
measurable in time. Extend the bounded functional on the range of
the weight and use Riesz representation after time integration.
-/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {L K M T h E : ℝ} {B W : Op} {a : Plane → ℝ} {z : Signal}

theorem weighted_range (hw : spatial a W) (hk : 0 ≤ K)
    (hz : ∀ g, ‖inner ℂ z g‖ ≤ K*‖W g‖) :
    ∃ v : Signal, ‖v‖ ≤ K ∧ z = W v := by
  let V := LinearMap.range W.toLinearMap
  have hu (g g' : Signal) (h : W g = W g') : inner ℂ z g = inner ℂ z g' := by
    have he := hz (g-g')
    rw [inner_sub_right,map_sub,h,sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  choose r hr using (show ∀ y : V, ∃ x : Signal, W x = y.val from fun y => y.property)
  let J : V →ₗ[ℂ] ℂ :=
    { toFun := fun y => inner ℂ z (r y)
      map_add' := by
        intro x y
        rw [← inner_add_right]
        exact hu _ _ (by rw [hr,map_add,hr,hr]; rfl)
      map_smul' := by
        intro c y
        change inner ℂ z (r (c • y)) = c * inner ℂ z (r y)
        rw [← inner_smul_right]
        exact hu _ _ (by rw [hr,map_smul,hr]; rfl) }
  have hj (y : V) : ‖J y‖ ≤ K*‖y‖ := (hz (r y)).trans_eq (by rw [hr]; rfl)
  obtain ⟨F,hF,hN⟩ := exists_extension_norm_eq V (J.mkContinuous K hj)
  let v := (toDual ℂ Signal).symm F
  have hv (g : Signal) : inner ℂ v g = F g :=
    toDual_symm_apply (𝕜 := ℂ) (y := F)
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [LinearIsometryEquiv.norm_map,hN]
    exact J.mkContinuous_norm_le hk hj
  apply ext_inner_right ℂ
  intro g
  let y : V := ⟨W g,g,rfl⟩
  rw [spatial_symmetric hw,hv]
  exact (hu g (r y) (hr y).symm).trans (hF y).symm

theorem weighted_integral (hw : spatial a W) (hk : 0 ≤ K) (ht : 0 ≤ T)
    {F : ℝ → Signal} (hi : IntervalIntegrable F volume 0 T)
    (hf : ∀ t ∈ Ioc 0 T, ∃ v : Signal, ‖v‖ ≤ K ∧ F t = W v) :
    ∃ v : Signal, ‖v‖ ≤ T*K ∧ (∫ t in (0:ℝ)..T, F t) = W v := by
  apply weighted_range hw (mul_nonneg ht hk)
  intro g
  rw [norm_inner_symm,intervalIntegral.integral_of_le ht,← integral_inner hi.1,
    ← intervalIntegral.integral_of_le ht]
  have hb (t : ℝ) (h : t ∈ uIoc 0 T) : ‖inner ℂ g (F t)‖ ≤ K*‖W g‖ := by
    rw [norm_inner_symm]
    rw [uIoc_of_le ht] at h
    obtain ⟨v,hv,he⟩ := hf t h
    rw [he,spatial_symmetric hw]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht];ring)

variable {«ω» : ℝ → ℝ} {U : ℝ → Op} {f : Signal}

theorem cut_wave_size (U : ℝ → Op) (h E : ℝ) («ω» : ℝ → ℝ)
    (f : Signal) (t : ℝ) (B : Op) :
    ‖B (cutWave U h E «ω» f t)‖ = |«ω» t| * ‖B (U t f)‖ := by
  rw [cutWave,wave,map_smul,map_smul,norm_smul,norm_smul,real_damping,
    Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem terminal_source_bound (ht : 0 ≤ T) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (ho : ∀ t ∈ Ioc 0 T, |deriv «ω» t| ≤ M)
    (hu : ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → ‖U t f‖ ≤ K) :
    ‖cutoffSource U h E T «ω» f‖ ≤ T*M*K := by
  have hb (t : ℝ) (h' : t ∈ uIoc 0 T) : ‖cutWave U h E (deriv «ω») f t‖ ≤ M*K := by
    rw [uIoc_of_le ht] at h'
    by_cases hz : deriv «ω» t = 0
    · simpa [cutWave,hz] using mul_nonneg hm hk
    have he := cut_wave_size U h E (deriv «ω») f t (ContinuousLinearMap.id ℂ Signal)
    exact he.le.trans (mul_le_mul (ho _ h') (hu _ h' hz) (norm_nonneg _) hm)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht];ring)

theorem terminal_weighted (hw : spatial a W) (ht : 0 ≤ T) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (ho : ∀ t ∈ Ioc 0 T, |deriv «ω» t| ≤ M)
    (hd : Continuous (deriv «ω»)) (hc : Continuous (fun t => U t f))
    (hu : ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → ∃ v, ‖v‖ ≤ K ∧ B (U t f) = W v) :
    ∃ v, ‖v‖ ≤ T*M*K ∧ B (cutoffSource U h E T «ω» f) = W v := by
  have hf : Continuous (cutWave U h E (deriv «ω») f) := by
    unfold cutWave wave
    simp_rw [real_damping]
    exact (Complex.continuous_ofReal.comp hd).smul
      ((by fun_prop : Continuous (fun t : ℝ =>
        Complex.exp (((t*E/h:ℝ):ℂ) * Complex.I))).smul hc)
  rw [cutoffSource,oriented_comm B (hf.intervalIntegrable _ _),mul_assoc]
  apply weighted_integral hw (mul_nonneg hm hk) ht ((B.continuous.comp hf).intervalIntegrable _ _)
  intro t ht'
  by_cases hz : deriv «ω» t = 0
  · exact ⟨0,by simpa using mul_nonneg hm hk,by simp [cutWave,hz]⟩
  obtain ⟨v,hv,he⟩ := hu _ ht' hz
  refine ⟨((deriv «ω» t : ℝ) : ℂ) • damp 1 h E 0 t • v,?_,?_⟩
  · rw [norm_smul,norm_smul,real_damping,Complex.norm_exp_ofReal_mul_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ho _ ht') hv (norm_nonneg _) hm
  · simp only [Function.comp_apply,cutWave,wave,map_smul,he]

#print axioms weighted_range
#print axioms weighted_integral
#print axioms terminal_source_bound
#print axioms terminal_weighted
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
