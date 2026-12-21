import NextB2Back

/-! Continuous-frequency counterpart of the square Fourier series
in main.tex 1698–1704. After the order-one-half modulation loss
the remaining envelope has exponent 5/2 in dimension two. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data MeasureTheory Filter FourierTransform
open Helmholtz.Interfaces.RayCompactness
open scoped Real
set_option maxHeartbeats 2300000

variable {F : Plane → SpectrumE} {A : ℝ}

theorem tail_pos (ξ : Plane) : 0 < tail ξ := by unfold tail;positivity
theorem tail_meas : Measurable tail := by unfold tail;fun_prop
def integrateCost : ℝ := 1+∫ z, tail z
theorem integrate_pos : 0 < integrateCost :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun z => (tail_pos z).le)

def rescaled (F : Plane → SpectrumE) (z ξ : Plane) :=
  rootMass positiveE (F z) ξ/tail z
def mixedMass (F : Plane → SpectrumE) (p : Plane × Plane) :=
  tail p.1*(rescaled F p.1 p.2)^2

theorem mass_row (h : ∀ z, MassE (F z) positiveE (A*tail z)) (z : Plane) :
    Integrable (fun ξ => mixedMass F (z,ξ)) ∧
      (∫ ξ, mixedMass F (z,ξ)) ≤ A^2*tail z := by
  have hs := (positive_iff (h z).meas).mpr (h z)
  have he : (fun ξ => mixedMass F (z,ξ)) =
      fun ξ => (tail z)⁻¹ * (rootMass positiveE (F z) ξ)^2 := by
    funext ξ
    have hp := tail_pos z
    unfold mixedMass rescaled
    field_simp
  rw [he]
  refine ⟨hs.int.const_mul _,?_⟩
  rw [integral_const_mul]
  have ht := tail_pos z
  exact (mul_le_mul_of_nonneg_left hs.bound (inv_nonneg.mpr ht.le)).trans_eq
    (by field_simp)

theorem mass_joint (hm : Measurable (Function.uncurry F))
    (h : ∀ z, MassE (F z) positiveE (A*tail z)) :
    Integrable (mixedMass F) (volume.prod volume) := by
  have hr : Measurable (Function.uncurry (rescaled F)) :=
    (((weight_continuous.measurable.sqrt.comp measurable_snd).mul hm.norm).div
      (tail_meas.comp measurable_fst))
  have hh : Measurable (mixedMass F) :=
    (tail_meas.comp measurable_fst).mul (hr.pow_const 2)
  refine (integrable_prod_iff hh.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun z => (mass_row h z).1,?_⟩
  refine (tail_integrable.const_mul (A^2)).mono_nonneg
    (hh.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
    (Eventually.of_forall fun z => integral_nonneg fun ξ => norm_nonneg _) ?_
  filter_upwards with z
  have hp (ξ : Plane) : 0 ≤ mixedMass F (z,ξ) :=
    mul_nonneg (tail_pos _).le (sq_nonneg _)
  simp_rw [Real.norm_of_nonneg (hp _)]
  exact (mass_row h z).2

def integrated (F : Plane → SpectrumE) (ξ : Plane) := ∫ z, F z ξ

theorem average_positive (hm : Measurable (Function.uncurry F))
    (ha : 0 ≤ A) (h : ∀ z, MassE (F z) positiveE (A*tail z)) :
    MassE (integrated F) positiveE (integrateCost*A) := by
  have hi := mass_joint hm h
  have he : Measurable (integrated F) :=
    (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  let b := fun ξ => positiveE ξ * ‖integrated F ξ‖^2
  have hb : Measurable b := weight_continuous.measurable.mul (he.norm.pow_const 2)
  have hp (ξ : Plane) : 0 ≤ b ξ := mul_nonneg (weightE_pos ξ).le (sq_nonneg _)
  have hle : ∀ᵐ ξ ∂volume, b ξ ≤ integrateCost * (∫ z, mixedMass F (z,ξ)) := by
    filter_upwards [hi.prod_left_ae] with ξ hx
    have h₀ : root ξ * ‖integrated F ξ‖ ≤ 0 + ∫ z, tail z * rescaled F z ξ := by
      have heq (z : Plane) : tail z * rescaled F z ξ = root ξ*‖F z ξ‖ :=
        mul_div_cancel₀ _ (tail_pos _).ne'
      simp_rw [heq]
      rw [zero_add,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (root_pos ξ).le
    have hu := P1S5Young.average_square
      (mul_nonneg (root_pos ξ).le (norm_nonneg _)) (fun z => (tail_pos z).le)
      (fun z => div_nonneg (mul_nonneg (root_pos ξ).le (norm_nonneg (F z ξ))) (tail_pos z).le)
      tail_integrable (show Integrable (fun z => tail z*(rescaled F z ξ)^2) volume from hx) rfl h₀
    rw [zero_pow (by decide),zero_add,mul_pow,root_sq] at hu
    exact hu
  have hj := hi.integral_prod_right.const_mul integrateCost
  have hk : Integrable b := hj.mono_nonneg hb.aestronglyMeasurable
    (Eventually.of_forall hp) hle
  refine ⟨mul_nonneg integrate_pos.le ha,he,hk,(integral_mono_ae hk hj hle).trans ?_⟩
  rw [integral_const_mul,← integral_integral_swap (f:=fun z ξ => mixedMass F (z,ξ)) hi]
  have hh := integral_mono hi.integral_prod_left (tail_integrable.const_mul (A^2))
    (fun z => (mass_row h z).2)
  rw [integral_const_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh integrate_pos.le).trans ?_
  rw [mul_pow,sq integrateCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg A))) integrate_pos.le

end Helmholtz.Simple.Upper.HalfOrder
end
