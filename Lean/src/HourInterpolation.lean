import HourLowPrior

noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Nontrapping Helmholtz.Simple.Upper Helmholtz.P1S5Flow
open Helmholtz.Data (Medium energyError uniformError)
open MeasureTheory Metric

theorem mass_energy (a b : Medium) {R : ℝ} (hr : 0 < R) :
    lowCost a b R ≤ (turn⁻¹*2*Real.sqrt Real.pi) * (R * energyError a b) := by
  obtain ⟨hi,he⟩ := medium_plancherel a b
  have hd : (∫ ξ in ball (0:ℂ) (2*R), density (mediumProfile a b) ξ) ≤ energyError a b^2 := by
    rw [he]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have ht : 0 < turn := by unfold turn; positivity
  have hp : 0 ≤ energyError a b := norm_nonneg _
  rw [show turn⁻¹*2*Real.sqrt Real.pi * (R*energyError a b) =
    turn⁻¹ * ((2*R)*Real.sqrt Real.pi * energyError a b) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  exact (disk_cauchy (profile_continuous a b) (by positivity : 0 < 2*R)
    ball_subset_closedBall).trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem strong_interp {X Z A m : ℝ} (ha : 0 < A) (hx : 0 < X) (hb : X ≤ A)
    (hm : 5 ≤ m) (h : ∀ R : ℝ, 1 ≤ R → Z ≤ A*(R*X + R^(-m))) :
    Z ≤ A * (A^((1:ℝ)/6) + A^(-(5:ℝ)/6)) * X^((5:ℝ)/6) := by
  let R := (A/X)^((1:ℝ)/6)
  have hr : 1 ≤ R := Real.one_le_rpow ((one_le_div hx).mpr hb) (by norm_num)
  have hr₁ : R*X = A^((1:ℝ)/6)*X^((5:ℝ)/6) := by
    unfold R
    rw [Real.div_rpow ha.le hx.le,div_eq_mul_inv,mul_assoc,← Real.rpow_neg hx.le,
      ← Real.rpow_add_one hx.ne',show -((1:ℝ)/6)+1 = 5/6 by norm_num]
  have hr₂ : R^(-(5:ℝ)) = A^(-(5:ℝ)/6)*X^((5:ℝ)/6) := by
    unfold R
    rw [← Real.rpow_mul (div_nonneg ha.le hx.le),show (1:ℝ)/6 * -5 = -5/6 by norm_num,
      Real.div_rpow ha.le hx.le,div_eq_mul_inv,← Real.rpow_neg hx.le,
      show -(-(5:ℝ)/6) = 5/6 by norm_num]
  refine (h R hr).trans ?_
  rw [mul_assoc A,add_mul,← hr₁,← hr₂]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.rpow_le_rpow_of_exponent_le hr (by linarith))) ha.le

theorem weak_interp {X Y A m : ℝ} (ha : 0 < A) (hx : 0 < X) (hb : X ≤ A)
    (hm : 5 ≤ m) (h : ∀ R : ℝ, 1 ≤ R → X ≤ A*(R^((1:ℝ)/2)*Y + R^(-m))) :
    X^((11:ℝ)/10) ≤ 2*A*(2*A)^((1:ℝ)/10)*Y := by
  let R := (2*A/X)^((1:ℝ)/5)
  have hr : 1 ≤ R := Real.one_le_rpow ((one_le_div hx).mpr (by linarith)) (by norm_num)
  have hc : A*R^(-m) ≤ X/2 := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
      (show -m ≤ -(5:ℝ) by linarith)) ha.le).trans_eq ?_
    unfold R
    rw [← Real.rpow_mul (by positivity),show (1:ℝ)/5 * -5 = -1 by norm_num,Real.rpow_neg_one]
    field_simp
  have h₀ := h R hr
  rw [mul_add] at h₀
  have h₁ : X ≤ 2*A*R^((1:ℝ)/2)*Y := by linarith
  have he : R^((1:ℝ)/2)*X^((1:ℝ)/10) = (2*A)^((1:ℝ)/10) := by
    unfold R
    rw [← Real.rpow_mul (by positivity),show (1:ℝ)/5 * (1/2) = 1/10 by norm_num,
      ← Real.mul_rpow (by positivity) hx.le,div_mul_cancel₀ _ hx.ne']
  calc
    X^((11:ℝ)/10) = X*X^((1:ℝ)/10) := by
      rw [show (11:ℝ)/10 = 1+1/10 by norm_num,Real.rpow_add hx,Real.rpow_one]
    _ ≤ (2*A*R^((1:ℝ)/2)*Y)*X^((1:ℝ)/10) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← he]; ring

def priorPrice (A : ℝ) :=
  max A (max (2*A*(2*A)^((1:ℝ)/10)) (A*(A^((1:ℝ)/6) + A^(-(5:ℝ)/6))))

theorem prior_of_splits {a b : Medium} {A m : ℝ} (hm : 5 ≤ m)
    (ha : 0 < A) (hb : energyError a b ≤ A)
    (hl : ∀ R : ℝ, 1 ≤ R →
      energyError a b ≤ A*(R^((1:ℝ)/2)*weakError a b + R^(-m)))
    (hu : ∀ R : ℝ, 1 ≤ R →
      uniformError a b ≤ A*(R*energyError a b + R^(-m))) :
    Prior a b m (priorPrice A) := by
  have hA : A ≤ priorPrice A := le_max_left _ _
  have hy := weak_nonneg a b
  have h₀ := ha.trans_le hA
  have hx : 0 ≤ energyError a b := norm_nonneg _
  refine ⟨hb.trans hA,?_,?_,fun R hr => (hl R hr).trans
    (mul_le_mul_of_nonneg_right hA (by positivity))⟩
  · rcases hx.eq_or_lt with h|h
    · rw [← h,Real.zero_rpow (by norm_num : (11:ℝ)/10 ≠ 0)]
      positivity
    exact (weak_interp ha h hb hm hl).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hy)
  · rcases hx.eq_or_lt with h|h
    · have he := Data.pointwise_of_zero h.symm
      have hv : a.linf = b.linf := by
        apply Lp.ext
        filter_upwards [a.linf_ae,b.linf_ae] with x h₁ h₂
        rw [h₁,h₂,he]
      rw [uniformError,hv,sub_self,norm_zero]
      positivity
    exact (strong_interp ha h hb hm hu).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end Helmholtz.Simple.Diff
end
