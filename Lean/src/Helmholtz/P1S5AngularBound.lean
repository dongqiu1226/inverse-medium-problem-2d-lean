import Helmholtz.P1S5AngularProjection

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
For each sign the ℓ¹ Fourier norm has the bound 2 B / √h if
‖v‖∞ ≤ B and h ‖v'‖∞ ≤ B. The proof also gives a square-mean estimate.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
set_option maxHeartbeats 1100000

theorem energy_bound {f : ℝ → ℂ} {B : ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    energy f ≤ B^2 := by
  have hi : (∫ x in (0:ℝ)..2*π, ‖f x‖^2) ≤ ∫ _ in (0:ℝ)..2*π, B^2 :=
    intervalIntegral.integral_mono_on period_pos.le ((hf.norm.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  unfold energy
  refine (mul_le_mul_of_nonneg_left hi (inv_pos.mpr period_pos).le).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ period_pos.ne']

theorem angular_sum {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {h : ℝ} (hh : 0 < h) (σ : Bool) :
    Summable (fun n => ‖coeff f (mode σ n)‖) ∧
      (∑' n, ‖coeff f (mode σ n)‖) ≤ √((2/h) * (energy f + h^2 * energy g)) := by
  have hb := sign_partial hp hd hg hh σ
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hb,
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hb⟩

theorem angular_loss {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {h B : ℝ} (hh : 0 < h) (σ : Bool)
    (h₁ : ∀ x, ‖f x‖ ≤ B) (h₂ : ∀ x, h*‖g x‖ ≤ B) :
    (∑' n, ‖coeff f (mode σ n)‖) ≤ 2*B / √h := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hb := (norm_nonneg _).trans (h₁ 0)
  have h₂' (x) : ‖g x‖ ≤ B/h := (le_div_iff₀ hh).mpr (by rw [mul_comm];exact h₂ x)
  refine (angular_sum hp hd hg hh σ).2.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (mul_le_mul_of_nonneg_left (add_le_add (energy_bound hf h₁)
    (mul_le_mul_of_nonneg_left (energy_bound hg h₂') (sq_nonneg _)))
    (by positivity : 0 ≤ 2/h)).trans_eq ?_
  rw [div_pow (2*B),Real.sq_sqrt hh.le]
  field_simp
  <;> ring

#print axioms energy_bound
#print axioms angular_sum
#print axioms angular_loss
end Helmholtz.P1S5Angular
end
