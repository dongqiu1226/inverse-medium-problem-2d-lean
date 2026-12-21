import Helmholtz.P1S5AngularSum

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
Use the normalized 2π Fourier coefficients, Parseval's identity, and
the exact integration by parts formula on each nonzero mode.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Finset Set Real
set_option maxHeartbeats 1300000

theorem period_pos : 0 < 2*π := by positivity

def coeff (f : ℝ → ℂ) := fourierCoeffOn period_pos f
def energy (f : ℝ → ℂ) := (2*π)⁻¹ * ∫ x in (0:ℝ)..2*π, ‖f x‖^2

theorem parseval_sign {f : ℝ → ℂ} (hf : Continuous f) (σ : Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖coeff f (mode σ n)‖^2) ≤ energy f := by
  have hL : MemLp f 2 (volume.restrict (Ioc (0:ℝ) (2*π))) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le period_pos.le).mp
        ((hf.norm.pow 2).intervalIntegrable _ _))
  have h : HasSum (fun i => ‖coeff f i‖^2) (energy f) := by
    simpa [energy,coeff,smul_eq_mul] using hasSum_sq_fourierCoeffOn period_pos hL
  have hh := h.summable.sum_le_tsum ((Finset.range N).image (mode σ))
    (fun i _ => sq_nonneg _)
  rwa [h.tsum_eq,Finset.sum_image (mode_inj σ).injOn] at hh

theorem coeff_deriv {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (σ : Bool) (n : ℕ) :
    ‖coeff g (mode σ n)‖ = ((n:ℝ)+1) * ‖coeff f (mode σ n)‖ := by
  have hh := fourierCoeffOn_of_hasDerivAt period_pos (mode_ne σ n)
    (fun x _ => hd x) (hg.intervalIntegrable _ _)
  have he : coeff g (mode σ n) = Complex.I * (mode σ n:ℂ) * coeff f (mode σ n) := by
    unfold coeff
    rw [hh,hp,sub_self,mul_zero,zero_sub]
    push_cast
    have hn : (mode σ n:ℂ) ≠ 0 := by exact_mod_cast mode_ne σ n
    have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    <;> ring
  rw [he,norm_mul,norm_mul,Complex.norm_I,one_mul,mode_norm]

theorem weighted_sum {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (h : ℝ) (σ : Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, W h n * ‖coeff f (mode σ n)‖^2) ≤
      energy f + h^2 * energy g := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  refine le_trans (le_of_eq ?_) (add_le_add (parseval_sign hf σ N)
    (mul_le_mul_of_nonneg_left (parseval_sign hg σ N) (sq_nonneg h)))
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [coeff_deriv hp hd hg,W]
  ring

theorem sign_partial {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {h : ℝ} (hh : 0 < h) (σ : Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖coeff f (mode σ n)‖) ≤
      √((2/h) * (energy f + h^2 * energy g)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hn (n : ℕ) : 0 ≤ W h n * ‖coeff f (mode σ n)‖^2 :=
    mul_nonneg (weight_pos _ _).le (sq_nonneg _)
  refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun n _ => (inv_pos.mpr (weight_pos h n)).le) (fun n _ => hn n) ?_)
    (mul_le_mul (inverse_sum hh N) (weighted_sum hp hd hg h σ N)
      (sum_nonneg fun n _ => hn n) (by positivity))
  intro n _
  rw [inv_mul_cancel_left₀ (weight_pos h n).ne']

#print axioms period_pos
#print axioms parseval_sign
#print axioms coeff_deriv
#print axioms weighted_sum
#print axioms sign_partial
end Helmholtz.P1S5Angular
end
