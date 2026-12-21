import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Helmholtz.P1S6ProductJets

/-! Lemma 6.3, lines 2513–2555. Class C. The patch sum has the form χ(z) cos(N y), since cosine is even under each vertical reflection. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {ℓ : E →L[ℝ] ℝ} {N : ℝ} {χ : E → ℝ}

def wave (ℓ : E →L[ℝ] ℝ) (N : ℝ) : E → ℝ := Real.cos ∘ (N • ℓ)

def ripple (ℓ : E →L[ℝ] ℝ) (χ : E → ℝ) (N : ℝ) (x : E) := χ x * Real.cos (N * ℓ x)

theorem wave_smooth (ℓ : E →L[ℝ] ℝ) (N : ℝ) : ContDiff ℝ ∞ (wave ℓ N) :=
  Real.contDiff_cos.comp (N • ℓ).contDiff

theorem ripple_smooth (hχ : ContDiff ℝ ∞ χ) (ℓ : E →L[ℝ] ℝ) (N : ℝ) :
    ContDiff ℝ ∞ (ripple ℓ χ N) :=
  hχ.mul (wave_smooth ℓ N)

theorem wave_bound (hl : ‖ℓ‖ ≤ 1) (hN : 1 ≤ N) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (wave ℓ N) x‖ ≤ N^i := by
  have hp := zero_lt_one.trans_le hN
  apply (pull Real.contDiff_cos (N • ℓ) i x).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans hN)]
  have h := mul_le_of_le_one_right (zero_le_one.trans hN) hl
  exact (mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one i _)).trans
    (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hN) (norm_nonneg _)) h i)

theorem ripple_bound (hl : ‖ℓ‖ ≤ 1) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i (ripple ℓ χ N) x‖ ≤ C*N^i := by
  obtain ⟨C,hC,h⟩ := compact_diff hχ hc n
  refine ⟨2^n*C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC,
    fun N hN i hi x => ?_⟩
  have hq (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j (wave ℓ N) x‖ ≤ N^i :=
    (wave_bound hl hN j x).trans (pow_le_pow_right₀ hN hj)
  exact (smul_bound hχ (wave_smooth ℓ N) (fun j hj => h j (hj.trans hi) x) hq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (zero_le_one.trans hC)) (pow_nonneg (zero_le_one.trans hN) _))

#print axioms wave
#print axioms ripple
#print axioms wave_smooth
#print axioms ripple_smooth
#print axioms wave_bound
#print axioms ripple_bound
end Helmholtz.Instability.P1Flow

