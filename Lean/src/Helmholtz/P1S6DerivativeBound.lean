import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Helmholtz.P1S6Recovery

/-! Lemma 6.3, lines 2513–2555. Class C. The sharp k exponent follows from the incident operator norm. The interpolation and pointwise errors only cost k¹ and k⁰, respectively. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

variable {x : Regime} {m L R : ℕ} {B C D G : ℝ}

theorem absorb {N k U V W : ℝ} {i j : ℕ} (hn : 1 ≤ N) (hk : 1 ≤ k)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) :
    U*k^(3/2:ℝ)*N^i + V*N^j + W*k ≤ (U+V+W)*k^(3/2:ℝ)*N^(i+j) := by
  have hn' := zero_le_one.trans hn
  have hk' := zero_le_one.trans hk
  have hs : k ≤ k^(3/2:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk (by norm_num : (1:ℝ) ≤ 3/2)
  simp only [add_mul]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) (by positivity)) ?_) ?_
  · exact mul_le_mul (le_mul_of_one_le_right hv (hk.trans hs))
      (pow_le_pow_right₀ hn (by omega)) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hs hw).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))

theorem derivative_bound (hh : x.h ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (f : ℝ → F) (g : ℝ → E) (J : E →ₗ[ℝ] F)
    (hd : ∀ i < m+1, ∀ u, |u| ≤ (x.N^3)⁻¹ → DifferentiableAt ℝ (iteratedDeriv i f) u)
    (he : ∀ u, |u| ≤ (x.N^3)⁻¹ → ‖iteratedDeriv (m+1) f u‖ ≤ B*x.h⁻¹^(m+5))
    (ha : ∀ u, |u| ≤ (x.N^3)⁻¹ → ‖f u - J (g u)‖ ≤ C*x.h^(loss m)*x.N^L)
    (hj : ∀ u, ‖J u‖ ≤ D*x.h⁻¹^(3/2:ℝ)*‖u‖)
    (hg : ‖step (increment m x) m g x.b‖ ≤ G*x.N^R) :
    ‖iteratedDeriv m f x.b‖ ≤ (D*G+C*cost m+B)*x.h⁻¹^(3/2:ℝ)*x.N^(R+(3*m+L)) := by
  have hp := x.hp
  have hk := one_le_inv₀ hp |>.mpr hh
  refine (recovery hh hB f g J hd he ha).trans
    (le_trans ?_ (absorb x.hn hk (mul_nonneg hD hG) (show 0 ≤ C*cost m by
      unfold cost;positivity) hB))
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact ((hj _).trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq (by ring)


#print axioms absorb
#print axioms derivative_bound
end Difference
end Helmholtz.Instability.P1Flow

