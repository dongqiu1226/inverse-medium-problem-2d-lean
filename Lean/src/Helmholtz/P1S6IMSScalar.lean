import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lemma 6.2, lines 2310–2332, 2434–2458. Class C. Exact Hilbert-space localization identity and low/high momentum split. -/
noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.Instability.P1HS.Cone

theorem ims {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} (ha : A† = A) (u v : X) :
    ‖A u + v‖^2 = (inner ℂ u (A (A u + v + v))).re + ‖v‖^2 := by
  have hid : (inner ℂ (A u) (A u)).re = ‖A u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [← adjoint_inner_left,ha,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,hid]
  have he := norm_add_sq (𝕜:=ℂ) (A u) v
  simpa only [two_mul,add_assoc] using! he

theorem split_fourier {f : ℂ → ℝ} {D : Set ℂ} {b : ℝ} {μ : Measure ℂ}
    (hf : Integrable f μ) (hg : Integrable (fun ξ => ‖ξ‖^2*f ξ) μ)
    (hd : MeasurableSet D) (hm : μ D ≠ ⊤)
    (hn : ∀ ξ, 0 ≤ f ξ) (hh : ∀ ξ ∉ D, 2 ≤ ‖ξ‖) (hb : ∀ ξ ∈ D, f ξ ≤ b^2) :
    4 * (∫ ξ, f ξ ∂μ) ≤ 4 * μ.real D * b^2 + ∫ ξ, ‖ξ‖^2*f ξ ∂μ := by
  have hi : Integrable (D.indicator (fun _ => 4*b^2)) μ :=
    (integrableOn_const hm).integrable_indicator hd
  rw [← integral_const_mul]
  have ht : 4 * μ.real D * b^2 = ∫ ξ, D.indicator (fun _ => 4*b^2) ξ ∂μ := by
    rw [integral_indicator hd,setIntegral_const,smul_eq_mul]
    ring
  rw [ht,← integral_add hi hg]
  apply integral_mono (hf.const_mul _) (hi.add hg)
  intro ξ
  rw [Pi.add_apply]
  by_cases hx : ξ ∈ D
  · rw [Set.indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (hb ξ hx) (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hn ξ)))
  rw [Set.indicator_of_notMem hx,zero_add]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hh ξ hx]) (hn ξ)

theorem ims_absorb {h C A B D : ℝ} (hh : 0 < h) (hC : 1 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (he : 4*((C*h)^2*A^2) ≤ 4*B^2 + (C*h)^2*(A^2 + h^2*D^2)) :
    h*A ≤ 2*B + h^2*D := by
  have h₁ : (C*h)^2*(h*A)^2 ≤ (C*h)^2*(2*B+h^2*D)^2 := by
    have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg h)
    have h₃ : h^2*B^2 ≤ (C*h)^2*B^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (le_mul_of_one_le_left hh.le hC) _) (sq_nonneg _)
    nlinarith [show 0 ≤ C^2*h^4*B*D by positivity]
  have hpos : 0 < C := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact le_of_mul_le_mul_left h₁ (by positivity)

#print axioms ims
#print axioms split_fourier
#print axioms ims_absorb
end Helmholtz.Instability.P1HS.Cone

