import WFC1Transport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! main.tex 2401–2424. Localized Duhamel estimate for Lemma 6.2.
Keep the target cutoff on the outside: D−ν need not be small near
the spatial cutoff. The variable d denotes (D−ν)w_c. -/
noncomputable section
open MeasureTheory Set
open scoped Real
namespace Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X]

def localizedKernel (U : ℝ → E →L[ℂ] E) (C : E →L[ℂ] E)
    (A : E →L[ℂ] X) (ν : ℝ) (d : E) (t : ℝ) : X :=
  turn (-(t*ν)) • A (U (π-t) (C d))

/-- The two losses are kept separate. In the second term a polynomially
large global defect can be paid for by improving the off-ray bound. -/
theorem local_integral (U : ℝ → E →L[ℂ] E) (C B : E →L[ℂ] E)
    (A : E →L[ℂ] X) (ν : ℝ) (d : E) {K η δ H : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hd : ‖d‖ ≤ H) (hB : ‖B d‖ ≤ δ)
    (hnear : ∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (U s (C v))‖ ≤ K * ‖v‖)
    (hfar : ∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (U s (C (v-B v)))‖ ≤ η * ‖v‖) :
    ‖∫ t in (0:ℝ)..π, localizedKernel U C A ν d t‖ ≤ (K*δ+η*H)*π := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*δ+η*H) ?_).trans_eq ?_
  · intro t ht
    rw [uIoc_of_le Real.pi_pos.le] at ht
    have hs : π-t ∈ Icc (0:ℝ) π := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩
    rw [localizedKernel,norm_smul,turn_unit,one_mul]
    have split : A (U (π-t) (C d)) =
        A (U (π-t) (C (B d))) + A (U (π-t) (C (d-B d))) := by
      rw [← map_add,← map_add,← map_add,add_comm (B d),sub_add_cancel]
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add
      ((hnear _ hs _).trans (mul_le_mul_of_nonneg_left hB hK))
      ((hfar _ hs _).trans (mul_le_mul_of_nonneg_left hd hη)))
  · rw [sub_zero,abs_of_pos Real.pi_pos]

/-- Duhamel's identity is used only for the localized, spectrally
cut off wave. Both endpoint cutoff errors are retained. -/
theorem localized_half {D : ℕ → Submodule ℂ E} {U : ℝ → E →L[ℂ] E}
    {P : E →L[ℂ] E} (hspec : Degrees D U P) (C B : E →L[ℂ] E)
    (A : E →L[ℂ] X) (ν : ℝ) (w d : E) (x y : X)
    {K η δ H ε₁ ε₂ : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hd : ‖d‖ ≤ H) (hB : ‖B d‖ ≤ δ)
    (hnear : ∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (U s (C v))‖ ≤ K * ‖v‖)
    (hfar : ∀ s ∈ Icc (0:ℝ) π, ∀ v, ‖A (U s (C (v-B v)))‖ ≤ η * ‖v‖)
    (hduh : A (U π (C w)) - turn (-(π*ν)) • A (C w) =
      (-Complex.I) • (∫ t in (0:ℝ)..π, localizedKernel U C A ν d t))
    (hx : ‖x-A (C w)‖ ≤ ε₁) (hy : ‖y-A (P (C w))‖ ≤ ε₂) :
    ‖x-factor ν • y‖ ≤ ε₁ + (K*δ+η*H)*π + ε₂ := by
  have hm : ‖A (C w) - factor ν • A (P (C w))‖ ≤ (K*δ+η*H)*π := by
    rw [half_difference,norm_sub_rev]
    rw [spectral_half hspec,map_smul] at hduh
    rw [hduh,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact local_integral U C B A ν d hK hη hd hB hnear hfar
  have h₁ := dist_triangle x (A (C w)) (factor ν • A (P (C w)))
  have h₂ := dist_triangle x (factor ν • A (P (C w))) (factor ν • y)
  simp only [dist_eq_norm] at h₁ h₂
  rw [← smul_sub,norm_smul,factor_norm,one_mul,norm_sub_rev _ y] at h₂
  exact h₂.trans (add_le_add (h₁.trans (add_le_add hx hm)) hy)

end Helmholtz.Instability.Sphere
