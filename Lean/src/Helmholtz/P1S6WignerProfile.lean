import Helmholtz.P1S6WignerDensity
import Helmholtz.P1S6CompactTests

/-! Lemma 6.3, lines 2513–2555. Class C. Pointwise definition of the cross-Wigner transform with the real Weyl midpoint convention. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

variable (f g : CompactTest) (z : ℂ)

def window (y : ℂ) :=
  conj (f.val (z - (2:ℝ)⁻¹ • y)) * g.val (z + (2:ℝ)⁻¹ • y)

theorem window_smooth : ContDiff ℝ ∞ (window f g z) := by
  have hf : ContDiff ℝ ∞ (fun y : ℂ => z - (2:ℝ)⁻¹ • y) := by fun_prop
  have hg : ContDiff ℝ ∞ (fun y : ℂ => z + (2:ℝ)⁻¹ • y) := by fun_prop
  exact (Complex.conjCLE.contDiff.comp (f.property.1.comp hf)).mul (g.property.1.comp hg)

theorem window_compact : HasCompactSupport (window f g z) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 8)
  intro y hy
  have h₁ : ‖z - (2:ℝ)⁻¹ • y‖ ≤ 4 := by
    by_contra! h
    exact hy (by rw [window,f.property.2 _ h,map_zero,zero_mul])
  have h₂ : ‖z + (2:ℝ)⁻¹ • y‖ ≤ 4 := by
    by_contra! h
    exact hy (by rw [window,g.property.2 _ h,mul_zero])
  have he : (z + (2:ℝ)⁻¹ • y)-(z - (2:ℝ)⁻¹ • y) = y := by
    rw [show (z + (2:ℝ)⁻¹ • y)-(z - (2:ℝ)⁻¹ • y) = (2:ℝ)⁻¹ • y + (2:ℝ)⁻¹ • y by abel,
      ← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (congrArg norm he).ge.trans ((norm_sub_le _ _).trans (by linarith))

def wigner (t : ℝ) (ξ : ℂ) := oscillatory t (window f g z) ξ

theorem wigner_summable (ht : 0 < t) :
    Continuous (wigner f g z t) ∧ Integrable (wigner f g z t) :=
  oscillatory_summable ht (window_smooth f g z) (window_compact f g z)

theorem wigner_conj (t : ℝ) (ξ : ℂ) :
    conj (wigner f g z t ξ) = wigner g f z t ξ := by
  rw [wigner,wigner,oscillatory,oscillatory,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [plane,osc,window]
  simp only [map_mul,starRingEnd_self_apply,smul_neg,sub_neg_eq_add,← sub_eq_add_neg,
    ← Complex.exp_conj,Complex.conj_ofReal,inner_neg_left]
  simp [neg_div,mul_comm]
  left
  congr 1
  ring

#print axioms window_smooth
#print axioms window_compact
#print axioms wigner_summable
#print axioms wigner_conj
end Helmholtz.Instability.P1HS

