import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Helmholtz.P1S6EmissionJets

/-! Lemma 6.3, lines 2513–2555. Class C. One step of nonstationary phase in a constant direction. The smooth reciprocal need agree with the inverse derivative only on the nonzero amplitude. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Emission
open MeasureTheory Filter
open scoped Topology

open Complex

def osc (t : ℝ) (φ : E → ℝ) (y : E) := Complex.exp ((φ y:ℂ) * (I/(t:ℂ)))

variable {t : ℝ} {φ b : E → ℝ} {a : E → ℂ}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem osc_norm (t : ℝ) (φ : E → ℝ) (y : E) : ‖osc t φ y‖ = 1 := by
  rw [osc,← mul_div_assoc,← div_mul_eq_mul_div,← Complex.ofReal_div,Complex.norm_exp_ofReal_mul_I]

theorem osc_smooth (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : ContDiff ℝ ∞ (osc t φ) :=
  ((Complex.ofRealCLM.contDiff.comp hφ).mul contDiff_const).cexp

theorem osc_df (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (y v : E) :
    fderiv ℝ (osc t φ) y v = osc t φ y * ((fderiv ℝ φ y v : ℂ) * (I/(t:ℂ))) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp y
    (hφ.differentiable (by simp) y).hasFDerivAt).mul_const (I/(t:ℂ))
  rw [show fderiv ℝ (osc t φ) y = _ from h.cexp.fderiv]
  rw [mul_comm (↑((fderiv ℝ φ y) v) : ℂ)]
  rfl

def step (v : E) (b : E → ℝ) (a : E → ℂ) (y : E) :=
  fderiv ℝ (fun z => b z • a z) y v

theorem step_support (v : E) (b : E → ℝ) (a : E → ℂ) : tsupport (step v b a) ⊆ tsupport a := by
  refine (tsupport_fderiv_apply_subset ℝ v).trans ?_
  apply closure_mono
  intro y hy
  exact fun he => hy (smul_eq_zero_of_right _ he)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [Measure.IsAddHaarMeasure μ]

theorem compact_parts {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (v : E) :
    (∫ y, f y * fderiv ℝ g y v ∂μ) = -∫ y, fderiv ℝ f y v * g y ∂μ := by
  have h₁ : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₂ : Continuous (fun y => fderiv ℝ g y v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h₁.mul hg.continuous).integrable_of_hasCompactSupport ((hk.fderiv_apply ℝ v).mul_right))
    ((hf.continuous.mul h₂).integrable_of_hasCompactSupport hk.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_right)
    (fun y _ => hf.differentiable (by simp) y) (fun y _ => hg.differentiable (by simp) y)

theorem osc_cancel {b d : ℝ} {a : ℂ} (h : a ≠ 0 → b * d = 1) (z c : ℂ) :
    (b • a) * (z * ((d:ℂ) * c)) = c * (a * z) := by
  by_cases ha : a = 0
  · simp [ha]
  have h₀ : (b:ℂ) * (d:ℂ) = 1 := by exact_mod_cast h ha
  rw [Complex.real_smul]
  linear_combination (a * z * c) * h₀

set_option maxHeartbeats 500000 in
theorem integrate (ht : 0 < t) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ) (v : E)
    (he : ∀ y, a y ≠ 0 → b y * fderiv ℝ φ y v = 1) :
    ‖∫ y, a y * osc t φ y ∂μ‖ = t * ‖∫ y, step v b a y * osc t φ y ∂μ‖ := by
  let f (y : E) := b y • a y
  have hf : ContDiff ℝ ∞ f := hb.smul ha
  have hk : HasCompactSupport (b • a) := hc.smul_left
  have h := compact_parts (μ:=μ) hf hk (osc_smooth hφ t) v
  have he' (y) : f y * fderiv ℝ (osc t φ) y v = (I/(t:ℂ)) * (a y * osc t φ y) := by
    rw [osc_df hφ]
    exact osc_cancel (he y) _ _
  simp_rw [he',integral_const_mul] at h
  have hn := congrArg norm h
  rw [norm_mul,norm_div,norm_I,norm_real,Real.norm_of_nonneg ht.le,one_div,norm_neg] at hn
  simpa only [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,step,f] using congrArg (fun u => t*u) hn

#print axioms osc_norm
#print axioms osc_smooth
#print axioms osc_df
#print axioms step_support
#print axioms compact_parts
#print axioms osc_cancel
#print axioms integrate
end Emission
end Helmholtz.Instability.P1Flow

