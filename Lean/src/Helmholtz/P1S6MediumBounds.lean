import Helmholtz.P1S6Medium
import Helmholtz.P1S6OperatorTransport

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform bounds for all physical media and the position part of Weyl quantization. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open P1Flow P1Flow.Model
open scoped ContDiff
variable (μ) (p : C(Ω,ℂ)) (M : Model ℂ)

theorem medium_bound (bg : M.Background) {C : ℝ} (hc : 1 ≤ C) :
    ∃ D : ℝ, C ≤ D ∧ ∀ x : Regime, ‖waveOp μ p M x.N‖ ≤ D ∧
      ∀ u, |u| ≤ (x.N^3)⁻¹ → ‖baseOp μ p M + u • waveOp μ p M x.N‖ ≤ D := by
  obtain ⟨R,hR⟩ := M.cc.exists_bound_of_continuous M.sc.continuous
  have hr : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hl : ‖baseOp μ p M‖ ≤ 1 := by
    apply pointwise_bound _ _ zero_le_one
    intro y
    change ‖(M.r (p y) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨ht,hs⟩ := bg.range (p y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨C+R,le_add_of_nonneg_right hr,fun x => ?_⟩
  have hq : ‖waveOp μ p M x.N‖ ≤ R := by
    apply pointwise_bound _ _ hr
    intro y
    change ‖(M.Q x.N (p y) : ℂ)‖ ≤ R
    unfold Q ripple
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hR _)
  refine ⟨hq.trans (le_add_of_nonneg_left (by linarith)),fun u hu => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (hl.trans hc) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu.trans (inv_le_one_of_one_le₀
    (one_le_pow₀ x.hn)))).trans hq

def Position (W : Op ℂ (Waves μ →L[ℂ] Waves μ)) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ f : ℂ → ℝ, ∀ hf : ContDiff ℝ ∞ f, HasCompactSupport f →
    W t (fun y => (f y.1 : ℂ)) = pointwise μ
      ⟨fun y => (f (p y) : ℂ),Complex.continuous_ofReal.comp (hf.continuous.comp p.continuous)⟩

theorem quantize_wave {W : Op ℂ (Waves μ →L[ℂ] Waves μ)}
    (hw : Position μ p W) (x : Regime) : waveOp μ p M x.N = M.signal W x :=
  (hw x.h x.hp (M.Q x.N) (M.sq x.N) (M.cq x.N)).symm

#print axioms medium_bound
#print axioms quantize_wave
end Helmholtz.Instability.P1HS

