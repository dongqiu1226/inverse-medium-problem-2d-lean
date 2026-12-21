import NextA2FourierJet

/-! Subcritical Sobolev embedding at the exact physical normalization.
Transfer the continuous Fourier representative back to the real
coefficient, including its constant background at infinity. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Set Filter MeasureTheory
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.ShellGain (physical_inverse)
open scoped Topology Real ContDiff

namespace SobolevJet

theorem real_norm (D : Plane →L[ℝ] ℂ) : ‖Complex.reCLM.comp D‖ ≤ ‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (D.le_opNorm v)

theorem coefficient {n : ScalarField} {a : ℝ} {g : Signal} {b : Plane → ℝ}
    (ha : 0 < a) (H : Majorant a (physicalFrame g) b) (hn : Continuous n)
    (hg : (fun x => g x) =ᵐ[volume] profile n) :
    ContDiff ℝ 1 n ∧
    (∀ x, ((n x-1:ℝ):ℂ) = inverseIntegral (fun ξ => physicalFrame g ξ) x) ∧
    ∀ x, fderiv ℝ n x = Complex.reCLM.comp
      (fderiv ℝ (inverseIntegral (fun ξ => physicalFrame g ξ)) x) := by
  let F := inverseIntegral (fun ξ => physicalFrame g ξ)
  have hc : Continuous (profile n) :=
    Complex.continuous_ofReal.comp (hn.sub continuous_const)
  have hd : ContDiff ℝ 1 F := H.smooth ha
  have he : profile n = F := (Continuous.ae_eq_iff_eq volume hc hd.continuous).mp
    (hg.symm.trans (physical_inverse g (H.l1 ha)))
  have hreal : n = fun x => Complex.reCLM (F x) + 1 := by
    funext x
    rw [← he,profile,Complex.reCLM_apply,Complex.ofReal_re,sub_add_cancel]
  refine ⟨?_,fun x => congrFun he x,?_⟩
  · rw [hreal]
    exact (Complex.reCLM.contDiff.comp hd).add contDiff_const
  intro x
  rw [hreal]
  exact ((Complex.reCLM.hasFDerivAt.comp x
    (hd.differentiable one_ne_zero x).hasFDerivAt).add_const 1).fderiv

end SobolevJet

theorem sobolev_embedding : SobolevEmbedding := by
  intro a ha hu
  obtain ⟨C,hC,h⟩ := SobolevJet.majorant hu
  refine ⟨1+2*C,by linarith,?_⟩
  intro n hn M hM hs
  obtain ⟨u,b,hu',H,hb⟩ := h hs
  obtain ⟨hd,he,hf⟩ := SobolevJet.coefficient ha H hn hu'
  have hc := mul_nonneg hC hM
  refine ⟨⟨hd,?_,?_⟩,?_⟩
  · intro x
    have hx := H.value_estimate ha x
    rw [← he x,Complex.norm_real,Real.norm_eq_abs] at hx
    have h₀ := abs_le.mp (hx.trans hb)
    exact abs_le.mpr ⟨by linarith [h₀.1],by linarith [h₀.2]⟩
  · intro x
    rw [hf]
    exact (SobolevJet.real_norm _).trans
      ((H.grad_estimate ha x).trans (hb.trans (by linarith)))
  intro x y
  let F := inverseIntegral (fun ξ => physicalFrame u ξ)
  have hsub : fderiv ℝ n x - fderiv ℝ n y =
      Complex.reCLM.comp (fderiv ℝ F x - fderiv ℝ F y) := by
    rw [hf,hf]
    ext v
    simp [F]
  rw [hsub]
  exact (SobolevJet.real_norm _).trans ((H.holder_estimate ha (by linarith) x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
