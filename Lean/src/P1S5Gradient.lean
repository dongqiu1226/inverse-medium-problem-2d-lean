import Helmholtz.P1S5Derivative
import Helmholtz.RayLinearization

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Control the two physical derivatives of a smooth test by the
H¹ Fourier coordinate, including the Fourier factor 2π.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

def component (f : Plane → ℝ) (j : Fin 2) (x : Plane) := fderiv ℝ f x (direction j)
def complexify (f : Plane → ℝ) (x : Plane) := (f x : ℂ)

structure TestSource (f : Plane → ℝ) (v : Contrast) : Prop where
  regular : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  represents : (v : Plane → ℝ) =ᵐ[volume] f

theorem TestSource.sub (hf : TestSource f v) (hg : TestSource g w) :
    TestSource (f-g) (v-w) := by
  refine ⟨hf.regular.sub hg.regular,hf.compact.sub hg.compact,?_⟩
  filter_upwards [hf.represents,hg.represents,Lp.coeFn_sub v w] with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy,Pi.sub_apply]

theorem TestSource.fourier (hf : TestSource f v) : ⇑(freq v) =ᵐ[volume] 𝓕 (complexify f) := by
  have hi := (hf.regular.continuous.integrable_of_hasCompactSupport
    (μ:=volume) hf.compact).congr hf.represents.symm
  have he : liftR v =ᵐ[volume] complexify f := by
    filter_upwards [hf.represents] with x hx
    simp [liftR,complexify,hx]
  filter_upwards [lift_fourier hi] with ξ hξ
  exact hξ.trans (Real.fourier_congr_ae he ξ)

theorem TestSource.component_test (hf : TestSource f v) (j : Fin 2) :
    Continuous (component f j) ∧ HasCompactSupport (component f j) := by
  refine ⟨(hf.regular.continuous_fderiv (by norm_num)).clm_apply continuous_const,?_⟩
  exact HasCompactSupport.intro (show IsCompact (tsupport f) from hf.compact)
    (fun x hx => by
      by_contra h
      exact hx (tsupport_fderiv_apply_subset ℝ (direction j) (subset_tsupport _ h)))

theorem component_change (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (j : Fin 2) (ξ : Plane) :
    ‖𝓕 (complexify (component f j)) ξ‖ ≤ weight ξ * ‖𝓕 (complexify f) ξ‖ := by
  have h₀ : ContDiff ℝ 1 (complexify f) := Complex.ofRealCLM.contDiff.comp hf
  have h₁ : HasCompactSupport (complexify f) := HasCompactSupport.intro
    (show IsCompact (tsupport f) from hk) (fun x hx => by
      have he : f x = 0 := by by_contra h; exact hx (subset_tsupport _ h)
      simp [complexify,he])
  have hi := h₀.continuous.integrable_of_hasCompactSupport (μ:=volume) h₁
  have hd := (h₀.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport
    (μ:=volume) (h₁.fderiv ℝ)
  have he : complexify (component f j) = fun x => fderiv ℝ (complexify f) x (direction j) := by
    funext x
    have hx := Complex.ofRealCLM.hasFDerivAt.comp x
      (hf.differentiable (by norm_num) x).hasFDerivAt
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ f) x (direction j)
    rw [hx.fderiv]
    rfl
  rw [he,← Real.fourier_continuousLinearMap_apply hd,Real.fourier_fderiv hi
    (h₀.differentiable (by norm_num)) hd,VectorFourier.fourierSMulRight_apply]
  simp only [norm_smul,norm_neg,norm_mul,Complex.norm_real,Complex.norm_I,
    Complex.norm_ofNat,mul_one,neg_apply,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := abs_real_inner_le_norm ξ (direction j)
  rw [dir_norm,mul_one] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  unfold weight
  exact Real.le_sqrt_of_sq_le (by linarith)

#print axioms TestSource.sub
#print axioms TestSource.fourier
#print axioms TestSource.component_test
#print axioms component_change
end Helmholtz.Interfaces.RayForms
end
