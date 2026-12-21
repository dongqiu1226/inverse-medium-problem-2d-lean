import Helmholtz.P1RayFourier
import Helmholtz.RayCompactness

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Exact Fourier identity for coordinate difference quotients of L¹ ∩ L²
functions, with the manuscript normalization 2π.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Interfaces Helmholtz.Data Helmholtz.Interfaces.RayCompactness Helmholtz.P1RayFourier
open MeasureTheory Filter FourierTransform Real
open scoped Topology
set_option maxHeartbeats 1200000

def direction (j : Fin 2) : Plane := EuclideanSpace.single j 1
def liftR (v : Contrast) (x : Plane) : ℂ := (v x : ℂ)
def factor (j : Fin 2) (ξ : Plane) := ((2*π*ξ j:ℝ):ℂ) * Complex.I
def phase (j : Fin 2) (ξ : Plane) (t : ℝ) := Complex.exp ((t:ℂ)*factor j ξ)

theorem dir_norm (j : Fin 2) : ‖direction j‖ = 1 := by
  simp [direction]

theorem lift_integrable {f : Contrast} (hi : Integrable (⇑f) volume) :
    Integrable (liftR f) volume := Complex.ofRealCLM.integrable_comp hi

theorem lift_fourier {f : Contrast} (hi : Integrable (⇑f) volume) :
    ⇑(freq f) =ᵐ[volume] 𝓕 (liftR f) := by
  have he : ⇑(Complex.ofRealCLM.compLp f : State) =ᵐ[volume] liftR f :=
    Complex.ofRealCLM.coeFn_compLp f
  filter_upwards [integral_rep _ ((lift_integrable hi).congr he.symm)] with ξ hξ
  exact hξ.trans (Real.fourier_congr_ae he ξ)

theorem shift_fourier (f : Plane → ℂ) (j : Fin 2) (t : ℝ) (ξ : Plane) :
    𝓕 (fun x => f (x+t • direction j)) ξ = phase j ξ t * 𝓕 f ξ := by
  have hh := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ Plane) f (t • direction j)) ξ
  refine hh.trans ?_
  change Real.fourierChar (inner ℝ (t • direction j) ξ) • 𝓕 f ξ = _
  rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,real_inner_smul_left,
    direction,EuclideanSpace.inner_single_left]
  unfold phase factor
  simp only [map_one,one_mul]
  congr 2
  push_cast
  ring

theorem diff_fourier {f g : Contrast} (hf : Integrable (⇑f) volume)
    {j : Fin 2} {t : ℝ}
    (hg : ∀ᵐ x ∂volume, g x = t⁻¹ * (f (x+t • direction j)-f x)) (ξ : Plane) :
    𝓕 (liftR g) ξ = slope (phase j ξ) 0 t * 𝓕 (liftR f) ξ := by
  let V := t • direction j
  let u := liftR f
  have hu : Integrable u := lift_integrable hf
  have h₁ : Integrable (fun x => u (x+V)) := hu.comp_add_right V
  have he : liftR g =ᵐ[volume] (fun x => (t⁻¹:ℝ) • (u (x+V)-u x)) := by
    filter_upwards [hg] with x hx
    simp [liftR,hx,u,V,Complex.real_smul]
  rw [Real.fourier_congr_ae he,Real.fourier_eq]
  have H₁ := (Real.fourierIntegral_convergent_iff ξ).mpr h₁
  have H₂ := (Real.fourierIntegral_convergent_iff ξ).mpr hu
  simp_rw [smul_comm _ (t⁻¹:ℝ)]
  rw [integral_smul]
  simp_rw [smul_sub]
  rw [integral_sub H₁ H₂]
  change (t⁻¹:ℝ) • (𝓕 (fun x => u (x+t • direction j)) ξ - 𝓕 u ξ) = _
  rw [shift_fourier,slope_def_module,sub_zero,show phase j ξ 0 = 1 by simp [phase],
    smul_mul_assoc,sub_mul,one_mul]

theorem phase_limit (j : Fin 2) (ξ : Plane) :
    Tendsto (slope (phase j ξ) 0) (𝓝[≠] (0:ℝ)) (𝓝 (factor j ξ)) := by
  apply hasDerivAt_iff_tendsto_slope.mp
  simpa [phase] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (factor j ξ)).cexp)

#print axioms dir_norm
#print axioms lift_integrable
#print axioms lift_fourier
#print axioms shift_fourier
#print axioms diff_fourier
#print axioms phase_limit
end Helmholtz.P1S5Kernel
end
