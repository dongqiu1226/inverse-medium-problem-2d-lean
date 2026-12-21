import NextB2Local

/-! Identity for W N_a applied to the actual contrast, with the same
complex representatives as in the Fourier estimates. Equalities are
almost everywhere and no diagonal value of the Jacobi kernel is used. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.P1S5Symbol (Symbol realLift)
open Helmholtz.P1RayFourier (unit_integrable)
open Helmholtz.Nontrapping (mediumDifference)
open MeasureTheory Filter FourierTransform
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {a b : Medium} {g : Coeffs} {R B C D c : ℝ} {q : Contrast}

def Scaled (a : Medium) (v q : Contrast) :=
  ∀ᵐ x ∂(volume : Measure Plane), q x = omega a x * v x

theorem scaled_sigma {v : Contrast} (hv : Supported v) (h : Scaled a v q) :
    ∀ᵐ x ∂(volume : Measure Plane), (q x : ℂ) = (v x:ℂ)*sigma s a x := by
  filter_upwards [hv,h] with x hx he
  rw [he,sigma,← Complex.ofReal_mul]
  congr 1
  rcases lt_or_ge ‖x‖ 1 with hi|hi
  · rw [cut_one hi.le]; ring
  rw [hx hi];ring

theorem scaled_recover (h : Scaled a (contrast a b) q) :
    𝓕 (mediumDifference a b) = 𝓕 (fun x => realLift q x*reciprocal s a x) := by
  funext ξ
  apply Real.fourier_congr_ae
  filter_upwards [h,Complex.ofRealCLM.coeFn_compLp q,contrast_ae a b,contrast_supported a b]
    with x hx hq he hv
  change ((a.n x-b.n x:ℝ):ℂ) = Complex.ofRealCLM.compLp q x * _
  rw [← he,hq]
  change _ = (q x:ℂ) * _
  rw [hx,reciprocal,← Complex.ofReal_mul]
  congr 1
  rcases lt_or_ge ‖x‖ 1 with hi|hi
  · have hp := fourth_positive a x
    rw [cut_one hi.le,omega]
    field_simp <;> ring
  rw [hv hi];ring

def corrected (s : Survey) (a : Medium) (v : Contrast) (x : Plane) :=
  liftR v x*outerC s a x

theorem split_real (s : Survey) (a : Medium) (x y : Plane) (v : ℝ)
    (hv : 1 ≤ ‖y‖ → v = 0) :
    weightOut s a x * ((2/s.j a x y)*v) =
      (weightOut s a x*(2*omega a x))*((omega a y*v)*‖x-y‖⁻¹) +
        (residual s a x y*v)*outer s a x := by
  rcases lt_or_ge ‖y‖ 1 with h|h
  · unfold residual RayForms.residual RayForms.normal RayForms.principal weightOut omega
    rw [cut_one h.le]
    ring
  simp [hv h]

theorem split_entry (s : Survey) (a : Medium) (x y : Plane) (v : ℝ)
    (hv : 1 ≤ ‖y‖ → v = 0) :
    ((weightOut s a x * ((2/s.j a x y)*v):ℝ):ℂ) =
      (reciprocal s a x*((omega a y*v:ℝ):ℂ)*((‖x-y‖⁻¹:ℝ):ℂ))*((2*π:ℝ):ℂ)⁻¹ +
        ((residual s a x y*v:ℝ):ℂ)*outerC s a x := by
  rw [split_real s a x y v hv,Complex.ofReal_add,Complex.ofReal_mul,principal_factor]
  unfold outerC
  push_cast
  ring

theorem source_eq (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B)
    (he : FullIdentityE s a g) (hk : SmoothKernel s g C)
    (hp : Symbol (reciprocal s a) D) (hq : Supported q)
    (h : Scaled a (contrast a b) q) :
    normalSourceE s a b (weightOut s a) =ᵐ[volume]
      principal (reciprocal s a) (realLift q) +
        corrected s a (hk.regular.bound.act (contrast a b)) := by
  let v := contrast a b
  let p := reciprocal s a
  have hv : Supported v := contrast_supported a b
  have hi : Integrable (realLift q : Plane → ℂ) := unit_integrable (complex_supported hq)
  obtain ⟨L,hl⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  have hpair := direct_int hp.integrable hi hp.1.continuous.measurable
    (Lp.stronglyMeasurable _).measurable hl 0
  filter_upwards [hpair.prod_right_ae,hk.regular.bound.row v,hk.regular.bound.ae v]
    with x hx hr hu
  have h₁ : Integrable (fun y => p x*realLift q y*((‖x-y‖⁻¹:ℝ):ℂ)) := by
    simpa only [direct,P1S5Riesz.phase,inner_zero_right,mul_zero,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul,p] using hx
  have h₂ : Integrable (fun y => ((matrix s g x y*v y:ℝ):ℂ)) := hr.1.ofReal
  change ((weightOut s a x*(∫ y, (2/s.j a x y)*v y):ℝ):ℂ) =
    principal p (realLift q) x + corrected s a (hk.regular.bound.act v) x
  rw [← integral_const_mul,← integral_complex_ofReal,principal,potential,
    ← integral_const_mul,← integral_mul_const,corrected,liftR,hu,raw,
    ← integral_complex_ofReal,← integral_mul_const]
  have h₃ : Integrable (fun y => p x * (realLift q y * ((‖x-y‖⁻¹:ℝ):ℂ)) *
      ((2*π:ℝ):ℂ)⁻¹) := by
    simpa only [mul_assoc] using h₁.mul_const ((2*π:ℝ):ℂ)⁻¹
  rw [← integral_add h₃ (h₂.mul_const _)]
  apply integral_congr_ae
  filter_upwards [hv,h,Complex.ofRealCLM.coeFn_compLp q,P1S5Riesz.off_point x]
    with y hy hq' hlift hn
  have hl' : realLift q y = ((omega a y*v y:ℝ):ℂ) := by
    rw [realLift,hlift,hq'];rfl
  rw [matrix_eq hR hc hg he x y hn.symm,hl',← mul_assoc (p x)]
  exact split_entry s a x y (v y) hy

end Helmholtz.Simple.Upper.HalfOrder
end
