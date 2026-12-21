import Helmholtz.P1S6EmissionAtom

/-! Lemma 6.3, lines 2513–2555. Class C. Schwartz integrability and the dual cutoff formula for compact smooth displacement profiles. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

open FourierTransform SchwartzMap Complex
open scoped SchwartzMap

def oscillatory (t : ℝ) (u : ℂ → ℂ) (ξ : ℂ) := ∫ y, plane t y ξ * u y

theorem oscillatory_summable (ht : 0 < t) {u : ℂ → ℂ} (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Continuous (oscillatory t u) ∧ Integrable (oscillatory t u) := by
  let g : 𝓢(ℂ,ℂ) := hc.toSchwartzMap hs
  let c := (2*π*t)⁻¹
  have he : oscillatory t u = fun ξ => 𝓕 g (c • ξ) := by
    funext ξ
    rw [oscillatory,fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [plane,osc]
    rw [smul_eq_mul,real_inner_smul_right]
    change Complex.exp _ * u y = Complex.exp _ * u y
    congr 2
    unfold c
    push_cast
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [he]
  have hc : Continuous (fun x : ℂ => c • x) := by fun_prop
  exact ⟨(𝓕 g).continuous.comp hc,
    (𝓕 g).integrable.comp_smul (by unfold c;positivity)⟩

theorem plane_joint (t : ℝ) : Continuous (Function.uncurry (plane (E:=ℂ) t)) := by
  change Continuous (fun p : ℂ × ℂ => exp (((-inner ℝ p.1 p.2 : ℝ):ℂ) * (I/(t:ℂ))))
  fun_prop

set_option maxHeartbeats 900000 in
theorem shield_transform (ht : 0 < t) {u : ℂ → ℂ} (hi : Integrable u) (ξ : ℂ) :
    (∫ η, (density χ η:ℂ) * oscillatory t u (ξ+t • η)) =
      ∫ y, (shield χ y:ℂ) * (plane t y ξ * u y) := by
  let G := fun p : ℂ × ℂ => (density χ p.1:ℂ) * (plane t p.2 (ξ+t • p.1) * u p.2)
  have hg : Integrable G (volume.prod volume) := by
    have hp : Continuous (fun p : ℂ × ℂ => plane t p.2 (ξ+t • p.1)) := by
      have hc : Continuous (fun p : ℂ × ℂ => (p.2,ξ+t • p.1)) := by fun_prop
      exact (plane_joint t).comp hc
    have h := (((density_ok χ).integrable.ofReal (𝕜:=ℂ)).mul_prod hi).mul_bdd
      hp.aestronglyMeasurable (c:=1) (ae_of_all _ fun _ => (osc_norm _ _ _).le)
    refine h.congr (ae_of_all _ fun p => ?_)
    change (density χ p.1:ℂ) * u p.2 * plane t p.2 (ξ+t • p.1) = G p
    unfold G
    rw [mul_assoc,mul_comm (u p.2)]
  simp_rw [oscillatory,← integral_const_mul]
  rw [integral_integral_swap hg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← plane_transform χ ht y,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [plane_split t y (t • η) (ξ+t • η),add_sub_cancel_right]
  ring

#print axioms oscillatory_summable
#print axioms plane_joint
#print axioms shield_transform
end Helmholtz.Instability.P1HS

