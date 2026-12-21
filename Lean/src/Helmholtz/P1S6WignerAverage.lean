import Helmholtz.P1S6EmissionAtom

/-! Lemma 6.3, lines 2513–2555. Class C. Dual action of the momentum cutoff on a Wigner density. The shear argument does not require an absolutely integrable momentum symbol. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

theorem transpose_average {φ a : ℂ → ℝ} {w : ℂ → ℂ}
    (hφ : Continuous φ) (hi : Integrable φ)
    (ha : Continuous a) {C : ℝ} (hb : ∀ ξ, ‖a ξ‖ ≤ C)
    (hw : Continuous w) (hw' : Integrable w) (t : ℝ) :
    (∫ ξ, ((∫ η, φ η * a (ξ - t • η):ℝ):ℂ) * w ξ) =
      ∫ ξ, (a ξ:ℂ) * (∫ η, (φ η:ℂ) * w (ξ + t • η)) := by
  let G := fun p : ℂ × ℂ => (φ p.1:ℂ) * w p.2 * (a (p.2 - t • p.1):ℂ)
  let H := fun p : ℂ × ℂ => (φ p.1:ℂ) * w (p.2 + t • p.1) * (a p.2:ℂ)
  have hg : Integrable G (volume.prod volume) := by
    have hp : Continuous (fun p : ℂ × ℂ => (a (p.2-t • p.1):ℂ)) := by fun_prop
    exact ((hi.ofReal (𝕜:=ℂ)).mul_prod hw').mul_bdd hp.aestronglyMeasurable
      (c:=C) (ae_of_all _ fun p => by rw [Complex.norm_real]; exact hb _)
  have hh : Integrable H (volume.prod volume) := by
    have hh' : Integrable (fun p : ℂ × ℂ => (φ p.1:ℂ) * w (p.2+t • p.1))
        (volume.prod volume) := by
      have hc : Continuous (fun p : ℂ × ℂ => (φ p.1:ℂ) * w (p.2+t • p.1)) := by fun_prop
      rw [integrable_prod_iff hc.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun y => (hw'.comp_add_right (t • y)).const_mul (φ y:ℂ),?_⟩
      simp_rw [norm_mul,Complex.norm_real,integral_const_mul]
      have he (η : ℂ) : (∫ ξ, ‖w (ξ+t • η)‖) = ∫ ξ, ‖w ξ‖ :=
        integral_add_right_eq_self (fun ξ => ‖w ξ‖) _
      simp_rw [he]
      exact hi.norm.mul_const _
    exact hh'.mul_bdd (Complex.continuous_ofReal.comp (ha.comp continuous_snd)).aestronglyMeasurable
      (c:=C) (ae_of_all _ fun p => by rw [Complex.norm_real]; exact hb _)
  have e (η : ℂ) : (∫ ξ, G (η,ξ)) = ∫ ξ, H (η,ξ) := by
    rw [← integral_add_right_eq_self (fun ξ => G (η,ξ)) (t • η)]
    simp [G,H]
  calc
    _ = ∫ ξ, ∫ η, G (η,ξ) := by
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [← integral_complex_ofReal,← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [G,Complex.ofReal_mul]
      ring
    _ = ∫ ξ, ∫ η, H (η,ξ) := by
      rw [← integral_integral_swap hg,← integral_integral_swap (f:=fun η ξ => H (η,ξ)) hh]
      simp_rw [e]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only [H]
      rw [integral_mul_const,mul_comm]

#print axioms transpose_average
end Helmholtz.Instability.P1HS

