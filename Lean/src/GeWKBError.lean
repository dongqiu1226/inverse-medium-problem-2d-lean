import GeWKBAxis

/-!
Lemma 5.2, lines 1508–1513 and 1527. Classification C.
The negative Cartesian Helmholtz operator annihilates both leading
terms by the eikonal and first transport identities. Only the smoothed
first correction is differentiated twice.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {φ a c n : ScalarField} {Y : Velocity} {x : Plane} {k : ℝ}

theorem laplace_ansatz (hφ : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x)
    (hy : Y x = grad φ x) (k : ℝ) :
    complexLaplace (ansatz φ a c k) x =
      pulse φ k x * ((freq k)^2 * ((‖grad φ x‖^2:ℝ):ℂ) * mix k (a x) (c x) +
        freq k * mix k (transfer Y (laplace φ x) a x) (transfer Y (laplace φ x) c x) +
        mix k (laplace a x) (laplace c x)) := by
  rw [complexLaplace_two,ansatz_deriv₂ hφ ha hc,ansatz_deriv₂ hφ ha hc,
    eikonal_axes,transfer_axes hy,transfer_axes hy,laplace_two,laplace_two]
  unfold dirTwo mix
  push_cast
  ring

theorem mix_transport (hk : 0 < k) (a : ℝ) :
    freq k * mix k 0 a = (a:ℂ) := by
  have hi := Complex.I_ne_zero
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [freq,mix,Complex.ofReal_zero,zero_add,mul_div_cancel₀ _ (mul_ne_zero hi hk')]

theorem wkb_error (hφ : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x)
    (hy : Y x = grad φ x) (hn : ‖Y x‖^2 = n x)
    (ht : transfer Y (laplace φ x) a x = 0) (hk : 0 < k) :
    negativeHelmholtz n k (ansatz φ a c k) x =
      PhaseLift.wave (k*φ x+π/4) * amplitudeError Y (laplace φ x) k a c x := by
  have hq : freq k ^ 2 = -(k:ℂ)^2 := by
    rw [freq,mul_pow,Complex.I_sq]
    ring
  have he : ‖grad φ x‖^2 = n x := by rwa [← hy]
  rw [negativeHelmholtz,laplace_ansatz hφ ha hc hy,ht,mix_transport hk,hq,
    he,ansatz_val]
  unfold amplitudeError mix pulse
  push_cast
  ring

theorem wkb_error_norm (hφ : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x)
    (hy : Y x = grad φ x) (hn : ‖Y x‖^2 = n x)
    (ht : transfer Y (laplace φ x) a x = 0) (hk : 0 < k) :
    ‖negativeHelmholtz n k (ansatz φ a c k) x‖ =
      ‖amplitudeError Y (laplace φ x) k a c x‖ := by
  rw [wkb_error hφ ha hc hy hn ht hk,norm_mul,PhaseLift.wave_norm,one_mul]

#print axioms laplace_ansatz
#print axioms mix_transport
#print axioms wkb_error
#print axioms wkb_error_norm
end Helmholtz.Paper.WKB
end
