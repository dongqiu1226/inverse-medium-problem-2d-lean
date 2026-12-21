import Helmholtz.P1S4Swap

/-! Lemma 4.4, C. The time integral of the two frozen plane waves
is the integral of their product in the fixed angular chart. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.P1S4Circle
open scoped Real
namespace Helmholtz.P1S4Radial

theorem angular {m n l R b : ℝ} {f g : Plane → ℂ} (hm : 0 < m) (hn : 0 < n)
    (hf : Annular f l R) (hg : Annular g l R)
    (hsep : Separated f g b) (hb : 0 < b) (hR : 0 < R) :
    (∫ t, wave m f t * wave n g (-t)) =
      ∫ ζ, ∫ θ in Ioc (-π) π,
        (n:ℂ)/2 * after f g (Real.sqrt (n/m)) (ζ,θ) := by
  let r := Real.sqrt (n/m)
  have hrot : Continuous (fun q : Plane × ℝ => rotate q.1 r q.2) :=
    coord.symm.continuous.comp
      (((continuous_circleMap 0 r).comp continuous_snd).mul
        (coord.continuous.comp continuous_fst))
  have hc : Continuous (before f g r) :=
    (hf.smooth.continuous.comp continuous_fst).mul (hg.smooth.continuous.comp hrot)
  have hbd : ∀ ξ t, before f g r (ξ,t) ≠ 0 → ‖ξ‖ ≤ R :=
    fun ξ _ h => (hf.support ξ (fun he => h (by simp [before,he]))).2
  have ha := continuous_after hf hg hsep hb hR r
  have hab := fun ζ θ h => (active_after hf hg hsep hR r (ζ,θ) h).2
  calc
    _ = ∫ ξ, f ξ * shell n g (‖ξ‖^2/m) := pullback hm hn hf hg
    _ = (n:ℂ)/2 * ∫ ξ, ∫ θ in Ioc (-π) π, before f g r (ξ,θ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [relative hm hn,show f ξ * ((n:ℂ)/2 * _) = (n:ℂ)/2 * (f ξ * _) from
        mul_left_comm _ _ _,← integral_const_mul]
      rfl
    _ = _ := by
      rw [exchange hc hbd]
      simp_rw [substitution hsep hb]
      rw [← exchange ha hab]
      simp_rw [integral_const_mul]
      rfl

#print axioms angular
end Helmholtz.P1S4Radial
end
