import Helmholtz.RayCompactness

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Fatou's lemma on the spectral side, with no a priori L² assumption
on the Fourier derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Interfaces Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1000000

theorem fatou_l2 {g : ℕ → State} {f : Plane → ℂ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ n, ‖g n‖ ≤ B)
    (ht : ∀ᵐ ξ ∂volume, Tendsto (fun n => g n ξ) atTop (𝓝 (f ξ))) :
    Integrable (fun ξ => ‖f ξ‖^2) ∧ (∫ ξ, ‖f ξ‖^2) ≤ B^2 := by
  let F := fun n ξ => ENNReal.ofReal (‖g n ξ‖^2)
  have hf (n : ℕ) : Measurable (F n) :=
    (((Lp.stronglyMeasurable (g n)).measurable.norm).pow_const 2).ennreal_ofReal
  have lim : (fun ξ => ENNReal.ofReal (‖f ξ‖^2)) =ᵐ[volume]
      fun ξ => liminf (fun n => F n ξ) atTop := by
    filter_upwards [ht] with ξ hξ
    exact (ENNReal.tendsto_ofReal ((hξ.norm).pow 2)).liminf_eq.symm
  have bound : (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖^2)) ≤ ENNReal.ofReal (B^2) := by
    rw [lintegral_congr_ae lim]
    refine (lintegral_liminf_le hf).trans ?_
    refine le_trans (liminf_le_liminf (v := fun _ => ENNReal.ofReal (B^2))
      (Eventually.of_forall ?_)) (by simp)
    intro n
    change (∫⁻ ξ, ENNReal.ofReal (‖g n ξ‖^2)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (g n)).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _),← energy]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2)
  have hp : 0 ≤ᵐ[volume] (fun ξ => ‖f ξ‖^2) := Eventually.of_forall fun _ => sq_nonneg _
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hm.norm.pow_const 2).aestronglyMeasurable hp).mp
    (lt_of_le_of_lt bound ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at bound
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp bound⟩

#print axioms fatou_l2
end Helmholtz.P1S5Kernel
end
