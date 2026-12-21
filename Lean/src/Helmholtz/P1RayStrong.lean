import Helmholtz.P1RayFourier

/-!
Class C utility for the H¹ graph density step in Lemma 5.5, lines 1681–1684.
Upgrade almost-everywhere convergence with a one-sided energy estimate.
This is used after contraction in frequency, where a pointwise majorant
uniform under dilations is unavailable for an arbitrary energy coordinate.
-/
noncomputable section
namespace Helmholtz.P1RayFourier
open Helmholtz.Data MeasureTheory Filter
open scoped Topology

theorem wave_energy (f : Wave) : ‖f‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) f f

theorem strong_of_lim_energy (u : Wave) (v : ℕ → Wave)
    (ha : ∀ᵐ ξ ∂(volume : Measure Plane), Tendsto (fun n => v n ξ) atTop (𝓝 (u ξ)))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (‖u‖^2)))
    (hbound : ∀ n, ‖v n‖^2 ≤ b n) :
    Tendsto v atTop (𝓝 u) := by
  let F (n : ℕ) (ξ : Plane) :=
    max 0 (‖v n ξ - u ξ‖^2 + 2*‖u ξ‖^2 - 2*‖v n ξ‖^2)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hv := (Lp.stronglyMeasurable (v n)).measurable
    have hu := (Lp.stronglyMeasurable u).measurable
    unfold F
    exact (Measurable.max measurable_const
      ((((hv.sub hu).norm.pow_const 2).add (measurable_const.mul (hu.norm.pow_const 2))).sub
        (measurable_const.mul (hv.norm.pow_const 2)))).aestronglyMeasurable
  have hi : Integrable (fun ξ => 4*‖u ξ‖^2) volume :=
    (Lp.memLp u).norm.integrable_sq.const_mul _
  have hle (n : ℕ) : ∀ᵐ ξ ∂(volume : Measure Plane), ‖F n ξ‖ ≤ 4*‖u ξ‖^2 := by
    filter_upwards with ξ
    unfold F
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    apply max_le (by positivity)
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v n ξ) (u ξ)) 2
    nlinarith only [hs,sq_nonneg (‖v n ξ‖ - ‖u ξ‖)]
  have hlim : Tendsto (fun n => ∫ ξ, F n ξ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) _ hm hi hle
    simp only [integral_zero] at ht
    apply ht
    filter_upwards [ha] with ξ hξ
    have H := (tendsto_const_nhds (x := (0:ℝ))).max
      ((((hξ.sub (tendsto_const_nhds (x := u ξ))).norm.pow 2).add
        (tendsto_const_nhds (x := 2*‖u ξ‖^2))).sub
        ((hξ.norm.pow 2).const_mul 2))
    simpa [F] using H
  have hs (n : ℕ) : ‖v n-u‖^2 ≤ (∫ ξ, F n ξ) + 2*b n - 2*‖u‖^2 := by
    have hf := hi.mono' (hm n) (hle n)
    have hv := (Lp.memLp (v n)).norm.integrable_sq
    have hu := (Lp.memLp u).norm.integrable_sq
    refine le_trans (b := (∫ ξ, F n ξ) + 2*‖v n‖^2 - 2*‖u‖^2) ?_
      (by linarith only [hbound n])
    rw [wave_energy,wave_energy,wave_energy,← integral_const_mul,← integral_const_mul,
      ← integral_add' hf (hv.const_mul 2),← integral_sub' (hf.add (hv.const_mul 2)) (hu.const_mul 2)]
    apply integral_mono_ae (Lp.memLp (v n-u)).norm.integrable_sq
      ((hf.add (hv.const_mul 2)).sub (hu.const_mul 2))
    filter_upwards [Lp.coeFn_sub (v n) u] with ξ hξ
    rw [hξ,Pi.sub_apply]
    simp only [Pi.sub_apply,Pi.add_apply,F]
    linarith only [le_max_right (0:ℝ) (‖v n ξ-u ξ‖^2+2*‖u ξ‖^2-2*‖v n ξ‖^2)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (hlim.add (hb.const_mul 2)).sub (tendsto_const_nhds (x := 2*‖u‖^2))
  have ht' : Tendsto (fun n => (∫ ξ, F n ξ) + 2*b n - 2*‖u‖^2) atTop (𝓝 0) := by
    simpa using ht
  have hsq := squeeze_zero (fun n => sq_nonneg ‖v n-u‖) hs ht'
  simpa [dist_eq_norm] using hsq.sqrt

#print axioms wave_energy
#print axioms strong_of_lim_energy
end Helmholtz.P1RayFourier
end
