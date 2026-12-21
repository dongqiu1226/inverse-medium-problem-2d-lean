import CnForceSmooth

/-!
Appendix A, lines 2660 and 2702–2704. Produce a single compactly supported radial test weight. Nonvanishing of its normalization follows by comparison with a unit-mass bump on the inner ball.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


def rawWeight (x : Plane) := density (‖x‖^2)

theorem raw_smooth : ContDiff ℝ ∞ rawWeight := by
  have he : ContDiff ℝ ∞ (fun x : Plane ↦ ‖x‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  exact (bump.contDiff.comp he).pow 2

theorem raw_zero (x : Plane) (hx : 1 < ‖x‖) : rawWeight x = 0 := by
  apply density_off
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem raw_mass : 0 < ∫ x : Plane, rawWeight x := by
  obtain ⟨w,hw,_⟩ := weight_exists (by norm_num : (0:ℝ)<1/2)
  obtain ⟨M,hM,hb⟩ := global_bound hw.cont hw.compact
  have hf : Integrable rawWeight := raw_smooth.continuous.integrable_of_hasCompactSupport (compact_zero raw_zero)
  have hw' : Integrable w := hw.cont.integrable_of_hasCompactSupport hw.compact
  have he (x : Plane) : w x ≤ M*rawWeight x := by
    by_cases hx : w x = 0
    · rw [hx]
      exact mul_nonneg hM.le (density_nonneg _)
    have hr := hw.radius hx
    have hi : |‖x‖^2| ≤ 1/2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg x]
    rw [rawWeight,density_flat hi,mul_one]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb x)
  have hh := integral_mono hw' (hf.const_mul M) he
  rw [hw.mass,integral_const_mul] at hh
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos hM.le h]

theorem radial_weight : ∃ w : Fn, Bump w := by
  let b := ∫ x : Plane, rawWeight x
  have hp : 0 < b := raw_mass
  let w := fun x ↦ rawWeight x/b
  have hz : ∀ x, 1 < ‖x‖ → w x = 0 := by
    intro x hx
    rw [show w x = rawWeight x / b by rfl,raw_zero x hx,zero_div]
  refine ⟨w,⟨raw_smooth.div_const _,compact_zero hz⟩,
    fun x ↦ div_nonneg (density_nonneg _) hp.le,hz,?_,?_⟩
  · intro O x
    simp only [w,rawWeight,O.norm_map]
  · unfold w
    rw [integral_div]
    exact div_self hp.ne'

#print axioms raw_smooth
#print axioms raw_zero
#print axioms raw_mass
#print axioms radial_weight

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
