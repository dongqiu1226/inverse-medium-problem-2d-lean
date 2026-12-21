import ScRapidAnnulus

/-!
Lemma 4.8, lines 1240–1241. A localized input atom is a
compact smooth spatial test times a frequency superposition.
The fixed enlargement δ is chosen before h. Preserve a
summable spectral envelope, not merely a uniform bound.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {h δ M R : ℝ} {ξ η : Plane} {a : Plane → ℂ}

theorem scaled_norm_exact (hh : 0 < h) (ξ : Plane) :
    ‖scaled h ξ‖ = 2*Real.pi*h*‖ξ‖ := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem exterior_frequency (hh : 0 < h) (hd : 0 < δ) (hM : 0 < M)
    (he : δ ≤ ‖scaled h ξ‖) : 1 ≤ (2*Real.pi/δ)^M * h^M * ‖ξ‖^M := by
  rw [scaled_norm_exact hh] at he
  have hs : 1 ≤ (2*Real.pi/δ)*h*‖ξ‖ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div hd]
    exact he
  rw [← Real.mul_rpow (show 0 ≤ 2*Real.pi/δ by positivity) hh.le,
    ← Real.mul_rpow (show 0 ≤ 2*Real.pi/δ*h by positivity) (norm_nonneg _)]
  exact Real.one_le_rpow hs hM.le

theorem shifted_norm (hh : 0 < h) (hd : 0 < δ) (hr : 0 ≤ R)
    (hy : ‖scaled h η‖ ≤ R) (he : δ ≤ ‖scaled h (ξ+η)‖) :
    1 + ‖ξ‖ ≤ (1+R/δ)*(1+‖ξ+η‖) := by
  rw [scaled_norm_exact hh] at he hy
  have h : ‖η‖ ≤ R/δ*‖ξ+η‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
    rw [← mul_assoc,mul_comm ‖η‖]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have h₁ := norm_sub_le (ξ+η) η
  rw [add_sub_cancel_right] at h₁
  linarith only [h,h₁,div_nonneg hr hd.le]

theorem shifted_tail (hh : 0 < h) (hd : 0 < δ) (hr : 0 ≤ R)
    (hy : ‖scaled h η‖ ≤ R) (he : δ ≤ ‖scaled h (ξ+η)‖) :
    radialTail ‖ξ+η‖ ≤ (1+R/δ)^3*radialTail ‖ξ‖ := by
  unfold radialTail
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (shifted_norm hh hd hr hy he) 3

theorem fixed_tail (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hd : 0 < δ) (hR : 0 ≤ R) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧ ∀ h, 0 < h → ∀ ξ η, ‖scaled h η‖ ≤ R →
      δ ≤ ‖scaled h (ξ+η)‖ →
      ‖direct a (ξ+η)‖ ≤ D*h^M*radialTail ‖ξ‖ := by
  obtain ⟨C,hc,h⟩ := moment_decay (g := inverseIntegral a)
    (fun n ↦ inverse_moment n ha hk) M hM
  refine ⟨(2*Real.pi/δ)^M*C*(1+R/δ)^3,by positivity,?_⟩
  intro r hr ξ η hy he
  have hm := h (-(ξ+η))
  rw [norm_neg,← row_inverse_negative,incoming_direct] at hm
  calc
    _ ≤ ((2*Real.pi/δ)^M*r^M*‖ξ+η‖^M)*‖direct a (ξ+η)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (exterior_frequency hr hd hM he)
    _ ≤ (2*Real.pi/δ)^M*r^M*(C*((1+R/δ)^3*radialTail ‖ξ‖)) := by
      rw [mul_assoc _ (‖ξ+η‖^M)]
      exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
        (shifted_tail hr hd hR hy he) hc.le)) (by positivity)
    _ = _ := by ring

#print axioms scaled_norm_exact
#print axioms exterior_frequency
#print axioms shifted_norm
#print axioms shifted_tail
#print axioms fixed_tail

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
