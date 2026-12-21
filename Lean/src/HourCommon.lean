import HourDGeometry
import HourSourceLaw
import CloseDetection

/- Use a single normalization of the H^(5/2) prior on the constructive
   and stability sides. The two-dimensional Jacobian cancels exactly. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Real ContDiff FourierTransform
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
namespace Helmholtz.Instability.Strip.Band

theorem contrast_prior (u : Medium) (hu : ContDiff ℝ ∞ u.n) :
    Integrable (priorDensity (5/2) (mediumProfile u vacuum)) ∧
    (∫ x, priorDensity (5/2) (mediumProfile u vacuum) x) = ‖Strip.contrast u‖^2 := by
  let G := fun ξ => ‖weighted (coeff u) ξ‖^2
  have hi : Integrable G := ((Lp.memLp (Strip.contrast u)).norm.integrable_sq).congr (by
    filter_upwards [contrast_spec hu] with ξ he
    simp only [G,he])
  have he : (∫ ξ, G ξ) = ‖Strip.contrast u‖^2 := by
    rw [signal_energy]
    apply integral_congr_ae
    filter_upwards [contrast_spec hu] with ξ hξ
    simp only [G,hξ]
  have ht : 0 < turn := by unfold turn; positivity
  have eq : priorDensity (5/2) (mediumProfile u vacuum) ∘ chart =
      fun ξ => (turn⁻¹)^2 * G (turn⁻¹ • ξ) := by
    funext ξ
    have hnorm : ‖(2*π:ℝ) • (turn⁻¹ • ξ)‖ = ‖ξ‖ := by
      change ‖turn • (turn⁻¹ • ξ)‖ = ‖ξ‖
      rw [smul_inv_smul₀ ht.ne']
    have hdiff : mediumDifference u vacuum = coeff u := by funext x; rfl
    simp only [Function.comp_apply,priorDensity,weight,chart.norm_map,Nontrapping.density,
      mediumProfile,hdiff,chart.symm_apply_apply,G,weighted_norm,h52Weight,hnorm]
    simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+‖ξ‖^2),
      show (1:ℝ)/2*(2*(5/2)) = 5/4*((2:ℕ):ℝ) by norm_num]
    ring
  constructor
  · apply (MeasureTheory.integrable_comp chart _).mp
    rw [eq]
    exact (hi.comp_smul (inv_ne_zero ht.ne')).const_mul _
  · rw [← MeasureTheory.integral_comp chart]
    change (∫ ξ, (priorDensity (5/2) (mediumProfile u vacuum) ∘ chart) ξ) = _
    rw [eq,integral_const_mul]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Helmholtz.Data.Plane) G ht.le
    rw [show Module.finrank ℝ Helmholtz.Data.Plane = 2 from finrank_euclideanSpace_fin,smul_eq_mul] at h
    rw [h,← mul_assoc,← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,one_mul,he]

theorem critical_prior {u : Medium} {ε : ℝ} (h : small actual ε u) : Sobolev (5/2) ε u := by
  obtain ⟨hi,he⟩ := contrast_prior u h.1
  have hb : ‖Strip.contrast u‖ ≤ ε :=
    ((le_add_of_nonneg_right (actual.cj_nonneg 1 u actual.free)).trans h.2.2.2.le)
  exact ⟨hi,he.trans_le (pow_le_pow_left₀ (norm_nonneg _) hb 2)⟩

theorem critical_continuous {H : Radial.Profile} {T : Forward} {ε : ℝ}
    (c : ClassicalFacts H) (hT : Acoustic.ForwardProblem {n | small actual ε n} T) :
    ∀ u, small actual ε u → ContinuousOn (T u) (Ioi 0) :=
  fun _ hu => forward_continuous c hT hu (hu.1.of_le (by simp))

end Helmholtz.Instability.Strip.Band
end
