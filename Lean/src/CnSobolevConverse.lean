import CnPaperSobolev

/-!
Appendix A, lines 2667–2680. Convert the auxiliary frame norm back to the paper norm before applying standard composition or embedding. The constant is explicit and independent of the metric.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace


variable {f : Fn} {M : ℝ}

theorem weight_comparison {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ c^2*b) :
    Real.sqrt a*a^2 ≤ c^6*(Real.sqrt b*b^2) := by
  have hc' := zero_lt_one.trans_le hc
  have hu := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc'.le] at hu
  have hv := pow_le_pow_left₀ ha h 2
  calc
    _ ≤ (c*Real.sqrt b)*(c^2*b)^2 :=
      mul_le_mul hu hv (sq_nonneg _) (by positivity)
    _ = c^5*(Real.sqrt b*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [show c^6=c^5*c by ring]
      exact le_mul_of_one_le_right (by positivity) hc) (by positivity)

theorem energy_reverse (hf : Continuous f) (hi : Integrable f)
    (O : Frame) (ξ η : ℝ) :
    (2*π)^2*powerEnergy (5/2) (lifted f) ((2*π) • point O ξ η) ≤
      (2*π)^6*energy5 O f η ξ := by
  have hπ : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have ha : 1+‖(2*π) • point O ξ η‖^2 ≤ (2*π)^2 * radial ξ η := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,point_norm,radial]
    linarith [show 1 ≤ (2*π)^2 from one_le_pow₀ hπ]
  have hq := weight_comparison hπ (by positivity)
    (by unfold radial; positivity : 0 ≤ radial ξ η) ha
  rw [power_five,energy5,total_hat hf hi,norm_mul,mul_pow ‖((2*π:ℝ):ℂ)‖,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  have ht := mul_le_mul_of_nonneg_right hq (by positivity :
    0 ≤ (2*π)^2*‖hat (lifted f) ((2*π) • point O ξ η)‖^2)
  linarith only [ht]

theorem reflected_majorant (hf : Continuous f) (hi : Integrable f)
    (h : Hfive f M) :
    let g := fun z : Plane ↦ (2*π)^2 * powerEnergy (5/2) (lifted f) ((2*π) • z)
    Integrable g ∧ (∫ z : Plane, g z) ≤ ((2*π)^3*M)^2 := by
  intro g
  let G := fun p : ℝ × ℝ ↦ g (point swapAxes p.1 p.2)
  let O := LinearIsometryEquiv.refl ℝ Plane
  obtain ⟨hi',hM⟩ := h O
  have hg : Continuous g := by
    have hu := plane_hat_cont hf hi
    have hz : Continuous (fun z : Plane ↦ (2*π) • z) := continuous_id.const_smul (2*π)
    have hv := hu.comp hz
    unfold g
    simp_rw [power_five]
    exact continuous_const.mul (((continuous_const.add (hz.norm.pow 2)).sqrt.mul
      ((continuous_const.add (hz.norm.pow 2)).pow 2)).mul (hv.norm.pow 2))
  have he (p : ℝ × ℝ) : G p ≤ (2*π)^6*energy5 O f p.1 p.2 := by
    have hh : point swapAxes p.1 p.2 = point O p.2 p.1 := swapped_point O _ _
    rw [show G p = g (point swapAxes p.1 p.2) by rfl,hh]
    exact energy_reverse hf hi O _ _
  have hg' : Integrable G (volume.prod volume) := by
    apply (hi'.const_mul ((2*π)^6)).mono'
      (hg.measurable.comp (axisMap swapAxes).measurable).aestronglyMeasurable
    filter_upwards with p
    have hp : 0 ≤ G p := mul_nonneg (sq_nonneg _) (power_nn _ _ _)
    change ‖G p‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    exact he p
  have hc : Integrable g := ((axes_area swapAxes).integrable_comp_emb
    (axisMap swapAxes).measurableEmbedding).mp hg'
  refine ⟨hc,?_⟩
  rw [← axes_integral swapAxes]
  refine (integral_mono hg' (hi'.const_mul ((2*π)^6)) he).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (2*π)^6)).trans_eq (by ring)

theorem to_unitary (hf : Continuous f) (hs : HasCompactSupport f) (h : Hfive f M) :
    Sobolev (5/2) (lifted f) ((2*π)^3*M) := by
  obtain ⟨hi,hM⟩ := reflected_majorant hf (hf.integrable_of_hasCompactSupport hs) h
  let c := 2*π
  let g := powerEnergy (5/2) (lifted f)
  have hc : 0 < c := by unfold c; positivity
  have hv := dilated_integrable (inv_pos.mpr hc) hi
    (fun z ↦ mul_nonneg (sq_nonneg _) (power_nn _ _ _))
  have he : (fun z : Plane ↦ (c⁻¹)^2*(c^2*g (c • (c⁻¹ • z)))) = g := by
    funext z
    rw [smul_inv_smul₀ hc.ne',inv_pow,inv_mul_cancel_left₀ (by positivity : c^2 ≠ 0)]
  change Integrable (fun z : Plane ↦ (c⁻¹)^2*(c^2*g (c • (c⁻¹ • z)))) at hv
  rw [he] at hv
  exact ⟨hv,(dilated_integral hc g).symm.trans_le hM⟩

#print axioms weight_comparison
#print axioms energy_reverse
#print axioms reflected_majorant
#print axioms to_unitary

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
