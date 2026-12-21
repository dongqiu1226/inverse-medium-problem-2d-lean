import Helmholtz.RayLinearization
import Helmholtz.P1RayStrong
/-!
Class C, Lemma 5.5, lines 1681–1684.
In dimension two an unnormalized contraction followed by a nonnegative
unit-mass smoothing is contractive on the full H¹ Fourier graph.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Helmholtz.P1RayFourier MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1000000

theorem weight_scale {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ξ : Plane) :
    a * weight ξ ≤ weight (a • ξ) := by
  unfold weight
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  nlinarith only [pow_le_pow_left₀ ha.le ha' 2]

theorem graph_contract {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {v : Contrast} {g : State} (hg : HOneCoordinate v g) {i : Test 1}
    (hstep : ∀ᵐ ξ ∂(volume : Measure Plane),
      ‖freq i.val ξ‖ ≤ a^2 * ‖freq v (a • ξ)‖) :
    ∃ w : State, HOneCoordinate i.val w ∧ ‖w‖^2 ≤ ‖g‖^2 := by
  let f := fun ξ => weight ξ • freq i.val ξ
  have hm : Measurable f :=
    weight_continuous.measurable.smul (Lp.stronglyMeasurable (freq i.val)).measurable
  have hi : Integrable (fun ξ => a^2 * ‖g (a • ξ)‖^2) volume :=
    ((integrable_comp_smul_iff volume (fun ξ => ‖g ξ‖^2) ha.ne').mpr
      (Lp.memLp g).norm.integrable_sq).const_mul _
  have he : ∀ᵐ ξ ∂(volume : Measure Plane), ‖f ξ‖^2 ≤ a^2 * ‖g (a • ξ)‖^2 := by
    have hga := (Measure.quasiMeasurePreserving_smul (volume : Measure Plane) ha.ne').ae hg
    filter_upwards [hga,hstep] with ξ hξ hs
    have hw := zero_le_one.trans (weight_one ξ)
    have hw' := zero_le_one.trans (weight_one (a • ξ))
    dsimp only [f]
    rw [hξ, norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hw,abs_of_nonneg hw',← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ weight ξ * (a^2 * ‖freq v (a • ξ)‖) := mul_le_mul_of_nonneg_left hs hw
      _ = a * (a * weight ξ * ‖freq v (a • ξ)‖) := by ring
      _ ≤ _ := by gcongr; exact weight_scale ha ha' ξ
  have hfi : Integrable (fun ξ => ‖f ξ‖^2) volume := by
    refine hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [he] with ξ hξ
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hm₂ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hfi
  refine ⟨hm₂.toLp f,hm₂.coeFn_toLp,?_⟩
  rw [wave_energy]
  refine le_trans (b := ∫ ξ, ‖f ξ‖^2) ?_ ((integral_mono_ae hfi hi he).trans ?_)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hm₂.coeFn_toLp] with ξ hξ
    rw [hξ]
  · rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
       (fun ξ => ‖g ξ‖^2) a (hR := ha.le),← wave_energy,
       show Module.finrank ℝ Plane = 2 by simp [Plane],smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

theorem freq_dist (u v : Contrast) : dist (freq u) (freq v) = dist u v := by
  have h₁ : freq u - freq v = freq (u-v) := by
    change Lp.fourierTransformₗᵢ Plane ℂ (Complex.ofRealCLM.compLpL 2 volume u) -
      Lp.fourierTransformₗᵢ Plane ℂ (Complex.ofRealCLM.compLpL 2 volume v) =
      Lp.fourierTransformₗᵢ Plane ℂ (Complex.ofRealCLM.compLpL 2 volume (u-v))
    rw [map_sub,map_sub]
  rw [dist_eq_norm,dist_eq_norm,h₁,freq,Lp.norm_fourier_eq]
  have hs : ‖Complex.ofRealCLM.compLp (u-v)‖^2 = ‖u-v‖^2 := by
    rw [wave_energy,← real_inner_self_eq_norm_sq (u-v),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (u-v)] with ξ hξ
    rw [hξ,real_inner_self_eq_norm_sq]
    simp
  nlinarith only [hs,norm_nonneg (Complex.ofRealCLM.compLp (u-v)),norm_nonneg (u-v)]

theorem graph_dist {u v : Contrast} {f g : State} (hf : HOneCoordinate u f)
    (hg : HOneCoordinate v g) : dist u v ≤ dist f g := by
  rw [← freq_dist,dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf,hg,Lp.coeFn_sub f g,Lp.coeFn_sub (freq u) (freq v)] with ξ hu hv hx hy
  rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hu,hv,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (weight_one ξ))]
  exact le_mul_of_one_le_left (norm_nonneg _) (weight_one ξ)

#print axioms weight_scale
#print axioms graph_contract
#print axioms freq_dist
#print axioms graph_dist
end Helmholtz.Interfaces.RayCompactness
end
