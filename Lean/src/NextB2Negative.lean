import NextB2Uniform
import Helmholtz.P1S5Polarized
import Helmholtz.P1S5ScaleRecover

/-! The compact multiplier localizes arbitrary L¹∩L² test data to
the larger disk. Its weighted Fourier envelope controls both the
homogeneous singularity and the inhomogeneous norm of the result. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel (liftR lift_integrable lift_fourier)
open Helmholtz.P1S5Symbol (Symbol)
open Helmholtz.P1S5Riesz (localKernel local_nonneg local_int)
open Helmholtz.P1S5Gain (Inside)
open MeasureTheory Filter FourierTransform
open scoped Real
set_option maxHeartbeats 1900000

variable {p : SpectrumE} {v q : Contrast} {D B r : ℝ}

theorem negative_input (hv : Integrable (⇑v) volume) :
    Square (rootMass negativeE (𝓕 (liftR v))) ‖half v‖ := by
  have hm := (hat_cont (lift_integrable hv)).measurable
  have h : Square (fun z => ‖half v z‖) ‖half v‖ :=
    ⟨fun z => norm_nonneg _,(Lp.stronglyMeasurable _).measurable.norm,
      (Lp.memLp (half v)).norm.integrable_sq,norm_nonneg _,(energy _).symm.le⟩
  refine h.transfer (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.inv.sqrt.mul hm.norm) ?_
  filter_upwards [half_ae v,lift_fourier hv] with ξ hx he
  rw [hx,divide,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),he,
    rootMass,negativeE,Real.sqrt_inv]

theorem negative_symbol (hp : Symbol p D) (hd : 0 ≤ D) (x z : Plane) :
    (root x)⁻¹*‖𝓕 p (x-z)‖ ≤ kernel D (x-z)*(root z)⁻¹ := by
  have hx := root_pos x
  have hz := root_pos z
  have hr := reach_pos (x-z)
  have hk := κ_pos
  have he : root z ≤ κ*Real.sqrt (reach (x-z))*root x := by
    simpa only [reach,norm_sub_rev z x] using root_shift z x
  rw [← div_eq_inv_mul,← div_eq_mul_inv,div_le_div_iff₀ hx hz]
  calc
    _ ≤ ‖𝓕 p (x-z)‖*(κ*Real.sqrt (reach (x-z))*root x) := by gcongr
    _ ≤ ‖𝓕 p (x-z)‖*(κ*Real.sqrt (reach (x-z))*root x)*(κ*reach (x-z)) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le κ_le
        (le_add_of_nonneg_right (norm_nonneg _)))
    _ = (κ^2*(Real.sqrt (reach (x-z))*reach (x-z)*‖𝓕 p (x-z)‖))*root x := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (shift_bound hp hd _) (sq_nonneg κ)) hx.le).trans_eq
        (by unfold kernel;ring)

theorem product_point (hp : Symbol p D) (hd : 0 ≤ D) (hv : Integrable (⇑v) volume)
    (z : Plane) :
    (root z)⁻¹*‖𝓕 (fun x => liftR v x*p x) z‖ ≤
      average (kernel D) (rootMass negativeE (𝓕 (liftR v))) z ∧
    average (kernel D) (rootMass negativeE (𝓕 (liftR v))) z ≤ cost D*‖half v‖ := by
  have hu := negative_input hv
  have hk := (kernel_bounds hd).2
  have he := csE (hk.meas.comp (measurable_const.sub measurable_id :
      Measurable (fun x : Plane => z-x))) hu.meas (hk.int.comp_sub_left z) hu.int hk.pos hu.pos
    ((integral_sub_left_eq_self (fun x => kernel D x^2) volume z).trans_le hk.bound) hu.bound
  rw [average_swap]
  refine ⟨?_,he.2⟩
  have hz := inv_pos.mpr (root_pos z)
  rw [ordinary_hat hp hd (lift_integrable hv),← Real.norm_of_nonneg hz.le,
    ← norm_smul,← integral_smul]
  refine norm_integral_le_of_norm_le he.1 ?_
  filter_upwards with ξ
  rw [norm_smul,Real.norm_of_nonneg hz.le,norm_mul,← mul_assoc,rootMass,negativeE,
    Real.sqrt_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (negative_symbol hp hd _ _) (norm_nonneg _)

theorem weighted_all (hp : Symbol p D) (hd : 0 ≤ D) (hv : Integrable (⇑v) volume)
    (hq : Integrable (⇑q) volume)
    (he : ∀ᵐ x ∂volume, liftR q x = liftR v x*p x) :
    ‖half q‖ ≤ (1+cost D)*‖half v‖ ∧
    ∀ᵐ ξ ∂volume, ‖ξ‖ ≤ 1 → ‖freq q ξ‖ ≤ κ*cost D*‖half v‖ := by
  have h := (kernel_bounds hd).1.average (negative_input hv)
  constructor
  · apply le_of_sq_le_sq _ h.pos
    rw [energy]
    refine (h.transfer (fun _ => norm_nonneg _) (Lp.stronglyMeasurable
      (half q)).measurable.norm ?_).bound
    filter_upwards [half_ae q,lift_fourier hq] with ξ hx hu
    rw [hx,divide,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),hu,
      Real.fourier_congr_ae he]
    exact (product_point hp hd hv ξ).1
  filter_upwards [lift_fourier hq] with ξ hu
  intro hx
  rw [hu,Real.fourier_congr_ae he]
  have hs : root ξ ≤ κ := by
    apply le_of_sq_le_sq _ κ_pos.le
    rw [root_sq]
    refine (weight_up ξ).trans ?_
    unfold κ
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*π by positivity),sq_nonneg (2*π),Real.pi_pos]
  have ht := product_point hp hd hv ξ
  rw [mul_assoc κ]
  exact ((inv_mul_le_iff₀ (root_pos ξ)).mp (ht.1.trans ht.2)).trans
    (mul_le_mul_of_nonneg_right hs (mul_nonneg (kernel_bounds hd).1.pos (norm_nonneg _)))

def directCost (D : ℝ) :=
  (κ*cost D)^2*(∫ ξ, localKernel ξ)+κ*(1+cost D)^2

theorem direct_cost_pos (D : ℝ) : 0 ≤ directCost D :=
  add_nonneg (mul_nonneg (sq_nonneg _) local_total.pos) (mul_nonneg κ_pos.le (sq_nonneg _))

theorem weighted_direct (hp : Symbol p D) (hd : 0 ≤ D) (hv : Integrable (⇑v) volume)
    (hq : Inside r q) (he : ∀ᵐ x ∂volume, liftR q x = liftR v x*p x) :
    (∫ w, P1S5Gain.direct q q w ∂(volume.prod volume)) ≤ directCost D*‖half v‖^2 := by
  obtain ⟨U,hU⟩ := P1S5Gain.spectral_exists hq.riesz_int
  rw [P1S5Gain.direct_self hq hU,hU.energy_eq]
  obtain ⟨hm,hl⟩ := weighted_all hp hd hv hq.integrable he
  have h₁ := local_int.const_mul ((κ*cost D*‖half v‖)^2)
  have h₂ := (Lp.memLp (half q)).norm.integrable_sq.const_mul κ
  refine (integral_mono_ae hq.riesz_int (h₁.add h₂) ?_).trans ?_
  · filter_upwards [hl,half_ae q] with ξ hx hξ
    change riesz q ξ ≤ (κ*cost D*‖half v‖)^2 * localKernel ξ + κ * ‖half q ξ‖^2
    rcases le_or_gt ‖ξ‖ 1 with h|h
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg κ_pos.le (sq_nonneg _))
      have hh : ξ ∈ Metric.closedBall (0:Plane) 2 := by
        simpa using h.trans (by norm_num : (1:ℝ) ≤ 2)
      rw [riesz,div_eq_mul_inv,localKernel,Set.indicator_of_mem hh]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx h) _) (by positivity)
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (local_nonneg _)) ?_
    rw [hξ,divide,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (weightE_pos _).le,riesz,← mul_assoc,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← div_eq_mul_inv,le_div_iff₀ (weightE_pos ξ),← div_eq_inv_mul,
      div_le_iff₀ (zero_lt_one.trans h)]
    exact P1S5Gain.weight_upper _ h.le
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,← energy]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hm 2) κ_pos.le)).trans_eq (by unfold directCost;ring)

end Helmholtz.Simple.Upper.HalfOrder
end
