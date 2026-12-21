import Helmholtz.P1S5HalfLift
import Helmholtz.P1S5ResponsePair

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Riesz coordinates and the dual coordinates of the regular remainder.
The pairing is the real Fourier pairing. The common weight cancels
off one null point, with no formal unbounded operator on all of L².
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter Real
set_option maxHeartbeats 1100000

def Spectral (v : Contrast) (u : State) : Prop :=
  ∀ᵐ ξ ∂volume, u ξ = (√‖ξ‖)⁻¹ • freq v ξ

def Raised (f : State) (v : State) : Prop :=
  ∀ᵐ ξ ∂volume, v ξ = √‖ξ‖ • f ξ

variable {v w : Contrast} {u u' f : State} {n : ℕ}

theorem Spectral.energy_ae (hu : Spectral v u) :
    mass u =ᵐ[volume] riesz v := by
  filter_upwards [hu] with ξ hξ
  rw [mass,hξ,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    sq_sqrt (norm_nonneg _),riesz,div_eq_mul_inv,mul_comm]

theorem Spectral.energy_eq (hu : Spectral v u) :
    ‖u‖^2 = ∫ ξ, riesz v ξ := by
  rw [energy]
  exact integral_congr_ae hu.energy_ae

theorem spectral_exists (hv : Integrable (riesz v)) : ∃ u, Spectral v u := by
  let g := fun ξ => (√‖ξ‖)⁻¹ • freq v ξ
  have hm : AEStronglyMeasurable g volume :=
    continuous_norm.sqrt.measurable.inv.aestronglyMeasurable.smul
      (Lp.stronglyMeasurable (freq v)).aestronglyMeasurable
  have hi : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    apply hv.congr
    filter_upwards with ξ
    unfold g
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      sq_sqrt (norm_nonneg _),riesz,div_eq_mul_inv,mul_comm]
  exact ⟨hi.toLp _,hi.coeFn_toLp⟩

theorem freq_minus (v w : Contrast) : freq (v-w) = freq v - freq w := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ w,freq_addition,freq_scale,neg_one_smul,sub_eq_add_neg]

theorem Spectral.sub (hu : Spectral v u) (hv : Spectral w u') : Spectral (v-w) (u-u') := by
  filter_upwards [hu,hv,Lp.coeFn_sub u u',Lp.coeFn_sub (freq v) (freq w)] with ξ hx hy he hf
  rw [he,Pi.sub_apply,hx,hy,freq_minus,hf,Pi.sub_apply,smul_sub]

theorem raised_exists (hf : Integrable (power 1 f)) : ∃ u, Raised f u := by
  let g := fun ξ => √‖ξ‖ • f ξ
  have hm : AEStronglyMeasurable g volume :=
    continuous_norm.sqrt.aestronglyMeasurable.smul (Lp.stronglyMeasurable f).aestronglyMeasurable
  have hi : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    apply hf.congr
    filter_upwards with ξ
    unfold g
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (norm_nonneg _),power,pow_one]
  exact ⟨hi.toLp _,hi.coeFn_toLp⟩

theorem Raised.mass_eq (hu : Raised f u) : mass u =ᵐ[volume] power 1 f := by
  filter_upwards [hu] with ξ hξ
  rw [mass,hξ,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (norm_nonneg _),power,pow_one]

theorem Raised.pair (hu : Raised f u) (hv : Spectral v u') :
    inner ℝ u u' = inner ℝ f (freq v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hn : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hu,hv,hn] with ξ hx hy hξ
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right,
    mul_inv_cancel_left₀ (sqrt_pos.mpr (norm_pos_iff.mpr hξ)).ne']

theorem Raised.axis (hu : Raised f u) (hf : Integrable (power (n+2) f)) (j : Fin 2) :
    Moment n j (mass u) := by
  have hi := power_moment (Lp.stronglyMeasurable f).measurable hf j
  unfold Moment at hi ⊢
  exact hi.congr (EventuallyEq.rfl.mul hu.mass_eq.symm)

theorem tested_gain (hf : Integrable (power (n+2) f)) (hu : Raised f u) {δ : ℝ}
    (hd : 0 < δ) (h : ∀ j t, |t| ≤ δ → inner ℝ (u'-u) (probe n j t u') = 0) :
    Integrable (fun ξ => ‖ξ‖^(n+1) * mass u' ξ) :=
  radial_moment (mass_density u') (fun j => tested_moment n j u' u hd (hu.axis hf j) (h j))

#print axioms Spectral.energy_ae
#print axioms Spectral.energy_eq
#print axioms spectral_exists
#print axioms freq_minus
#print axioms Spectral.sub
#print axioms raised_exists
#print axioms Raised.mass_eq
#print axioms Raised.pair
#print axioms Raised.axis
#print axioms tested_gain
end Helmholtz.P1S5Gain
end
