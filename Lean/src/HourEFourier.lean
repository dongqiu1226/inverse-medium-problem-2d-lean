import HourEProfiles
import ModulatedFourier
import Helmholtz.SliceReconstruction

/-! main.tex 2124–2136. Exact profile transforms in the angular
normalization used by the manuscript. Two Schwartz seminorms suffice. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Concentration (hat direction basisVec)
open Helmholtz.Concentration.Lines (angular_scale)
open Helmholtz.Concentration.BTwo (inner_basis direction_unit)
open Helmholtz.Instability.Profile (hat_cosine cosine)
open scoped Real ContDiff SchwartzMap FourierTransform
set_option maxHeartbeats 2000000

def bumpE (z : Plane) : ℂ := profile z
def transE (f : Plane → ℝ) := hat (fun z => (f z : ℂ))
def carrierE (N : ℝ) := N • basisVec 0

theorem bumpE_compact : HasCompactSupport bumpE :=
  profile.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)

theorem bumpE_smooth : ContDiff ℝ ∞ bumpE :=
  Complex.ofRealCLM.contDiff.comp profile.contDiff

theorem bumpE_integrable : Integrable bumpE :=
  bumpE_smooth.continuous.integrable_of_hasCompactSupport bumpE_compact

theorem carrierE_value (N : ℝ) (z : Plane) : inner ℝ z (carrierE N) = N*z 0 := by
  rw [carrierE,real_inner_smul_right,inner_basis]

theorem carrierE_norm (N : ℝ) : ‖carrierE N‖ = |N| := by
  have he : basisVec 0 = direction 0 := by simp [direction,basisVec]
  rw [carrierE,he,norm_smul,direction_unit,Real.norm_eq_abs,mul_one]

theorem oscillatoryE_hat (N : ℝ) (ξ : Plane) :
    transE (oscillatory N) ξ =
      (hat bumpE (ξ-carrierE N) + hat bumpE (ξ-carrierE (-N)))/2 := by
  have he : (fun z : Plane => (oscillatory N z : ℂ)) = cosine (carrierE N) bumpE := by
    funext z
    rw [cosine,carrierE_value,oscillatory,Complex.ofReal_mul,mul_comm] <;> rfl
  rw [transE,he,hat_cosine bumpE_integrable,show carrierE (-N) = -carrierE N by
    rw [carrierE,carrierE,neg_smul],sub_neg_eq_add]

theorem localizedE_hat {N : ℝ} (hn : 0 < N) (ξ : Plane) :
    transE (localized N) ξ = ((N^2 : ℝ)⁻¹:ℝ) • hat bumpE (N⁻¹ • ξ) := by
  let g := fun z : Plane => Complex.exp (-Complex.I*(inner ℝ z (N⁻¹ • ξ):ℂ))*bumpE z
  have he (z : Plane) : Complex.exp (-Complex.I*(inner ℝ z ξ:ℂ))*(localized N z:ℂ) =
      g (N • z) := by
    unfold g
    rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hn.ne'] <;> rfl
  unfold transE hat
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume g N (hR:=hn.le),finrank_euclideanSpace_fin,
    mul_smul_comm] <;> rfl

def decayE (H : ℝ) : Prop := ∀ ξ : Plane, (1+‖ξ‖^2)*‖hat bumpE ξ‖ ≤ H

theorem decayE_exists : ∃ H : ℝ, 0 < H ∧ decayE H := by
  let β : 𝓢(Plane,ℂ) := bumpE_compact.toSchwartzMap bumpE_smooth
  let c := 2*π
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨A,hA,ha⟩ := (𝓕 β).decay 0 0
  obtain ⟨D,hD,hd⟩ := (𝓕 β).decay 2 0
  refine ⟨c⁻¹*(A+c^2*D)+1,by positivity,?_⟩
  intro ξ
  let w := c⁻¹ • ξ
  have hξ : c • w = ξ := smul_inv_smul₀ hc.ne' _
  have he : hat bumpE ξ = ((c:ℝ):ℂ)⁻¹ * 𝓕 β w := by
    rw [← hξ,SchwartzMap.fourier_coe]
    exact angular_scale bumpE w
  have hnorm : ‖ξ‖ = c*‖w‖ := by
    calc
      _ = ‖c • w‖ := by rw [hξ]
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have h₁ := ha w
  have h₂ := hd w
  rw [norm_iteratedFDeriv_zero,pow_zero,one_mul] at h₁
  rw [norm_iteratedFDeriv_zero] at h₂
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hnorm]
  calc
    _ = c⁻¹*(‖𝓕 β w‖+c^2*(‖w‖^2*‖𝓕 β w‖)) := by ring
    _ ≤ c⁻¹*(A+c^2*D) := mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) (by positivity)
    _ ≤ _ := by linarith

theorem decayE_split {H r s : ℝ} (h : decayE H) {ξ : Plane}
    (hr : |r| ≤ ‖ξ‖) (hs : |s| ≤ ‖ξ‖) :
    ‖hat bumpE ξ‖^2 ≤ H^2 * windowE r * windowE s := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₁ h₂
  have hd := pow_le_pow_left₀ (by positivity) (h ξ) 2
  rw [mul_pow] at hd
  unfold windowE
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  calc
    _ = ((1+r^2)*(1+s^2))*‖hat bumpE ξ‖^2 := by ring
    _ ≤ (1+‖ξ‖^2)^2*‖hat bumpE ξ‖^2 := by
      rw [pow_two (1+‖ξ‖^2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (add_le_add_right h₁ _) (add_le_add_right h₂ _) (by positivity) (by positivity))
        (sq_nonneg _)
    _ ≤ _ := hd

end Helmholtz.P1S5Flow.Perturb
end
