import CnHatFrame

/-!
Lines 174–177 and 664. Use the unitary angular-frequency Fourier transform of the paper on the plane. The Jacobian cancels the squared amplitude factor. The unscaled frequency weight on the trace side is smaller, so the radius of the H^(5/2) ball is unchanged.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace


def powerEnergy (s : ℝ) (g : Plane → ℂ) (ξ : Plane) :=
  (1+‖ξ‖^2)^s * ‖hat g ξ‖^2

def Sobolev (s : ℝ) (g : Plane → ℂ) (M : ℝ) :=
  Integrable (powerEnergy s g) ∧ (∫ ξ, powerEnergy s g ξ) ≤ M^2

def swapAxes : Frame where
  toFun p := pair (p 1) (p 0)
  invFun p := pair (p 1) (p 0)
  map_add' := by
    intro p q
    apply ArcFrame.plane_ext <;> simp only [PiLp.add_apply,pair_zero,pair_one]
  map_smul' := by
    intro a p
    apply ArcFrame.plane_ext <;> simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,pair_zero,pair_one]
  left_inv p := by simp only [pair_zero,pair_one,pair_coordinates]
  right_inv p := by simp only [pair_zero,pair_one,pair_coordinates]
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair (p 1) (p 0)‖^2 = _
    simp only [square_plane,pair_zero,pair_one,add_comm]

theorem swapped_point (O : Frame) (x y : ℝ) :
    point (swapAxes.trans O) x y = point O y x := by
  change O (pair (pair x y 1) (pair x y 0)) = O (pair y x)
  rw [pair_one,pair_zero]

theorem power_nn (s : ℝ) (g : Plane → ℂ) (ξ : Plane) : 0 ≤ powerEnergy s g ξ := by
  unfold powerEnergy
  positivity

theorem power_five (g : Plane → ℂ) (ξ : Plane) :
    powerEnergy (5/2) g ξ =
      Real.sqrt (1+‖ξ‖^2)*(1+‖ξ‖^2)^2*‖hat g ξ‖^2 := by
  rw [powerEnergy,show (5/2:ℝ) = 1/2+((2:ℕ):ℝ) by norm_num,
    Real.rpow_add (by positivity),Real.rpow_natCast,Real.sqrt_eq_rpow]

theorem radial_scaled (O : Frame) (ξ η : ℝ) :
    radial ξ η ≤ 1+‖(2*π) • point O ξ η‖^2 := by
  have hπ : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hv := le_mul_of_one_le_left (sq_nonneg ‖point O ξ η‖)
    (show 1 ≤ (2*π)^2 from one_le_pow₀ hπ)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [point_norm] at hv ⊢
  unfold radial
  linarith

variable {f : Fn} {M : ℝ}

theorem energy_majorant (hf : Continuous f) (hi : Integrable f)
    (O : Frame) (ξ η : ℝ) :
    energy5 O f η ξ ≤
      (2*π)^2*powerEnergy (5/2) (lifted f) ((2*π) • point O ξ η) := by
  have h₀ : 0 ≤ radial ξ η := by unfold radial; positivity
  have h₁ := radial_scaled O ξ η
  have h₂ := mul_le_mul (Real.sqrt_le_sqrt h₁) (pow_le_pow_left₀ h₀ h₁ 2)
    (sq_nonneg _) (Real.sqrt_nonneg _)
  rw [energy5,total_hat hf hi,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,power_five]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity :
    0 ≤ (2*π)^2*‖hat (lifted f) ((2*π) • point O ξ η)‖^2)).trans_eq (by ring)

theorem from_unitary (hf : Continuous f) (hs : HasCompactSupport f)
    (hw : Sobolev (5/2) (lifted f) M) : Hfive f M := by
  intro O
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  let g := powerEnergy (5/2) (lifted f)
  let v := fun ξ : Plane ↦ (2*π)^2*g ((2*π) • ξ)
  have hv : Integrable v := dilated_integrable (by positivity) hw.1 (power_nn _ _)
  have hu := axes_integrable (swapAxes.trans O) hv
  have h₀ : Continuous (Function.uncurry (energy5 O f)) := by
    have hc := total_cont hf hi O
    change Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (radial p.2 p.1) *
      (radial p.2 p.1)^2 * ‖total O f p.2 p.1‖^2)
    have hr : Continuous (fun p : ℝ × ℝ ↦ radial p.2 p.1) := by unfold radial; fun_prop
    exact (hr.sqrt.mul (hr.pow 2)).mul (hc.norm.pow 2)
  have he (p : ℝ × ℝ) :
      energy5 O f p.1 p.2 ≤ v (point (swapAxes.trans O) p.1 p.2) := by
    rw [swapped_point]
    exact energy_majorant hf hi O _ _
  have hn : Integrable (Function.uncurry (energy5 O f)) (volume.prod volume) := by
    apply hu.mono' h₀.aestronglyMeasurable
    filter_upwards with p
    have hq : 0 ≤ energy5 O f p.1 p.2 := by unfold energy5; positivity
    change ‖energy5 O f p.1 p.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hq]
    exact he p
  refine ⟨hn,(integral_mono hn hu he).trans ?_⟩
  rw [axes_integral]
  exact (dilated_integral (by positivity : 0 < 2*π) g).trans_le hw.2

#print axioms swapped_point
#print axioms power_nn
#print axioms power_five
#print axioms radial_scaled
#print axioms energy_majorant
#print axioms from_unitary

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
