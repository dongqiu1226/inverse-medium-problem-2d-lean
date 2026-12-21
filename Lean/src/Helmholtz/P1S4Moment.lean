import Helmholtz.P1S4MomentumRow

/-! Lemma 4.4, C. Arbitrary h-scale moments of the input
row, uniformly in the column point and in h. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open Helmholtz.P1Short Helmholtz.P1Fourier
open scoped Real SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {h : ℝ}

def moment (b : Symbol) (h : ℝ) (N : ℕ) (y z : Plane) :=
  (1+‖h⁻¹ • (z-y)‖)^N * ‖fixedRow b h y z‖

theorem Pure.moment_ae (hb : Pure b) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ∀ y, ∀ᵐ z ∂volume,
      moment b h N y z ≤ envelope (2*π*h) C (z-y) := by
  obtain ⟨D,hD,h₁⟩ := hb.exchange.uniform_slices (N+3)
  let A := 2^(N+3) * P1Fourier.factor (N+3) * D
  have ha : 0 ≤ A := by unfold A P1Fourier.factor; positivity
  refine ⟨(2*π)^N*(1+A),by positivity,?_⟩
  intro h hh y
  filter_upwards [hb.fixed_ae hh y] with z hz
  let u := (2*π*h)⁻¹ • (z-y)
  have hp := spatial_to_fourier (hb.exchange.sectionAt y) (N+3) D hD (h₁ y) u
  rw [Nat.cast_add,Nat.cast_ofNat,neg_add,Real.rpow_add (by positivity),
    Real.rpow_neg (by positivity),Real.rpow_natCast] at hp
  have h₂ : (1+‖u‖)^N * ‖𝓕 (hb.exchange.sectionAt y) u‖ ≤ (1+A)*weightZ u := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    change (1+‖u‖)^N * (A * (((1+‖u‖)^N)⁻¹ * weightZ u)) ≤ _
    rw [mul_left_comm ((1+‖u‖)^N),mul_inv_cancel_left₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (by unfold weightZ; positivity)
  have h₃ : (1+‖h⁻¹ • (z-y)‖)^N ≤ (2*π)^N * (1+‖u‖)^N := by
    rw [← mul_pow,show h⁻¹ • (z-y) = (2*π) • u by
      unfold u; rw [smul_smul]; congr 1; field_simp,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_gt_three]) _
  rw [moment,hz,RCLike.norm_conj,row_exact hh,norm_smul (((2*π*h)^2:ℝ)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((2*π*h)^2:ℝ)⁻¹),← inv_pow]
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_assoc ((2*π)^N)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ (2*π)^N)) (by positivity : 0 ≤ (2*π*h)⁻¹^2)).trans_eq ?_
  unfold envelope u
  ring

theorem Pure.moment_mass (hb : Pure b) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ∀ y,
      Integrable (moment b h N y) ∧ (∫ z, moment b h N y z) ≤ C := by
  obtain ⟨C,hC,ha⟩ := hb.moment_ae N
  refine ⟨C*massZ,mul_pos hC space_mass,?_⟩
  intro h hh y
  obtain ⟨hi,hb⟩ := envelope_mass (by positivity : 0 < 2*π*h) hC.le
  have hu := hi.comp_sub_right y
  have hm : Integrable (moment b h N y) := by
    apply hu.mono'
    · exact (show Continuous (fun z : Plane => (1+‖h⁻¹ • (z-y)‖)^N) by fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _).norm
    filter_upwards [ha h hh y] with z hz
    rwa [Real.norm_of_nonneg (by unfold moment; positivity)]
  refine ⟨hm,(integral_mono_ae hm hu (ha h hh y)).trans ?_⟩
  simpa only [integral_sub_right_eq_self] using hb

#print axioms Pure.moment_ae
#print axioms Pure.moment_mass
end Helmholtz.P1S4Actual
end
