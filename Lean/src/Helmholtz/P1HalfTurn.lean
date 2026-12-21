import Helmholtz.P1Sphere
import Helmholtz.Instability

/-! Section 6, lines 2390–2420, C. Precise half-turn phase and local
unprojected comparison, keeping both spectral localization errors. -/
noncomputable section
open Set
namespace Helmholtz.Instability.P1Sphere

def clock (ν : ℝ) : ℂ := Complex.exp (Complex.I * Real.pi * ν)
def factor (ν : ℝ) : ℂ := -Complex.I * clock ν

theorem clock_unit (ν : ℝ) : ‖clock ν‖ = 1 := by simp [clock,Complex.norm_exp]
theorem factor_unit (ν : ℝ) : ‖factor ν‖ = 1 := by simp [factor,clock_unit]

theorem weight_zero (l : ℕ) (ν : ℝ) : weight l ν 0 = -Complex.I * (-1:ℂ)^l := by
  unfold weight freq
  rw [← spectral_phase l]
  congr 1
  push_cast
  ring

theorem weight_pi (l : ℕ) (ν : ℝ) : weight l ν Real.pi = (clock ν)⁻¹ := by
  unfold weight clock
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (s : Finset ι) (b : ι → X) (deg : ι → ℕ) (χ : ι → ℂ)

theorem at_zero (ν : ℝ) (x : X) (U : X →L[ℂ] X)
    (hu : ∀ i ∈ s, U (b i) = (-1:ℂ)^(deg i) • b i) :
    wave s b deg χ ν 0 x = -Complex.I • U (project s b χ x) := by
  rw [wave,project,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [weight_zero,map_smul,hu i hi,smul_smul,smul_smul]
  congr 1
  ring

theorem at_pi (ν : ℝ) (x : X) :
    wave s b deg χ ν Real.pi x = (clock ν)⁻¹ • project s b χ x := by
  simp [wave,project,weight_pi,Finset.smul_sum,smul_smul,mul_assoc]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem transfer (ν : ℝ) (u v : Y) :
    ‖(clock ν)⁻¹ • u - -Complex.I • v‖ = ‖u - factor ν • v‖ := by
  have hn : clock ν ≠ 0 := norm_ne_zero_iff.mp (by rw [clock_unit]; norm_num)
  rw [← one_mul ‖_ - _‖,← clock_unit ν,← norm_smul,smul_sub,smul_inv_smul₀ hn,smul_smul]
  rw [factor,mul_comm (clock ν)]

/-- x is the extended wave, r is its D−ν residual, U is antipodal pullback.
The hypothesis on propagation is only for the spatial complement of the
backward half-rays. The residual is needed locally in the tube. -/
theorem local_half_turn (hb : Orthonormal ℂ b) (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1)
    (ν : ℝ) (x r : X) (A : X →L[ℂ] Y) (B U : X →L[ℂ] X)
    (hu : ∀ i ∈ s, U (b i) = (-1:ℂ)^(deg i) • b i)
    (hr : ∀ i ∈ s, inner ℂ (b i) r = ((freq (deg i):ℂ) - (ν:ℂ)) * inner ℂ (b i) x)
    {ε : ℝ} (hprop : ∀ t ∈ Icc 0 Real.pi, ∀ y : X,
      ‖A (wave s b deg χ ν t (y-B y))‖ ≤ ε*‖y‖) :
    ‖A x - factor ν • A (U x)‖ ≤
      ‖A (x-project s b χ x)‖ + (‖A‖*‖B r‖ + ε*‖r‖)*Real.pi +
      ‖A (U (x-project s b χ x))‖ := by
  have h := local_duhamel s b deg χ hb hχ ν x r A B hr hprop
  rw [at_pi,at_zero _ _ _ _ _ _ U hu,map_smul,map_smul,transfer] at h
  let p := project s b χ x
  have he : A x - factor ν • A (U x) = A (x-p) + (A p-factor ν • A (U p)) -
      factor ν • A (U (x-p)) := by
    rw [map_sub,map_sub,map_sub,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl h)) ?_)
  rw [norm_smul,factor_unit,one_mul]

#print axioms clock_unit
#print axioms factor_unit
#print axioms weight_zero
#print axioms weight_pi
#print axioms at_zero
#print axioms at_pi
#print axioms transfer
#print axioms local_half_turn
end Helmholtz.Instability.P1Sphere
