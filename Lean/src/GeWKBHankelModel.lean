import GeWKBHankel

/-!
Lemma 5.2, lines 1506–1507 and 1526. Classification C.
The order-one phase is shifted by π/2 from order zero. This yields
the radial derivative with coefficient −3/(8r).
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {k r : ℝ}

def flatPhase (k r : ℝ) := PhaseLift.wave (k*r + π/4)
def derivativeModel (k r : ℝ) :=
  flatPhase k r * (flatPrincipal r:ℂ) * (freq k - 3/(8*(r:ℂ)))

theorem plus_quarter (t : ℝ) :
    PhaseLift.wave (t-π/4) * Complex.I = PhaseLift.wave (t+π/4) := by
  rw [← wave_quarter,← wave_additive]
  congr 1
  ring

theorem plus_half (t : ℝ) :
    PhaseLift.wave (t-π/2-π/4) = -PhaseLift.wave (t+π/4) := by
  have hh : PhaseLift.wave (t+π/4) =
      PhaseLift.wave (t-π/2-π/4)*Complex.I*Complex.I := by
    rw [← wave_quarter,← wave_additive,← wave_additive]
    congr 1
    ring
  rw [hh,mul_assoc,Complex.I_mul_I]
  ring

theorem scaled_coefficient (hk : 0 < k) (hr : 0 < r) :
    hankelScale k * (hankelRoot (k*r):ℂ) = (flatPrincipal r:ℂ) * Complex.I := by
  rw [← scale_root hk hr,hankelScale]
  push_cast
  ring

theorem hankel_zero (hk : 0 < k) (hr : 0 < r) :
    hankelScale k * hankelFirst 0 (k*r) = flatRay k r := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi := Complex.I_ne_zero
  unfold hankelFirst
  rw [← mul_assoc,← mul_assoc,scaled_coefficient hk hr,
    flatRay,PhaseLift.Single.wkb,flat_ratio hr,← plus_quarter]
  simp only [Nat.cast_zero,zero_mul,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  push_cast
  field_simp
  ring_nf
  <;> simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
  <;> ring

theorem hankel_one (hk : 0 < k) (hr : 0 < r) :
    -(k:ℂ) * (hankelScale k * hankelFirst 1 (k*r)) = derivativeModel k r := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : hankelScale k * hankelFirst 1 (k*r) =
      (flatPrincipal r:ℂ)*Complex.I * (-flatPhase k r) *
      (1+Complex.I*(3/(8*(k:ℂ)*(r:ℂ)))) := by
    unfold hankelFirst
    rw [← mul_assoc,← mul_assoc,scaled_coefficient hk hr]
    simp only [Nat.cast_one,one_mul,one_pow,mul_one]
    rw [plus_half,flatPhase]
    push_cast
    ring
  rw [he,derivativeModel,freq]
  field_simp
  ring_nf
  <;> simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
  <;> ring

#print axioms plus_quarter
#print axioms plus_half
#print axioms scaled_coefficient
#print axioms hankel_zero
#print axioms hankel_one
end Helmholtz.Paper.WKB
end
