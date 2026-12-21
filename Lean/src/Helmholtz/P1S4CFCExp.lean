import Helmholtz.P1S4Evolution

/-! Lemma 4.4, C. Exact identification of the evolutions
of bounded selfadjoint generators with the continuous functional
calculus for real spectral parameters. -/
noncomputable section
open NormedSpace ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct Real
namespace Helmholtz.P1S4Evolution

def character (t : ℝ) (z : ℂ) := Complex.exp ((t:ℂ) * Complex.I * z)

theorem exponential {A : Op} (hA : IsSelfAdjoint A) (t : ℝ) :
    cfc (character t) A = wave A t := by
  let s : ℂ := (t:ℂ) * Complex.I
  have hs : IsStarNormal (cfc (s * ·) A) := cfc_predicate _ _
  change cfc (Complex.exp ∘ (s * ·)) A = _
  rw [cfc_comp _ _ A hA.isStarNormal, CFC.complex_exp_eq_normedSpace_exp hs,
    cfc_const_mul_id s A hA.isStarNormal,wave]
  unfold s
  rw [mul_smul]
  congr 1

theorem character_real (t : ℝ) (z : ℂ) (hz : z = (z.re:ℂ)) :
    character t z = Complex.exp (((t*z.re:ℝ):ℂ)*Complex.I) := by
  rw [character,Complex.ofReal_mul]
  congr 1
  calc
    _ = (t:ℂ) * Complex.I * (z.re:ℂ) := congrArg ((t:ℂ) * Complex.I * ·) hz
    _ = _ := by ring

theorem wave_continuous (A : Op) : Continuous (wave A) :=
  continuous_iff_continuousAt.mpr fun t => (derivative A t).continuousAt

#print axioms exponential
#print axioms character_real
#print axioms wave_continuous
end Helmholtz.P1S4Evolution
end
