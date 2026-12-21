import Helmholtz.Interfaces

/-! Lemma 4.4, lines 1014–1034, C. Exact interaction-picture
identity for two bounded generators on physical L². The variable
operator only acts on the outside of the generator difference. -/
noncomputable section
open NormedSpace ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct
namespace Helmholtz.P1S4Evolution

def wave (A : Op) (t : ℝ) := exp (t • (Complex.I • A))

theorem zero (A : Op) : wave A 0 = 1 := by simp [wave]

theorem derivative (A : Op) (t : ℝ) :
    HasDerivAt (wave A) (wave A t * (Complex.I • A)) t :=
  hasDerivAt_exp_smul_const (Complex.I • A) t

theorem derivative' (A : Op) (t : ℝ) :
    HasDerivAt (wave A) ((Complex.I • A) * wave A t) t :=
  hasDerivAt_exp_smul_const' (Complex.I • A) t

theorem back (A : Op) (s t : ℝ) :
    HasDerivAt (fun r => wave A (s-r)) (-(wave A (s-t) * (Complex.I • A))) t := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    (derivative A (s-t)).scomp t ((hasDerivAt_id' t).const_sub s)

def product (A B : Op) (s t : ℝ) := wave A (s-t) * wave B t

theorem difference (A B : Op) (s t : ℝ) :
    HasDerivAt (product A B s)
      (Complex.I • (wave A (s-t) * (B-A) * wave B t)) t := by
  convert (back A s t).mul (derivative' B t) using 1 <;> try rfl
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,neg_mul,mul_assoc,smul_sub]
  abel

theorem wave_norm {A : Op} (hA : IsSelfAdjoint A) (t : ℝ) : ‖wave A t‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ Op
  have h : IsSelfAdjoint (t • A) := by
    rw [← algebraMap_smul ℂ t A]
    exact IsSelfAdjoint.smul (show IsSelfAdjoint (t:ℂ) by simp [isSelfAdjoint_iff]) hA
  have hU : wave A t ∈ unitary Op := by
    rw [wave,smul_comm]
    exact exp_mem_unitary_of_mem_skewAdjoint (h.smul_mem_skewAdjoint Complex.conj_I)
  exact opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul,norm_map_of_mem_unitary hU])

#print axioms zero
#print axioms derivative
#print axioms derivative'
#print axioms back
#print axioms difference
#print axioms wave_norm
end Helmholtz.P1S4Evolution
end
