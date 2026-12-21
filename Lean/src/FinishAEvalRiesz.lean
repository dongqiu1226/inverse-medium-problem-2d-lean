import FinishAEvalNorm

/-! Pass from operator-valued derivatives of scalar evaluations to
the actual Hilbert rows. The complex phase is fixed by testing against
both f and i f. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Filter Set Metric InnerProductSpace
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
local instance realSourceEvalRiesz (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] probeGroup probeSpace
variable {A : H →L[ℂ] State} {n : ℕ}

def valueRe : Der 0 →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (continuousMultilinearCurryFin0 ℝ Plane ℂ).toContinuousLinearEquiv.toContinuousLinearMap

def recover (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Probe H 0 →L[ℝ] H :=
  ((toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ H (Der 0) ℝ valueRe)

def row (s : Scalar A (n+1)) (x : Plane) : H :=
  recover H (sample s 0 (Nat.zero_le _) x)

theorem reads_real (s : Scalar A (n+1)) (x : Plane) (f : H) :
    (inner ℂ (row s x) f).re = (s.value f x).re := by
  change inner ℝ (row s x) f = _
  let F := valueRe.comp (sample s 0 (Nat.zero_le _) x)
  have he : inner ℝ ((toDual ℝ H).symm F) f = F f :=
    toDual_symm_apply (𝕜:=ℝ) (y:=F)
  refine he.trans ?_
  change (continuousMultilinearCurryFin0 ℝ Plane ℂ
    (iteratedFDeriv ℝ 0 (s.value f) x)).re = _
  rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]

theorem reads (s : Scalar A (n+1)) (f : H) :
    ⇑(A f) =ᵐ[volume] fun x => inner ℂ (row s x) f := by
  refine (s.represents f).trans (ae_of_all _ ?_)
  intro x
  apply Complex.ext
  · exact (reads_real s x f).symm
  have h := reads_real s x (Complex.I • f)
  rw [inner_smul_right,s.scale,Pi.smul_apply,smul_eq_mul] at h
  simpa using h.symm

theorem row_smooth (s : Scalar A (n+1)) : ContDiff ℝ n (row s) :=
  (recover H).contDiff.comp (sample_smooth s n 0 (by omega))

theorem row_estimate (s : Scalar A (n+1)) {h C : ℝ} (hc : 0 < C) (hh : 0 < h)
    (hb : ∀ j ≤ n, ∀ x f,
      ‖iteratedFDeriv ℝ j (s.value f) x‖ ≤ C*(h^(j+1))⁻¹*‖f‖) :
    ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (row s) x‖ ≤
      ((1+‖recover H‖)*C)*(h^(j+1))⁻¹ := by
  intro j hj x
  have hu := sample_smooth s j 0 (by omega)
  refine ((recover H).norm_iteratedFDeriv_comp_left (hu.contDiffAt (x:=x)) (n:=j) le_rfl).trans ?_
  rw [mul_assoc (1+‖recover H‖) C]
  apply mul_le_mul (le_add_of_nonneg_left zero_le_one) _ (norm_nonneg _) (by positivity)
  apply sample_norm s j 0 (by omega) _ (by positivity)
  rw [zero_add]
  exact hb _ hj x

#print axioms reads
#print axioms row_estimate
end Helmholtz.Main.Evaluation
end
