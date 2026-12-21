import Helmholtz.P1S6MixedTime

/-! Lemma 6.3, lines 2513–2555. Class C. Higher variational equations from the original ordinary differential equation. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem higher (n : ℕ) {f v : ℝ → E → F} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hv : ∀ t x, HasDerivAt (fun s => f s x) (v t x) t) (t : ℝ) (x : E) :
    HasDerivAt (fun s => iteratedFDeriv ℝ n (f s) x) (iteratedFDeriv ℝ n (v t) x) t := by
  induction n generalizing F with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hv t x)
  | succ n ih =>
    have h := ih (space_smooth hf) (swap hf hv)
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h

#print axioms higher
end Helmholtz.Instability.P1Flow

