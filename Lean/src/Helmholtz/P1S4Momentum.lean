import Helmholtz.Data

/-! Lemma 4.4, C. Momentum derivatives of a joint smooth family
remain smooth in all variables. Smoothness in the external
parameters will be used before substituting the rough coefficients. -/
noncomputable section
open Set
open scoped ContDiff
namespace Helmholtz.P1S4Momentum

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def moment (j : ℕ) (F : X × E → Y) (z : X × E) :=
  iteratedFDeriv ℝ j (fun ξ => F (z.1,ξ)) z.2

theorem first {F : X × E → Y} {z : X × E} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun p : X × E => fderiv ℝ (fun ξ => F (p.1,ξ)) p.2) z := by
  refine ContDiffAt.fderiv (f := fun p : X × E => fun ξ => F (p.1,ξ))
    (g := Prod.snd) (n := ∞) ?_ contDiffAt_snd (by simp)
  have h' : ContDiffAt ℝ ∞ (fun q : (X × E) × E => (q.1.1,q.2)) (z,z.2) := by
    fun_prop
  exact h.comp (z,z.2) h'

theorem smooth_moment {F : X × E → Y} {z : X × E} (h : ContDiffAt ℝ ∞ F z) (j : ℕ) :
    ContDiffAt ℝ ∞ (moment j F) z := by
  induction j with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E Y).symm.toContinuousLinearEquiv
    exact L.toContinuousLinearMap.contDiff.contDiffAt.comp z h
  | succ j ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => E) Y).symm.toContinuousLinearEquiv
    exact L.toContinuousLinearMap.contDiff.contDiffAt.comp z (first ih)

#print axioms first
#print axioms smooth_moment
end Helmholtz.P1S4Momentum
end
