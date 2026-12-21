import Helmholtz.P1S6HamiltonFlow

/-! Lemma 6.3, lines 2513–2555. Class C. Return to unscaled b in the full phase space. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def embed : E × E →L[ℝ] Phase E :=
  (ContinuousLinearMap.fst _ _ _).prod ((ContinuousLinearMap.snd _ _ _).prod 0)

def fixedPar : Phase E →L[ℝ] Phase E :=
  (0 : Phase E →L[ℝ] E).prod ((0 : Phase E →L[ℝ] E).prod par)

def extend (φ : ℝ → Phase E → E × E) (t : ℝ) (x : Phase E) :=
  ((φ t x).1, (φ t x).2, par x)

theorem extend_par (φ : ℝ → Phase E → E × E) (t : ℝ) (x : Phase E) :
    par (extend φ t x) = par x := rfl

theorem extend_smooth {φ : ℝ → Phase E → E × E} (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ (Function.uncurry (extend φ)) :=
  hφ.fst.prodMk (hφ.snd.prodMk ((par (E:=E)).contDiff.comp contDiff_snd))

theorem extend_diff {φ : ℝ → Phase E → E × E} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (t : ℝ) (x : Phase E) (i : ℕ) :
    ‖iteratedFDeriv ℝ (i+1) (extend φ t) x‖ ≤
      ‖embed (E:=E)‖ * ‖iteratedFDeriv ℝ (i+1) (φ t) x‖ + ‖fixedPar (E:=E)‖ := by
  have ht : ContDiff ℝ ∞ (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have he : extend φ t = fun y => (embed ∘ φ t) y + fixedPar y := by
    funext y
    change ((φ t y).1,(φ t y).2,par y) =
      ((φ t y).1,(φ t y).2,(0:ℝ)) + ((0:E),(0:E),par y)
    ext <;> simp
  rw [he]
  exact add_bound ((embed (E:=E)).contDiff.comp ht) (fixedPar (E:=E)).contDiff
    ((embed (E:=E)).norm_iteratedFDeriv_comp_left (contDiff_infty.mp ht (i+1)).contDiffAt
      (n:=i+1) le_rfl) (linear_diff (fixedPar (E:=E)) i x)

#print axioms embed
#print axioms fixedPar
#print axioms extend
#print axioms extend_par
#print axioms extend_smooth
#print axioms extend_diff
end Helmholtz.Instability.P1Flow

