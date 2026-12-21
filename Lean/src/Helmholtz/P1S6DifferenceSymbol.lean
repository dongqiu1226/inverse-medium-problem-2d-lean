import Helmholtz.P1S6DifferenceRules

/-! Lemma 6.3, lines 2513–2555. Class C. Pointwise finite differences on a symbol class. No norm is imposed on the full space of functions. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

def points (t : ℝ) (m : ℕ) (f : ℝ → E → F) (b : ℝ) (x : E) :=
  step t m (fun u => f u x) b

variable {f : ℝ → E → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem points_succ (t : ℝ) (m : ℕ) (b : ℝ) (g : ℝ → E → F) :
    points t (m+1) g b = t⁻¹ • (points t m g (b+t) - points t m g b) := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem points_linear {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (E → F) →ₗ[ℝ] G) (t : ℝ) (m : ℕ) (b : ℝ) (g : ℝ → E → F) :
    step t m (fun u => L (g u)) b = L (points t m g b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp only [step,points_succ,ih,map_smul,map_sub]

theorem points_smooth (h : ∀ b, ContDiff ℝ ∞ (f b)) (t : ℝ) (m : ℕ) (b : ℝ) :
    ContDiff ℝ ∞ (points t m f b) := by
  induction m generalizing b with
  | zero => exact h b
  | succ m ih => exact ((ih (b+t)).sub (ih b)).const_smul t⁻¹

theorem points_iterate (h : ∀ b, ContDiff ℝ ∞ (f b))
    (t : ℝ) (m : ℕ) (b : ℝ) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (points t m f b) x =
      step t m (fun u => iteratedFDeriv ℝ n (f u) x) b := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    have hd (c : ℝ) := (contDiff_infty.mp (points_smooth h t m c) n).contDiffAt (x:=x)
    have hs : ContDiffAt ℝ n (points t m f (b+t) - points t m f b) x := (hd (b+t)).sub (hd b)
    rw [points_succ,iteratedFDeriv_const_smul_apply hs,
      iteratedFDeriv_sub_apply (hd (b+t)) (hd b),ih,ih,step]


#print axioms points
#print axioms points_succ
#print axioms points_linear
#print axioms points_smooth
#print axioms points_iterate
end Difference
end Helmholtz.Instability.P1Flow

