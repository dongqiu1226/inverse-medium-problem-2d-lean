import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lemma 6.3, lines 2513–2555. Class C. Separate the leading
variational term when differentiating the Hamilton equation. Only the
first differential of the vector field must be uniformly bounded. -/
noncomputable section
open scoped ContDiff
namespace Helmholtz.Instability.P1Flow

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def tailCost (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * ((i+1).factorial:ℝ)

theorem tail_nonneg (n : ℕ) : 0 ≤ tailCost n := by
  unfold tailCost
  positivity

theorem leading {n : ℕ} {g : F → G} {f : E → F} {x : E} {C D : ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ (i+1) g (f x)‖ ≤ C)
    (hd : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ (n+1) (g ∘ f) x‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ (n+1) f x‖ + tailCost n * C * D^(n+1) := by
  have hg' := (contDiff_infty_iff_fderiv.mp hg)
  have hf' := (contDiff_infty_iff_fderiv.mp hf)
  let L := ContinuousLinearMap.compL ℝ E F G
  have he : fderiv ℝ (g ∘ f) = fun y => L (fderiv ℝ g (f y)) (fderiv ℝ f y) :=
    funext fun y => fderiv_comp y (hg'.1 (f y)) (hf'.1 y)
  rw [← norm_iteratedFDeriv_fderiv,he]
  refine (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (contDiff_infty.mp (hg'.2.comp hf) n) (contDiff_infty.mp hf'.2 n) x (n:=n) le_rfl
    (ContinuousLinearMap.norm_compL_le ℝ E F G)).trans ?_
  rw [Finset.sum_range_succ',add_comm _ ((n.choose 0 : ℝ) * _ * _)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,norm_iteratedFDeriv_zero,
    Function.comp_apply,Nat.sub_zero,norm_iteratedFDeriv_fderiv]
  refine add_le_add le_rfl ?_
  unfold tailCost
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have ha : ‖iteratedFDeriv ℝ (i+1) (fderiv ℝ g ∘ f) x‖ ≤
      (↑(i+1).factorial : ℝ) * C * D^(i+1) := by
    refine norm_iteratedFDeriv_comp_le (contDiff_infty.mp hg'.2 (i+1)) (contDiff_infty.mp hf (i+1)) le_rfl x ?_ ?_
    · intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      exact hC j (by omega)
    · exact fun j h₁ h₂ => hd j h₁ (by omega)
  have hb := hd (n-(i+1)+1) (by omega) (by omega)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans ha))).trans_eq ?_
  rw [show D^(n+1) = D^(i+1) * D^(n-(i+1)+1) by rw [← pow_add];congr 1;omega]
  ring

#print axioms tailCost
#print axioms tail_nonneg
#print axioms leading
end Helmholtz.Instability.P1Flow

