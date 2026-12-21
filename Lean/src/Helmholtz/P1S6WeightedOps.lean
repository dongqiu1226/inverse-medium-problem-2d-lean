import Helmholtz.P1S6Weighted

/-! Lemma 6.3, lines 2513–2555. Class C. The order functions multiply under bilinear products. Directional words preserve the order. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Weighted
variable {a : ℝ → Phase E → F} {w v : Phase E → ℝ}

theorem product {g : ℝ → Phase E → ℝ} (hg : Weighted v g) (ha : Weighted w a) :
    Weighted (fun x => v x * w x) (fun N x => g N x • a N x) := by
  refine ⟨fun x => mul_nonneg (hg.nonneg x) (ha.nonneg x),
    fun N hn => (hg.smooth N hn).smul (ha.smooth N hn),fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := hg.upto n
  obtain ⟨D,M,hD,j⟩ := ha.upto n
  refine ⟨2^n*C*D,L+M,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) hD,fun N hn x hx => ?_⟩
  refine (smul_bound (hg.smooth N hn) (ha.smooth N hn) (h N hn x hx) (j N hn x hx)).trans_eq ?_
  rw [pow_add]
  ring

theorem direction (ha : Weighted w a) (z : Phase E) :
    Weighted w (fun N x => fderiv ℝ (a N) x z) := by
  have hs (N : ℝ) (hn : 1 ≤ N) := (contDiff_infty_iff_fderiv.mp (ha.smooth N hn)).2
  refine ⟨ha.nonneg,fun N hn => (hs N hn).clm_apply contDiff_const,fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ha.bound (n+1)
  refine ⟨max 1 (‖z‖*C),L,le_max_left _ _,fun N hn x hx => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (c:=z)
    (contDiff_infty.mp (hs N hn) n).contDiffAt (n:=n) le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  refine (mul_le_mul_of_nonneg_left (h N hn x hx) (norm_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (zero_le_one.trans hn) _)) (ha.nonneg x)

theorem ordered (ha : Weighted w a) (l : List (Phase E)) :
    Weighted w (fun N => word l (a N)) := by
  induction l with
  | nil => exact ha
  | cons z l ih => exact ih.direction z

#print axioms product
#print axioms direction
#print axioms ordered
end Weighted
end Helmholtz.Instability.P1Flow

