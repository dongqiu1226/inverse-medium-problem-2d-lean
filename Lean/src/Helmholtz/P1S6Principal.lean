import Helmholtz.P1S6WeightedOps
import Helmholtz.P1S6EnergyJet

/-! Lemma 6.3, lines 2513–2555. Class C. The order function 1+|ζ|² and the principal symbol are controlled globally, with all mixed derivatives. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def W (x : Phase E) := 1 + ‖mom x‖^2

omit [FiniteDimensional ℝ E] in
theorem W_one (x : Phase E) : 1 ≤ W x := le_add_of_nonneg_right (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem W_pos (x : Phase E) : 0 < W x := zero_lt_one.trans_le (W_one x)

omit [FiniteDimensional ℝ E] in
theorem mom_jet (x : Phase E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i mom x‖ ≤ max 1 ‖mom x‖ := by
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_max_right _ _
  | succ i => exact ((linear_diff (mom (E:=E)) i x).trans mom_le).trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
theorem kinetic_order : Weighted W (fun _ => square (E:=E)) := by
  refine ⟨fun x => (W_pos x).le,fun _ _ => square_smooth,
    fun n => ⟨2^n,0,one_le_pow₀ (by norm_num),fun N _ x _ => ?_⟩⟩
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hb : ‖B‖ ≤ 1 := norm_innerSL_le ℝ
  have he : square (E:=E) = fun y => B (mom y) (mom y) :=
    funext fun y => (real_inner_self_eq_norm_sq (mom y)).symm
  have hs : ContDiff ℝ n (mom (E:=E)) := (mom (E:=E)).contDiff
  rw [he,pow_zero,mul_one]
  refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hs hs x (n:=n) le_rfl hb).trans ?_
  have hc : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← hc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul (mom_jet x i) (mom_jet x (n-i)) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))).trans ?_
  rw [← pow_two]
  unfold W
  rcases le_total 1 ‖mom x‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one
  rw [max_eq_left h,one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem p_order : Weighted W M.p := by
  have hh := kinetic_order.add ((Weighted.trivial_iff.mpr M.moderate_index.neg).grow W_one)
  have he : M.p = fun N x => square x + -M.index N x :=
    funext fun _ => funext fun _ => sub_eq_add_neg _ _
  rw [he]
  exact hh

omit [FiniteDimensional ℝ E] in
theorem compare :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ →
    W x ≤ C * max 1 |M.p N x| := by
  obtain ⟨B,hB⟩ := M.upper
  refine ⟨2+|B|,by linarith [abs_nonneg B],fun N hn x hx => ?_⟩
  have hv := (hB N hn x hx).trans (le_abs_self _)
  have hp := (le_abs_self (M.p N x)).trans (le_max_right 1 _)
  have hz := mul_le_mul_of_nonneg_left (le_max_left 1 |M.p N x|) (abs_nonneg B)
  change 1+‖mom x‖^2 ≤ _
  have he : ‖mom x‖^2 = M.p N x + M.index N x := by unfold p;ring
  nlinarith [le_max_left 1 |M.p N x|]

#print axioms W
#print axioms W_one
#print axioms W_pos
#print axioms mom_jet
#print axioms kinetic_order
#print axioms p_order
#print axioms compare
end Model
end Helmholtz.Instability.P1Flow

