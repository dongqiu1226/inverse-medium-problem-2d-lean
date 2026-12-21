import Helmholtz.P1S6NormalizeEnergy

/-! Lemma 6.3, lines 2513–2555. Class C. All mixed derivatives of the regularized elliptic inverse have order (1+|ζ|²)⁻¹ uniformly on the unbounded phase space. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def inverseSymbol (N : ℝ) := divide ∘ M.p N

omit [FiniteDimensional ℝ E] in
theorem inverse_order : Weighted (fun x => (W x)⁻¹) M.inverseSymbol := by
  refine ⟨fun x => (inv_pos.mpr (W_pos x)).le,fun N hn => divide_smooth.comp (M.p_smooth hn),fun n => ?_⟩
  obtain ⟨B,hB,h⟩ := M.compare
  obtain ⟨D,hD,d⟩ := divide_compact n
  obtain ⟨C,L,hC,hp⟩ := M.p_order.upto n
  let A := B * (n.factorial:ℝ) * D * (C*B)^n
  refine ⟨max 1 A,L*n,le_max_left _ _,fun N hn x hx => ?_⟩
  have hpN := zero_le_one.trans hn
  obtain ⟨c,hc,ht,he⟩ := divide_scale (M.p N x)
  have hs : |c| * W x ≤ B := by
    rw [hc,inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left 1 |M.p N x|)),mul_comm]
    exact h N hn x hx
  have hv := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hB)
    (one_le_pow₀ (n:=L) hn)
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) :
      ‖iteratedFDeriv ℝ i (c • M.p N) x‖ ≤ (C*B*N^L)^i := by
    rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (M.p_smooth hn) i).contDiffAt,
      norm_smul,Real.norm_eq_abs]
    apply le_trans _ (le_self_pow₀ hv (by omega : i ≠ 0))
    refine (mul_le_mul_of_nonneg_left (hp N hn x hx i hi') (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_right_comm C B]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hpN _))
  unfold inverseSymbol
  rw [M.normalize_energy hn n x he]
  have hk := norm_iteratedFDeriv_comp_le (contDiff_infty.mp divide_smooth n)
    (contDiff_infty.mp ((M.p_smooth hn).const_smul c) n) le_rfl x (fun j hj => d j hj _ ht) hf
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 A) (pow_nonneg hpN _)) (inv_pos.mpr (W_pos x)).le)
  have hw : |c| ≤ B * (W x)⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ (W_pos x)];exact hs
  refine (mul_le_mul hw hk (norm_nonneg _) ((abs_nonneg _).trans hw)).trans_eq ?_
  unfold A
  rw [mul_pow,pow_mul]
  ring

#print axioms inverseSymbol
#print axioms inverse_order
end Model
end Helmholtz.Instability.P1Flow

