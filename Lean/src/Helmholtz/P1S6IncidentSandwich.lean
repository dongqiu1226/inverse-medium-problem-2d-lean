import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Helmholtz.P1S6WeakHomogeneous

/-! Lemma 6.3, lines 2513–2555. Class C. The incident sandwich as a fixed linear map. Only its left input needs the Herglotz operator estimate. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

variable (pair : V →L[ℝ] V →L[ℝ] H)

def sandwich (k : ℝ) (U : V) : Act V →ₗ[ℝ] H where
  toFun R := k^2 • pair U (R U)
  map_add' R T := by rw [_root_.add_apply,map_add,smul_add]
  map_smul' c R := by
    simp only [_root_.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm _ _ _

theorem sandwich_bound {k D : ℝ} {U : V} (hk : 0 < k) (hd : 0 ≤ D)
    (hu : ‖U‖ ≤ D) (h : ∀ w, ‖pair U w‖ ≤ D*k^(-(1/2:ℝ))*‖w‖) (R : Act V) :
    ‖sandwich pair k U R‖ ≤ D^2*k^(3/2:ℝ)*‖R‖ := by
  change ‖k^2 • pair U (R U)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have hr := (R.le_opNorm U).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have hi : k^2*k^(-(1/2:ℝ)) = k^(3/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hk]
    norm_num
  refine (mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_left hr
    (by positivity))) (sq_nonneg k)).trans_eq ?_
  rw [← hi]
  ring

omit [IsScalarTower ℝ ℂ V] in
theorem replace_pair {U v s : V} {Q T R E : Act V} (J Y : Act V)
    (hq : Q = T + R + E) (ht : pair v (T v) = 0) (hv : v = U + J s)
    (ha : ∀ u w, pair u (R w) = pair (Y u) w) :
    pair v (Q v) - pair U (R U) =
      pair v (E v) + pair v ((R.comp J) s) + pair ((Y.comp J) s) U := by
  have hr : R v = R U + (R.comp J) s := by rw [hv,map_add];rfl
  have hl : pair v (R U) = pair U (R U) + pair ((Y.comp J) s) U := by
    rw [hv,map_add,_root_.add_apply,ha (J s) U];rfl
  rw [hq,_root_.add_apply,_root_.add_apply,map_add,map_add,ht,hr,map_add,hl]
  abel


#print axioms sandwich
#print axioms sandwich_bound
#print axioms replace_pair
end Model
end Helmholtz.Instability.P1Flow

