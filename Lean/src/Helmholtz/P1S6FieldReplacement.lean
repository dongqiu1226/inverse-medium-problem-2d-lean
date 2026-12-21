import Helmholtz.P1S6StepLoss
import Helmholtz.P1S6IncidentSandwich

/-! Lemma 6.3, lines 2513–2555. Class C. Zeroth order loss in replacing the total field twice. The four powers of k are absorbed in the choice of expansion order. -/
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

omit [IsScalarTower ℝ ℂ V] in
theorem replacement {U v s : V} {Q T R E : Act V} (J Y : Act V)
    {W Z : ℝ} (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hp : ∀ u w, ‖pair u w‖ ≤ ‖u‖ * ‖w‖)
    (hq : Q = T + R + E) (ht : pair v (T v) = 0) (hv : v = U + J s)
    (ha : ∀ u w, pair u (R w) = pair (Y u) w)
    (hu : ‖U‖ ≤ W) (hf : ‖v‖ ≤ W) (hs : ‖s‖ ≤ W)
    (he : ‖E‖ ≤ Z) (hj : ‖R.comp J‖ ≤ Z) (hy : ‖Y.comp J‖ ≤ Z) :
    ‖pair v (Q v) - pair U (R U)‖ ≤ 3*Z*W^2 := by
  have aux {L : Act V} {w : V} (hl : ‖L‖ ≤ Z) (hw : ‖w‖ ≤ W) :
      ‖L w‖ ≤ Z*W := (L.le_opNorm _).trans (mul_le_mul hl hw (norm_nonneg _) hZ)
  have hb := (hp v (E v)).trans (mul_le_mul hf (aux he hf) (norm_nonneg _) hW)
  have hc := (hp v ((R.comp J) s)).trans (mul_le_mul hf (aux hj hs) (norm_nonneg _) hW)
  have hd := (hp ((Y.comp J) s) U).trans
    (mul_le_mul (aux hy hs) hu (norm_nonneg _) (mul_nonneg hZ hW))
  rw [replace_pair pair J Y hq ht hv ha]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hb hc)) hd)).trans_eq (by ring)

theorem replacement_power {m L : ℕ} {h C W N : ℝ} (hh : 0 < h)
    {f : H} (he : ‖f‖ ≤ 3*(C*h^(loss m+4)*N^L)*(W*h⁻¹)^2) :
    ‖(h⁻¹)^2 • f‖ ≤ (3*C*W^2)*h^(loss m)*N^L := by
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [pow_add]
  field_simp


#print axioms replacement
#print axioms replacement_power
end Model
end Helmholtz.Instability.P1Flow

