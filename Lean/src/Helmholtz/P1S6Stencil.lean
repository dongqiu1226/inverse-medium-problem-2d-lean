import Helmholtz.P1S6OperatorRate

/-! Lemma 6.3, lines 2513–2555. Class C. A one-sided stencil inside the closed slab, including both endpoints. The small h power is clipped only to define the family at large h. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

def mesh (m : ℕ) (x : Regime) :=
  (min x.h 1)^(m+4) * (x.N^3)⁻¹ / ((m:ℝ)+1)

def increment (m : ℕ) (x : Regime) :=
  if x.b ≤ 0 then mesh m x else -mesh m x

theorem mesh_pos (m : ℕ) (x : Regime) : 0 < mesh m x := by
  have hh := lt_min x.hp zero_lt_one
  have hn := zero_lt_one.trans_le x.hn
  unfold mesh
  positivity

theorem magnitude (m : ℕ) (x : Regime) : |increment m x| = mesh m x := by
  unfold increment
  split <;> simp [abs_of_pos (mesh_pos m x)]

theorem increment_ne (m : ℕ) (x : Regime) : increment m x ≠ 0 :=
  abs_pos.mp ((magnitude m x).symm ▸ mesh_pos m x)

theorem radius (m : ℕ) (x : Regime) :
    m * mesh m x ≤ (x.N^3)⁻¹ := by
  let v := (x.N^3)⁻¹
  have hn := zero_lt_one.trans_le x.hn
  have hv : 0 ≤ v := by unfold v;positivity
  have hh := lt_min x.hp zero_lt_one
  have hp : min x.h 1 ^ (m+4) ≤ 1 := pow_le_one₀ hh.le (min_le_right x.h 1)
  rw [mesh,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hw : (min x.h 1)^(m+4) * v ≤ v := mul_le_of_le_one_left hv hp
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m)).trans (by unfold v at *;nlinarith)

theorem contained (m : ℕ) (x : Regime) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ m) :
    |x.b+s*increment m x| ≤ (x.N^3)⁻¹ := by
  have h := (mul_le_mul_of_nonneg_right hu (mesh_pos m x).le).trans (radius m x)
  have hl := mul_nonneg hs (mesh_pos m x).le
  have hx := abs_le.mp x.hb
  unfold increment
  split <;> rw [abs_le] <;> constructor <;> linarith


#print axioms mesh
#print axioms increment
#print axioms mesh_pos
#print axioms magnitude
#print axioms increment_ne
#print axioms radius
#print axioms contained
end Difference
end Helmholtz.Instability.P1Flow

