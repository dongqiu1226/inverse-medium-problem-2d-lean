import Helmholtz.P1S6OnShell

/-! Lemma 6.3, lines 2513–2555. Class C. The volume equation and uniqueness of its homogeneous solution imply both the two-parameter resolvent identity and the left inverse for Green's formula. -/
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

variable (G : ℝ → Act V) (Q L F : Act V)
  {O : Set ℝ}
  (hfree : ∀ t ∈ O, ∀ y, G t y = F (y + (L+t • Q) (G t y)))
  (hzero : ∀ t ∈ O, ∀ y, y = F ((L+t • Q) y) → y = 0)

include hfree in
theorem volume_solution {t : ℝ} (ht : t ∈ O) (y : V) :
    y + G t ((L+t • Q) y) =
      y + F ((L+t • Q) (y + G t ((L+t • Q) y))) := by
  rw [map_add (L+t • Q)]
  exact congrArg (y + ·) (hfree t ht _)

include hzero in
theorem volume_unique {t : ℝ} (ht : t ∈ O) {y u v : V}
    (hu : u = y + F ((L+t • Q) u)) (hv : v = y + F ((L+t • Q) v)) : u = v := by
  apply sub_eq_zero.mp
  apply hzero t ht
  rw [map_sub,map_sub]
  exact (congrArg₂ (fun a d : V => a-d) hu hv).trans (add_sub_add_left_eq_sub _ _ _)

include hfree hzero in
theorem left_inverse {t : ℝ} (ht : t ∈ O) (y : V) :
    (ContinuousLinearMap.id ℂ V + (G t).comp (L+t • Q)) (y - F ((L+t • Q) y)) = y := by
  let w := y - F ((L+t • Q) y)
  change w + G t ((L+t • Q) w) = y
  exact volume_unique Q L F hzero ht (volume_solution G Q L F hfree ht w)
    (by unfold w;abel)

include hfree hzero in
theorem resolvent_law (t : ℝ) (ht : t ∈ O) (s : ℝ) (hs : s ∈ O) (y : V) :
    G s y - G t y = (s-t) • G t (Q (G s y)) := by
  let z := (s-t) • G t (Q (G s y))
  have hv : G s y - G t y =
      F ((s-t) • Q (G s y)) + F ((L+t • Q) (G s y - G t y)) := by
    have he := congrArg₂ (fun a d : V => a-d) (hfree s hs y) (hfree t ht y)
    refine he.trans ?_
    rw [← map_sub,← map_add]
    apply congrArg F
    simp only [map_sub,_root_.add_apply,_root_.smul_apply,sub_smul]
    abel
  have hz : z = F ((s-t) • Q (G s y)) + F ((L+t • Q) z) := by
    have he := hfree t ht ((s-t) • Q (G s y))
    rw [(G t).map_smul_of_tower,map_add] at he
    exact he
  exact volume_unique Q L F hzero ht hv hz


#print axioms volume_solution
#print axioms volume_unique
#print axioms left_inverse
#print axioms resolvent_law
end Model
end Helmholtz.Instability.P1Flow

