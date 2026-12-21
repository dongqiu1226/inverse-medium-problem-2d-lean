import Helmholtz.P1S6JumpNorm
import Helmholtz.P1S6PushCalculus
import Helmholtz.P1S6GeneratorReduction

/-! Section 6, lines 2281–2295, 2490–2583, C. Columnwise spatial actions commute with the resolvent identities and preserve their operator bounds. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
open GeneratorScales Original P1Flow P1Flow.Model

variable {ι X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X)

def realAction (A : Act Y) := (action b A).restrictScalars ℝ

theorem realAction_bound (A : Act Y) : ‖realAction b A‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact ((action b A).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (action_bound b A) (norm_nonneg _))

theorem action_column (A : Act Y) (v : Columns ι Y) (i : ι) :
    action b A v i = A (v i) := by
  rw [← column b (action b A v),action_eq,comp_apply,column]

theorem realAction_column (A : Act Y) (v : Columns ι Y) (i : ι) :
    realAction b A v i = A (v i) := action_column b A v i

theorem action_affine (A B : Act Y) (t : ℝ) :
    realAction b A + t • realAction b B = realAction b (A+t • B) := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp only [_root_.add_apply,_root_.smul_apply,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,realAction_column]

theorem lift_res (G : ℝ → Act Y) (Q : Act Y) {O : Set ℝ}
    (h : ∀ t ∈ O, ∀ s ∈ O, ∀ y, G s y - G t y = (s-t) • G t (Q (G s y)))
    (t : ℝ) (ht : t ∈ O) (s : ℝ) (hs : s ∈ O) (w : Columns ι Y) :
    realAction b (G s) w - realAction b (G t) w =
      (s-t) • realAction b (G t) (realAction b Q (realAction b (G s) w)) := by
  ext i
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,realAction_column]
  exact h t ht s hs _

theorem lift_free (G Q L J : Act Y) (t : ℝ)
    (h : ∀ y, G y = J (y + (L+t • Q) (G y))) (w : Columns ι Y) :
    realAction b G w =
      action b J (w + (realAction b L + t • realAction b Q) (realAction b G w)) := by
  rw [action_affine]
  ext i
  rw [realAction_column,action_column,lp.coeFn_add,Pi.add_apply,realAction_column,
    realAction_column]
  exact h _

theorem lift_cut (Q L J : Act Y) (t : ℝ)
    (h : ∀ y, J ((L+t • Q) y) = (L+t • Q) y) (w : Columns ι Y) :
    action b J ((realAction b L + t • realAction b Q) w) =
      (realAction b L + t • realAction b Q) w := by
  rw [action_affine]
  ext i
  rw [action_column,realAction_column]
  exact h _

def columnTotal (G : ℝ → Act Y) (Q L : Act Y) (U : Columns ι Y) :=
  total (fun u => realAction b (G u)) (realAction b Q) (realAction b L) U

theorem total_column (G : ℝ → Act Y) (Q L : Act Y) (U : Columns ι Y) (u : ℝ) (i : ι) :
    columnTotal b G Q L U u i = U i + G u ((L+u • Q) (U i)) := by
  simp only [columnTotal,total,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    realAction_column,_root_.add_apply,_root_.smul_apply]


#print axioms realAction
#print axioms realAction_bound
#print axioms action_column
#print axioms realAction_column
#print axioms action_affine
#print axioms lift_res
#print axioms lift_free
#print axioms lift_cut
#print axioms columnTotal
#print axioms total_column
end Helmholtz.Instability.P1HS

