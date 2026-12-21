import Mathlib.Analysis.InnerProductSpace.PiL2
import Helmholtz.P1S6WeylGradient

/-! Lemma 6.3, lines 2513–2555. Class C. The first coefficient equals the physical Hamilton bracket in any orthonormal frame. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : OrthonormalBasis (Fin 2) ℝ E) {N : ℝ}

omit [FiniteDimensional ℝ E] in
theorem sum_frame (L : Phase E →L[ℝ] ℝ) (A : E →L[ℝ] Phase E) (u : E) :
    (∑ i : Fin 2, inner ℝ (e i) u * L (A (e i))) = L (A u) := by
  have h := congrArg (fun y => L (A y)) (e.sum_repr' u)
  simpa only [map_sum,map_smul,smul_eq_mul] using h

theorem cp_first_sum (hn : 1 ≤ N) (b : ℝ) (x : E × E) {a : Phase E → ℝ}
    (ha : Differentiable ℝ a) :
    M.cp e 1 N a (pin b x) = -M.H N b a x := by
  let L := fderiv ℝ a (pin b x)
  let A : E →L[ℝ] Phase E :=
    (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
  let D : E →L[ℝ] Phase E := (ContinuousLinearMap.id ℝ E).prod 0
  let u := push M.r (M.Q N) b x.1
  let z := (2:ℝ) • x.2
  let f (i : Fin 2) := inner ℝ (e i) u * L (A (e i)) + inner ℝ (e i) z * L (D (e i))
  have he : (∑ v : Fin 1 → Fin 2, f (v 0)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)) f
  have h : M.H N b a x = L (A u) + L (D z) := by
    unfold H
    rw [fderiv_comp x (ha _) (pin_jet b x).differentiableAt,(pin_jet b x).fderiv,← map_add]
    apply congrArg L
    change (z,u,(0:ℝ)) = ((0:E),u,(0:ℝ)) + (z,(0:E),(0:ℝ))
    ext <;> simp
  unfold cp
  have hh (v : Fin 1 → Fin 2) : M.cpTerm e 1 v N a (pin b x) = -f (v 0) :=
    M.cp_first e hn b x a v
  simp only [hh,Finset.sum_neg_distrib,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  rw [he,h]
  unfold f
  rw [Finset.sum_add_distrib,sum_frame,sum_frame]

theorem weyl_bracket (hn : 1 ≤ N) (b : ℝ) (x : E × E) {a : Phase E → ℝ}
    (ha : Differentiable ℝ a) :
    (weyl e 1 (M.p N) a (pin b x) - weyl e 1 a (M.p N) (pin b x))/2 =
      M.H N b a x := by
  rw [M.weyl_pc e hn (by norm_num),M.weyl_cp e hn (by norm_num),M.cp_first_sum e hn b x ha]
  ring

#print axioms sum_frame
#print axioms cp_first_sum
#print axioms weyl_bracket
end Model
end Helmholtz.Instability.P1Flow

