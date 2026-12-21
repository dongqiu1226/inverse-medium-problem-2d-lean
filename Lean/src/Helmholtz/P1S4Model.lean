import Helmholtz.P1S4Neumann
import Helmholtz.P1S4Free

/-! Lemma 4.2, lines 895–898, C. Resolve a bounded uniformly
positive medium directly on L². The proof uses neither a limiting
absorption estimate nor any propagation bound. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct Real
namespace Helmholtz.P1S4Resolvent

structure Model (m : Plane → ℝ) (h c C : ℝ) where
  M : Op
  V : Op
  K : Op
  lower : 0 < c
  upper : 0 < C
  smooth : Continuous m
  bounds : ∀ x, c ≤ m x ∧ m x ≤ C
  mass : Multiplier (fun x => Real.sqrt (m x)) M
  potential : Multiplier (fun x => C - m x) V
  action : Free C h K
  hM : ‖M‖ ≤ Real.sqrt C
  hV : ‖V‖ ≤ C - c
  hK : ‖K‖ ≤ C⁻¹
  adj : K† = K

variable {m : Plane → ℝ} {h c C : ℝ}

theorem exists_model (h : ℝ) (hc : 0 < c) (hC : 0 < C) (hm : Continuous m)
    (hb : ∀ x, c ≤ m x ∧ m x ≤ C) : Nonempty (Model m h c C) := by
  have hcc : c ≤ C := (hb 0).1.trans (hb 0).2
  obtain ⟨M,hM,hM'⟩ := multiplier (a:=fun x => Real.sqrt (m x))
    hm.sqrt.measurable (Real.sqrt_nonneg C)
    (fun x => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hb x).2)
  obtain ⟨V,hV,hV'⟩ := multiplier (a:=fun x => C - m x) (continuous_const.sub hm).measurable
    (sub_nonneg.mpr hcc) (fun x => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
      exact sub_le_sub_left (hb x).1 _)
  obtain ⟨K,hK,hK',hK''⟩ := free h hC
  exact ⟨⟨M,V,K,hc,hC,hm,hb,hM,hV,hK,hM',hV',hK',hK''⟩⟩

namespace Model

variable (L : Model m h c C)

def R := Green L.K L.V
def J := L.M * L.R * L.M
def S := (1 + L.V * L.R) * L.M

theorem norm_R : ‖L.R‖ ≤ c⁻¹ := green_norm L.lower L.upper L.hK L.hV

theorem self_R : L.R† = L.R := green_adjoint L.lower L.upper L.hK L.hV L.adj
  L.potential.selfAdjoint

theorem self_J : L.J† = L.J := by
  rw [J,← star_eq_adjoint,star_mul,star_mul,star_eq_adjoint,star_eq_adjoint,
    L.mass.selfAdjoint,L.self_R,mul_assoc]

theorem norm_J : ‖L.J‖ ≤ C/c := by
  have hc := L.lower
  have hC := L.upper
  refine ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul L.hM L.norm_R (norm_nonneg _) (by positivity)))
    L.hM (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [mul_right_comm,← sq,Real.sq_sqrt hC.le,div_eq_mul_inv]

theorem identity : L.J = L.M * L.K * L.S := by
  have he : L.R = L.K + L.K * L.V * L.R := fixed L.lower L.upper L.hK L.hV
  rw [J,S]
  calc
    _ = L.M * (L.K + L.K * L.V * L.R) * L.M := congrArg (fun Z => L.M * Z * L.M) he
    _ = _ := by simp only [mul_add,add_mul,mul_assoc,one_mul]

#print axioms norm_R
#print axioms self_R
#print axioms self_J
#print axioms norm_J
#print axioms identity
end Model
#print axioms exists_model
end Helmholtz.P1S4Resolvent
end
