import Helmholtz.P1S4ReadModel

/-! Lemma 4.4, C. The same row construction gives the
pointwise bound for M R from the L² norm of the forcing. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real InnerProduct
namespace Helmholtz.P1S4Resolvent

def readCost (c C : ℝ) := Real.sqrt C * (C/c) * area C

theorem readCost_nonneg {c : ℝ} (hc : 0 < c) (C : ℝ) (hC : 0 < C) : 0 ≤ readCost c C := by
  unfold readCost area
  positivity

theorem Read.applied {K : Op} {u : Plane → State} {D : ℝ} (hu : Read K u D) (f : State) :
    ∀ᵐ x ∂volume, ‖K f x‖ ≤ D * ‖f‖ := by
  filter_upwards [hu.acts f] with x hx
  rw [hx]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hu.bound x) (norm_nonneg _))

variable {m : Plane → ℝ} {h c C : ℝ} (L : Model m h c C)

theorem Model.one_sided (hh : 0 < h) : ∃ u, Read (L.M * L.R) u (readCost c C / h) := by
  have hc := L.lower
  have hC := L.upper
  have ha : 0 ≤ area C / h := by unfold area; positivity
  have hv : ‖1 + L.V * L.R‖ ≤ C/c := by
    have hone : ‖(1:Op)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by simp
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hone ((norm_mul_le _ _).trans
      (mul_le_mul L.hV L.norm_R (norm_nonneg _) ((norm_nonneg _).trans L.hV)))).trans_eq ?_
    field_simp
    ring
  have he : L.M * L.R = L.M * L.K * (1 + L.V * L.R) := by
    have h₁ : L.R = L.K + L.K * L.V * L.R := fixed hc hC L.hK L.hV
    refine (congrArg (L.M * ·) h₁).trans ?_
    simp only [mul_add,mul_assoc,mul_one]
  obtain ⟨u,hu⟩ := L.action.read hC hh
  have hm (x) : |Real.sqrt (m x)| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (L.bounds _).2
  have h₁ := hu.compose L.M (1 + L.V * L.R) L.smooth.sqrt hm L.mass
  rw [he]
  refine ⟨_,h₁.enlarge ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv ha)
    (Real.sqrt_nonneg C)).trans_eq ?_
  unfold readCost
  ring

theorem upgrade {F : Plane → ℝ} {D : ℝ} (hc : Continuous F)
    (h : ∀ᵐ x ∂volume, F x ≤ D) (x : Plane) : F x ≤ D := by
  have he : (fun x => min (F x) D) = F :=
    (Continuous.ae_eq_iff_eq (volume : Measure Plane) (hc.min continuous_const) hc).mp
      (h.mono fun _ hx => min_eq_left hx)
  exact min_eq_left_iff.mp (congrFun he x)

#print axioms readCost_nonneg
#print axioms Read.applied
#print axioms Model.one_sided
#print axioms upgrade
end Helmholtz.P1S4Resolvent
end
