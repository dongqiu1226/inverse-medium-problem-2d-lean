import Helmholtz.P1S4Tracking

/-! Lemma 4.4, C. Translation and dilation on the original
plane, with the full repeated-derivative scaling and the exact
gradient transformation. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Local

variable {a : Plane → ℝ} {L : ℝ}

def zoom (a : Plane → ℝ) (y : Plane) (L : ℝ) (x : Plane) := a (y+L • x)

theorem zoom_derivative (ha : Differentiable ℝ a) (y : Plane) (L : ℝ) (x : Plane) :
    fderiv ℝ (zoom a y L) x = L • fderiv ℝ a (y+L • x) := by
  let g := L • ContinuousLinearMap.id ℝ Plane
  have hg : HasFDerivAt (fun z => y + L • z) g x := g.hasFDerivAt.const_add y
  rw [show zoom a y L = a ∘ (fun z => y+L • z) from rfl,
    ((ha _).hasFDerivAt.comp x hg).fderiv]
  ext z
  simp [g]

theorem zoom_grad (ha : Differentiable ℝ a) (y : Plane) (L : ℝ) (x : Plane) :
    gradient (zoom a y L) x = L • gradient a (y+L • x) := by
  unfold gradient
  rw [zoom_derivative ha,map_smul]

theorem zoom_order (ha : ContDiff ℝ ∞ a) (y : Plane) (hL : 0 < L) (j : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ j (zoom a y L) x‖ ≤
      ‖iteratedFDeriv ℝ j a (y+L • x)‖ * L^j := by
  let g := L • ContinuousLinearMap.id ℝ Plane
  have hg : ‖g‖ = L := by
    rw [show g = L • ContinuousLinearMap.id ℝ Plane from rfl,norm_smul,
      ContinuousLinearMap.norm_id,Real.norm_of_nonneg hL.le,mul_one]
  have hd : ContDiff ℝ ∞ (fun z => a (y+z)) :=
    ha.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j ((fun z => a (y+z)) ∘ g) x‖ ≤ _
  rw [g.iteratedFDeriv_comp_right (i:=j) hd x (WithTop.coe_le_coe.mpr (show (j:ENat) ≤ ⊤ from le_top)),iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [hg,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

#print axioms zoom_derivative
#print axioms zoom_grad
#print axioms zoom_order
end Helmholtz.P1S4Local
end
