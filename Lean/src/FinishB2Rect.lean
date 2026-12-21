import FinishB3Every
import NextB3JetPoint

/-! Transfer from joint jets to the repeatedly differentiated
Cartesian sections used in the shell estimates. The source is fixed
only after obtaining one constant for every coefficient and pair. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Plane)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo.Ge (basis_norm)
open Defect.Shell
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem rect_at {n : ℕ} {C : ℝ} {F : Joint → ℝ} {U : Set Plane} {y : Plane}
    (ho : IsOpen U) (h : ∀ x ∈ U, AtCost n C F (y,x)) :
    Rect U n C (fun x => F (y,x)) := by
  induction n generalizing F with
  | zero => exact fun x hx => (h x hx).value
  | succ n ih =>
    refine ⟨fun x hx => ⟨(h x hx).value,?_⟩,?_⟩
    · have hs : ContDiffAt ℝ 1 F (y,x) := (h x hx).smooth.of_le (by simp)
      exact hs.comp x (contDiffAt_const.prodMk contDiffAt_id)
    intro j
    have hv : ‖((0:Plane),basisVec j)‖ ≤ 1 := by simp [Prod.norm_def,basis_norm]
    apply (ih (F:=direct (0,basisVec j) F) (fun x hx => (h x hx).direct hv)).congr ho
    intro x hx
    have hd := (h x hx).diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) y x)
    exact (congrArg (fun T : Plane →L[ℝ] ℝ => T (basisVec j)) hd.fderiv).symm

theorem rect_section {ι : Type} {n : ℕ} {F : ι → Joint → ℝ} {R : ℝ}
    (h : Jets n 0 (ball 0 R) F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ y : Plane, ∀ U : Set Plane, IsOpen U →
      (∀ x ∈ U, (y,x) ∈ ball (0:Joint) R) → ∀ f : Plane → ℝ,
        (∀ x ∈ U, f x = F i (y,x)) → Defect.Shell.Rect U n C f := by
  obtain ⟨C,hC,hb⟩ := h.all_bounds
  refine ⟨C,hC,?_⟩
  intro i y U ho hu f hf
  have hc (x : Plane) (hx : x ∈ U) : AtCost n C (F i) (y,x) :=
    ⟨h.regular i (y,x) (hu x hx),hb i (y,x) (hu x hx)⟩
  exact (rect_at ho hc).congr ho (fun x hx => (hf x hx).symm)

#print axioms rect_section
end Helmholtz.Simple.Upper.Uniform
end
