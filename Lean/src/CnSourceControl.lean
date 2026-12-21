import CnSourcePiece

/-!
Lemma 3.2, lines 635–636. A fixed finite constant controls the annular
source. Extract it before the medium, frequency, or weak solution are chosen.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


def middle : Field := fun x ↦ -lap χ x
def side (i : Fin 2) : Field := fun x ↦ -2*dx i χ x

def sourceCost := diskNorm 6 middle+diskNorm 6 (side 0)+diskNorm 6 (side 1)

theorem sourceCost_nn : 0 ≤ sourceCost :=
  add_nonneg (add_nonneg (disk_nonneg _ _) (disk_nonneg _ _)) (disk_nonneg _ _)

theorem middle_control : Multiplier middle := by
  constructor
  · have he : middle = -(dx 0 (dx 0 χ)+dx 1 (dx 1 χ)) := by
      funext x
      rw [middle,lap_dx χ_smooth]
      rfl
    rw [he]
    exact ((dx_smooth 0 (dx_smooth 0 χ_smooth)).continuous.add
      (dx_smooth 1 (dx_smooth 1 χ_smooth)).continuous).neg
  · intro x hx
    rw [middle,χ_lap (.inr (by linarith)),neg_zero]

theorem side_control (i : Fin 2) : Multiplier (side i) := by
  refine ⟨continuous_const.mul (dx_smooth i χ_smooth).continuous,?_⟩
  intro x hx
  rw [side,χ_dx _ (.inr (by linarith)),mul_zero]

theorem commutator_bound {u : Field} (hu : Continuous u) (D : FirstJet)
    {M : ℝ} (he : diskNorm 6 u+‖D 0‖+‖D 1‖ ≤ M) :
    Piece (commutator u D) (sourceCost*M) := by
  have h₀ := middle_control.central hu
  have h₁ := (side_control 0).control (D 0)
  have h₂ := (side_control 1).control (D 1)
  have hw : commutator u D =
      middle*u + (fun x ↦ side 0 x*D 0 x) + (fun x ↦ side 1 x*D 1 x) := by
    funext x
    simp only [commutator,middle,side,Pi.add_apply,Pi.mul_apply]
    ring
  rw [hw]
  apply ((h₀.add h₁).add h₂).weaken
  have hi := disk_nonneg 6 u
  have h0 := norm_nonneg (D 0)
  have h1 := norm_nonneg (D 1)
  rw [sourceCost,add_mul,add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) (disk_nonneg _ _))
    (mul_le_mul_of_nonneg_left (by linarith) (disk_nonneg _ _)))
    (mul_le_mul_of_nonneg_left (by linarith) (disk_nonneg _ _))

theorem realize_source {u : Field} {k M : ℝ} {n : Medium}
    (h : EntireSlice n k u M) :
    ∃ S : Field, Annular S ∧ Piece S (sourceCost*M) ∧
      rawForced k n (χ*u) S ∧ radiates (1/k) (χ*u) := by
  obtain ⟨hu,D,hd,he⟩ := h.1.first
  exact ⟨commutator u D,commutator_annular _ _,commutator_bound hu D he,
    commutator_equation h.2 hd,cutoff_radiates _ _⟩

#print axioms sourceCost_nn
#print axioms middle_control
#print axioms side_control
#print axioms commutator_bound
#print axioms realize_source

end Helmholtz.Direct.Comparison
end
