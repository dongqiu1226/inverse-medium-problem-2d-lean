import Helmholtz.OpticalComparison
import Helmholtz.P1Observation

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
Lengths of each outside piece are evaluated along one and the same
curve. The admissibility of the glued competitor and the two crossing
points are separate geometric inputs.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Data Helmholtz.Simple.OpticalComparison MeasureTheory Set
open scoped NNReal
set_option maxHeartbeats 900000

structure Arc (B : ℝ) where
  γ : ℝ → Plane
  smooth : ContDiff ℝ 1 γ
  outside : ∀ t ∈ Icc (0:ℝ) 1, 1/6 ≤ ‖γ t‖
  bound : (∫ t in (0:ℝ)..1, ‖deriv γ t‖) ≤ B

def Arc.cost {B : ℝ} (a : Arc B) (n : Medium) := length (speed n) a.γ

theorem arc_gap {B η : ℝ} {u v : Medium} (a : Arc B) (hη : 0 ≤ η)
    (he : ∀ z : Plane, 1/6 ≤ ‖z‖ → |Real.sqrt (u.n z) - Real.sqrt (v.n z)| ≤ η) :
    |a.cost u - a.cost v| ≤ η * B := by
  have hd := (contDiff_one_iff_deriv.mp a.smooth).2.norm
  have hc (n : Medium) : Continuous (fun t => speed n (a.γ t) * ‖deriv a.γ t‖) :=
    (n.cont.sqrt.comp a.smooth.continuous).mul hd
  unfold Arc.cost length
  rw [← intervalIntegral.integral_sub ((hc u).intervalIntegrable _ _)
    ((hc v).intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.bound hη)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((hc u).sub (hc v)).abs.intervalIntegrable _ _)
    ((continuous_const.mul hd).intervalIntegrable _ _) ?_
  intro t ht
  simp only [← sub_mul,abs_mul,abs_norm]
  exact mul_le_mul_of_nonneg_right (he _ (a.outside t ht)) (norm_nonneg _)

/-- One direction of the geometric construction. The τ metric is the
competitor and the σ metric supplies the minimizing path. -/
def Decomposition {N : ℕ} {L : ℝ≥0} (A : Charts N L) (u v : Medium)
    (τ σ d e : Pair → ℝ) (B : ℝ) :=
  ∀ x, (∃ a : Arc B, σ x = a.cost v ∧ τ x ≤ a.cost u) ∨
    ∃ i, ∃ z ∈ A.domain i, A.extend i z = x ∧ ∃ a b : Arc B,
      σ x = a.cost v + e z + b.cost v ∧
      τ x ≤ a.cost u + d z + b.cost u

theorem decomp_transfer {N : ℕ} {L : ℝ≥0} {A : Charts N L} {u v : Medium}
    {τ σ d e : Pair → ℝ} {B η r : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (he : ∀ z : Plane, 1/6 ≤ ‖z‖ → |Real.sqrt (u.n z) - Real.sqrt (v.n z)| ≤ η)
    (hr : 2*η*B ≤ r) (hc : Decomposition A u v τ σ d e B) :
    Replacement A τ σ d e r := by
  intro x
  rcases hc x with ⟨a,ha,h⟩|⟨i,z,hz,hx,a,b,ha,h⟩
  · left
    linarith only [ha,h,(abs_le.mp (arc_gap a hη he)).2,hr,mul_nonneg hη hB]
  right
  refine ⟨i,z,hz,hx,?_⟩
  linarith only [ha,h,(abs_le.mp (arc_gap a hη he)).2,(abs_le.mp (arc_gap b hη he)).2,hr]

#print axioms arc_gap
#print axioms decomp_transfer
end Helmholtz.P1ChordArea
end
