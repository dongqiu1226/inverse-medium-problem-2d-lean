import Helmholtz.Interfaces
import Helmholtz.P1Tube

/-! Lemma 4.2, lines 864–884, C. Localized one-step estimates on the
physical L² space, with terminal localization modulo a residual and
uniformity over the lengths of all subintervals. -/
noncomputable section
open Set Helmholtz.Interfaces Helmholtz.P1Tube
namespace Helmholtz.P1S4TubeOps

def order (M : ℝ) := ⌈80*M⌉₊

theorem choice (M : ℝ) : 2*M ≤ (1-39/40 : ℝ) * (order M : ℝ) := by
  unfold order
  linarith only [Nat.le_ceil (80*M)]

theorem larger {C τ T : ℝ} (hc : 0 < C) (ht : 0 ≤ τ) (hle : τ ≤ T) (i : ℕ) :
    P1Tube.cost C τ i ≤ P1Tube.cost C T i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hk := cost_pos hc (ht.trans hle) i
    simp only [P1Tube.cost]
    exact add_le_add le_rfl (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left ih hc.le) le_rfl)
      hle ht (by positivity))

def energy (Z : ℕ → ℝ → Op) (u : State) (i : ℕ) (s : ℝ) := ‖Z i s u‖^2

structure Tube (D : Op) (h τ C M : ℝ) where
  Z : ℕ → ℝ → Op
  R : Op
  cutoff : ‖R‖ ≤ C
  endError : ‖D - R * Z (order M) τ‖ ≤ C*h^M
  initial : ∀ u : State, ‖u‖ = 1 → ∀ i < order M,
    energy Z u (i+1) 0 ≤ C * (h ^ (1-39/40:ℝ))^(order M)
  outer : ∀ u : State, ‖u‖ = 1 → ∀ t ∈ Icc 0 τ, energy Z u 0 t ≤ C
  continuous : ∀ u : State, ‖u‖ = 1 → ∀ i < order M,
    ContinuousOn (energy Z u (i+1)) (Icc 0 τ)
  diff : ∀ u : State, ‖u‖ = 1 → ∀ i < order M,
    DifferentiableOn ℝ (energy Z u (i+1)) (Ioo 0 τ)
  derivative : ∀ u : State, ‖u‖ = 1 → ∀ i < order M, ∀ t ∈ Ioo 0 τ,
    deriv (energy Z u (i+1)) t ≤ C * h ^ (1-39/40:ℝ) * energy Z u i t +
      C * (h ^ (1-39/40:ℝ))^(order M)

def loss (C T M : ℝ) := C * (1 + Real.sqrt (P1Tube.cost C T (order M)))

theorem loss_pos {C : ℝ} (hc : 0 < C) (T M : ℝ) : 0 < loss C T M := by
  unfold loss
  positivity

theorem step {h τ C M T : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hc : 0 < C) (ht : 0 ≤ τ) (hle : τ ≤ T) (D : Op) (z : Tube D h τ C M) :
    ‖D‖ ≤ loss C T M * h^M := by
  have hn : ‖z.Z (order M) τ‖ ≤ Real.sqrt (P1Tube.cost C T (order M)) * h^M := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    have hv := tube_norm hc ht hh h1 (by norm_num : (39/40:ℝ) < 1)
      (choice M) (energy z.Z u) (z.initial u hu) (z.outer u hu)
      (z.continuous u hu) (z.diff u hu) (z.derivative u hu)
      (A:=‖z.Z (order M) τ u‖) le_rfl
    exact hv.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (larger hc ht hle _))
      (by positivity))
  have hp := (norm_mul_le z.R (z.Z (order M) τ)).trans
    (mul_le_mul z.cutoff hn (norm_nonneg _) hc.le)
  have H := (norm_add_le _ _).trans (add_le_add z.endError hp)
  rw [sub_add_cancel] at H
  exact H.trans_eq (by unfold loss; ring)

#print axioms choice
#print axioms larger
#print axioms loss_pos
#print axioms step
end Helmholtz.P1S4TubeOps
end
