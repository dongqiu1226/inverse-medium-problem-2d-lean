import Helmholtz.P1S6Iteration

/-! Section 6. One-sided quantitative half-turn estimate at every positive momentum ξ ≥ 2. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def Window (ξ : ℝ) (ψ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (N : ℕ) (M : ℝ) :=
  ∀ j ≤ N, ∀ t ∈ Icc (0:ℝ) π, mass (row ξ (jet ψ j) (travel t w)) ≤ M

theorem Patch.half_turn {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B M : ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hq : 0 ≤ q) (hξ : 2 ≤ ξ)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hp : Window ξ ψ (helm q w) (2*N) B) (hb : Window ξ ψ w (2*N) M) :
    (ξ^2)^N * mass (row ξ ψ (delta q w)) ≤
      75^N * ((ξ^2)^N * ((64+2*π^2*q)*B) + 4*M) := by
  have hh := window_iteration N (ξ^2) 66 8 ((64+2*π^2*q)*B) (4*M)
    (by nlinarith) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (fun j => mass (row ξ (jet ψ j) (delta q w)))
    (fun j hj => hw.delta_mass q ξ (hψ.jet_test j) (hb j hj))
    (fun j hj => hw.half_step (hψ.jet_test j) hq hξ hB (hp j (by omega)))
  norm_num only [jet,show (1:ℝ)+66+8=75 by norm_num] at hh
  exact hh

#print axioms Patch.half_turn
end Helmholtz.Instability.P1Strip
