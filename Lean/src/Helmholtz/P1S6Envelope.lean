import Helmholtz.P1S6HalfTurn

/-! Section 6. From ordinary transverse envelopes on the segment to uniform Fourier window bounds. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def budget (ψ : ℝ → ℂ) (m : ℕ) := ∑ j ∈ Finset.range (m+1), size (jet ψ j)^2

theorem jet_support (ψ : ℝ → ℂ) (j : ℕ) : tsupport (jet ψ j) ⊆ tsupport ψ := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact tsupport_deriv_subset.trans ih

theorem budget_nonneg (ψ : ℝ → ℂ) (m : ℕ) : 0 ≤ budget ψ m :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem budget_le (ψ : ℝ → ℂ) {j m : ℕ} (hj : j ≤ m) : size (jet ψ j)^2 ≤ budget ψ m :=
  Finset.single_le_sum (f:=fun i => size (jet ψ i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

variable {w : ℝ × ℝ → ℂ} {ψ : ℝ → ℂ}

def SegmentBound (ψ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (E : ℝ → ℝ) :=
  Integrable (fun y => E y^2) ∧
    ∀ x ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ∀ y, ‖w (x+t,y)‖ ≤ E y

theorem Patch.window_bound (hw : Patch w) (hψ : Test ψ) (ξ : ℝ) (m : ℕ) {E : ℝ → ℝ}
    (h : SegmentBound ψ w E) :
    Window ξ ψ w m (budget ψ m * ∫ y, E y ^ 2) := by
  intro j hj t ht
  have htst := (hw.travel_patch t).row_test ξ (hψ.jet_test j)
  rw [mass,← integral_const_mul]
  refine integral_mono htst.sq_integrable (h.1.const_mul (budget ψ m)) (fun y => ?_)
  have hb := slice_bound ξ (hψ.jet_test j) (f:=fun x => travel t w (x,y))
    (fun x hx => h.2 x (jet_support ψ j hx) t ht y)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (budget_le ψ hj) (sq_nonneg _))

theorem Patch.half_turn_envelope {q ξ : ℝ} {E F : ℝ → ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hq : 0 ≤ q) (hξ : 2 ≤ ξ)
    (hp : SegmentBound ψ (helm q w) F) (hb : SegmentBound ψ w E) :
    (ξ^2)^N * mass (row ξ ψ (delta q w)) ≤
      75^N * budget ψ (2*N) *
      ((ξ^2)^N * ((64+2*π^2*q) * ∫ y, F y^2) + 4 * ∫ y, E y^2) := by
  have hh := hw.half_turn N hψ hq hξ
    (mul_nonneg (budget_nonneg _ _) (integral_nonneg (fun y => sq_nonneg (F y))))
    (mul_nonneg (budget_nonneg _ _) (integral_nonneg (fun y => sq_nonneg (E y))))
    ((hw.helm_test q).window_bound hψ ξ _ hp) (hw.window_bound hψ ξ _ hb)
  exact hh.trans_eq (by ring)

#print axioms jet_support
#print axioms budget_nonneg
#print axioms budget_le
#print axioms Patch.window_bound
#print axioms Patch.half_turn_envelope
end Helmholtz.Instability.P1Strip
