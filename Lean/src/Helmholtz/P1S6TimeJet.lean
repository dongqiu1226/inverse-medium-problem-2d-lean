import Helmholtz.P1S6Differentiation

/-! Lemma 6.3, lines 2540–2559. Class C. Finite-time integration preserves smoothness and all parameter bounds. -/
noncomputable section
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℝ → E → F} {T : ℝ}

theorem df_time (hu : ContDiff ℝ ∞ (Function.uncurry u)) (T : ℝ) :
    fderiv ℝ (timeIntegral T u) = timeIntegral T (fun s => fderiv ℝ (u s)) :=
  funext fun x => (time_differential hu x T).fderiv

theorem smooth_time (hu : ContDiff ℝ ∞ (Function.uncurry u)) (T : ℝ) :
    ContDiff ℝ ∞ (timeIntegral T u) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun x => (time_differential hu x T).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,df_time hu]
    exact ⟨fun x => (time_differential hu x T).differentiableAt,by simp,ih (space_smooth hu)⟩

theorem bound_time (hu : ContDiff ℝ ∞ (Function.uncurry u)) {n : ℕ} {x : E} {C : ℝ}
    (hT : 0 ≤ T) (h : ∀ t ∈ Icc 0 T, ‖iteratedFDeriv ℝ n (u t) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (timeIntegral T u) x‖ ≤ C*T := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    unfold timeIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq ?_
    · intro t ht
      exact h t (by simpa only [uIcc_of_le hT] using uIoc_subset_uIcc ht)
    · rw [sub_zero,abs_of_nonneg hT]
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,df_time hu]
    exact ih (space_smooth hu) (fun t ht => (norm_iteratedFDeriv_fderiv).trans_le (h t ht))

#print axioms df_time
#print axioms smooth_time
#print axioms bound_time
end Helmholtz.Instability.P1Flow

