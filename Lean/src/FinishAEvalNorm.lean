import FinishAEvaluation

/-! The uniform scalar bound on a closed ball first controls
differences in operator norm. The same argument applied to the
derivative controls the remainder. The radius may depend on the
centre and no global bounds for the top jet are needed. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
local instance realSourceEvalNorm (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] probeGroup probeSpace
variable {A : H →L[ℂ] State} {n : ℕ}

theorem sample_continuous (s : Scalar A n) (i : ℕ) (hi : i < n) :
    Continuous (sample s i hi.le) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨d,C,hd,hC,h⟩ := s.interior x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min d (ε/(1+C)),by positivity,?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have hh : C*dist y x < ε := by
    have := (lt_div_iff₀ (show 0 < 1+C by positivity)).mp hy₂
    nlinarith [show 0 ≤ dist y x from dist_nonneg]
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hh
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [dist_eq_norm,mul_right_comm]
  exact (convex_closedBall x d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=fun z => sample s i hi.le z u)
    (f':=fun z => link i (sample s (i+1) hi z u))
    (fun z _ => (scalar_diff s i hi u z).hasFDerivWithinAt)
    (fun z hz => by rw [LinearIsometryEquiv.norm_map]; exact h z hz _ hi u)
    (mem_closedBall_self hd.le) (mem_closedBall.mpr hy₁.le)

private theorem isometry_sub_norm {E F : Type} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F] (L : E ≃ₗᵢ[ℝ] F) (u v : E) :
    ‖L u - L v‖ = ‖u - v‖ := by
  rw [← map_sub,LinearIsometryEquiv.norm_map]

theorem sample_diff (s : Scalar A n) (i : ℕ) (hi : i+1 < n) (x : Plane) :
    HasFDerivAt (sample s i (by omega)) (join H i (sample s (i+1) hi.le x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp
    ((sample_continuous s (i+1) hi).continuousAt (x:=x)) ε hε
  filter_upwards [ball_mem_nhds x hd] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hM (z : Plane) (hz : z ∈ ball x d) :
      ‖link i (sample s (i+1) hi.le z u) - link i (sample s (i+1) hi.le x u)‖ ≤ ε*‖u‖ := by
    refine (isometry_sub_norm (link i) (sample s (i+1) hi.le z u) (sample s (i+1) hi.le x u)).trans_le ?_
    have hr := h (x:=z) (mem_ball.mp hz)
    rw [dist_eq_norm] at hr
    exact ((sample s (i+1) hi.le z - sample s (i+1) hi.le x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))
  rw [mul_right_comm ε]
  exact (convex_ball x d).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f:=fun z => sample s i (by omega) z u)
    (f':=fun z => link i (sample s (i+1) hi.le z u))
    (fun z _ => (scalar_diff s i (by omega) u z).hasFDerivWithinAt)
    hM (mem_ball_self hd) hy

theorem sample_smooth (s : Scalar A n) (j i : ℕ) (hi : i+j < n) :
    ContDiff ℝ j (sample s i (by omega)) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact sample_continuous s _ hi
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,(join H i).contDiff.comp (ih (i+1) (by omega)),sample_diff s i (by omega)⟩

theorem sample_norm (s : Scalar A n) (j i : ℕ) (hi : i+j < n) (x : Plane)
    {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ f, ‖iteratedFDeriv ℝ (i+j) (s.value f) x‖ ≤ C*‖f‖) :
    ‖iteratedFDeriv ℝ j (sample s i (by omega)) x‖ ≤ C := by
  induction j generalizing i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ hc hh
  | succ j ih =>
    have h₀ : i+1 < n := by omega
    have he : fderiv ℝ (sample s i (by omega)) = join H i ∘ sample s (i+1) h₀.le :=
      funext fun y => (sample_diff s i h₀ y).fderiv
    have hs := sample_smooth s j (i+1) (by omega)
    rw [← norm_iteratedFDeriv_fderiv,he]
    rw [show i+j.succ=i+1+j by omega] at hh
    exact ((join H i).norm_iteratedFDeriv_comp_left (hs.contDiffAt (x:=x)) (n:=j) le_rfl).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (join_norm (H:=H) i)).trans
        (ih (i+1) (by omega) hh))

#print axioms sample_norm
end Helmholtz.Main.Evaluation
end
