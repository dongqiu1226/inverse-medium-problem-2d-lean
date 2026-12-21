import Helmholtz.P1S5Coordinates

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Uniform estimates from polar coordinates. Only the interior positive
radii require a two-jet, with no smoothness hypothesis on the diagonal.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

structure Profile (B R : ℝ) (F : Polar → ℝ) : Prop where
  bound : ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ R → radius p ≤ R → Bounded B F (coords p)
  away : ∀ p : Joint, R < ‖p.1‖ ∨ R < radius p → kernel F p = 0

structure Estimates (C : ℝ) (A : Joint → ℝ) : Prop where
  size : ∀ p, |A p| ≤ C * radius p
  jets : ∀ p : Joint, p.1 ≠ p.2 → ContDiffAt ℝ 2 A p ∧
    ‖fderiv ℝ A p‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ A) p‖ ≤ C / radius p

variable {B R C : ℝ} {F : Polar → ℝ} {p : Joint}

theorem radius_cont : Continuous radius := by
  unfold radius
  fun_prop

theorem kernel_diag (hp : p.1 = p.2) : kernel F p = 0 := by
  simp [kernel,radius,hp]

theorem Profile.outside (hf : Profile B R F) (h : R < ‖p.1‖ ∨ R < radius p) :
    kernel F =ᶠ[𝓝 p] fun _ => 0 := by
  rcases h with h|h
  · filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
    exact hf.away q (.inl hq)
  filter_upwards [radius_cont.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact hf.away q (.inr hq)

theorem Profile.size (hf : Profile B R F) (p : Joint) :
    |kernel F p| ≤ |B| * radius p := by
  have h : 0 ≤ radius p := norm_nonneg _
  by_cases he : p.1 = p.2
  · rw [kernel_diag he,abs_zero]; positivity
  by_cases hp : R < ‖p.1‖ ∨ R < radius p
  · rw [hf.away p hp,abs_zero]; positivity
  push Not at hp
  have hb := (hf.bound p he hp.1 hp.2).value
  rw [kernel,abs_mul,abs_of_nonneg h,mul_comm]
  rw [Real.norm_eq_abs] at hb
  exact mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) h

theorem profile_estimates (B R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F, Profile B R F → Estimates C (kernel F) := by
  obtain ⟨M,hm,hu⟩ := normalized_bound B R
  let C := |B|+2*M
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,fun F hf => ⟨fun p => (hf.size p).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith) (norm_nonneg _)),?_⟩⟩
  intro p hp
  have hr := radius_pos hp
  by_cases h : R < ‖p.1‖ ∨ R < radius p
  · have he := hf.outside h
    refine ⟨(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he,?_,?_⟩
    · rw [he.fderiv_eq,fderiv_const_apply,norm_zero]; exact hc
    rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq]
    simp only [fderiv_fun_const,fderiv_zero,Pi.zero_apply]
    have hzero := @norm_zero (Joint →L[ℝ] Joint →L[ℝ] ℝ) inferInstance
    exact hzero.le.trans (div_nonneg hc hr.le)
  push Not at h
  have hZ := hu _ F (coords_mem hp h.1 h.2) (hf.bound p hp h.1 h.2)
  obtain ⟨hd,hf',hg⟩ := zoom_jets hr hZ (kernel_zoom hp F)
  exact ⟨hd,hf'.trans (by unfold C; linarith [abs_nonneg B]),
    hg.trans (div_le_div_of_nonneg_right (by unfold C; linarith [abs_nonneg B]) hr.le)⟩

#print axioms radius_cont
#print axioms kernel_diag
#print axioms Profile.outside
#print axioms Profile.size
#print axioms profile_estimates
end Helmholtz.P1S5Polar
end
