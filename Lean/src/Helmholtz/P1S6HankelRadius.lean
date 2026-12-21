import Helmholtz.P1S6EmissionDisk

/-! Lemma 6.3, lines 2513–2555. Class C. Extend the radial coordinate smoothly across the origin and freeze it at infinity. The extension agrees with the Euclidean norm on the whole separated region. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Complex Metric
namespace Helmholtz.Instability.P1Flow.Hankel

open Model Emission

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cap6 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0:E) :=
  ⟨5,6,by norm_num,by norm_num⟩

def offset (v : E) := cap6 E v * ((‖v‖-1)*(1-cutoff ‖v‖))
def radius (v : E) := 1 + offset v

theorem offset_smooth : ContDiff ℝ ∞ (offset (E:=E)) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst v
    have he : offset =ᶠ[𝓝 (0:E)] (fun _ => (0:ℝ)) := by
      have h₀ : ‖(0:E)‖ < 1/16 := by norm_num
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₀)] with v hv
      rw [offset,cutoff_one (by rw [abs_norm];exact le_of_lt hv),sub_self,mul_zero,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  have h : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) v := contDiffAt_norm ℝ hv
  exact (cap6 E).contDiffAt.mul ((h.sub contDiffAt_const).mul
    (contDiffAt_const.sub (cutoff.contDiff.contDiffAt.comp v h)))

theorem radius_positive (v : E) : 1/32 < radius v := by
  rw [radius,offset]
  rcases le_or_gt ‖v‖ (1/16) with h|h
  · rw [cutoff_one (by rw [abs_norm];exact h)]
    norm_num
  have ha := (cap6 E).nonneg' v
  have hb := ((cap6 E).le_one (x:=v))
  have hc := cutoff.nonneg' ‖v‖
  have hd := cutoff.le_one (x:=‖v‖)
  have he : 0 ≤ cap6 E v * (1-cutoff ‖v‖) := mul_nonneg ha (sub_nonneg.mpr hd)
  have hh : cap6 E v * (1-cutoff ‖v‖) ≤ 1 :=
    mul_le_one₀ hb (sub_nonneg.mpr hd) (by linarith)
  nlinarith [mul_nonneg he (sub_nonneg.mpr h.le)]

theorem radius_far {v : E} (ha : 1/2 ≤ ‖v‖) (hb : ‖v‖ ≤ 5) : radius v = ‖v‖ := by
  have h : cap6 E v = 1 := (cap6 E).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall,cap6] using hb)
  rw [radius,offset,h,cutoff_zero (by rw [abs_norm];linarith)]
  ring

variable [FiniteDimensional ℝ E]

theorem radius_uniform : Uniform (fun _ => radius (E:=E)) := by
  have hc : HasCompactSupport (offset (E:=E)) := by
    refine (cap6 E).hasCompactSupport.mono ?_
    intro v hv hz
    exact hv (mul_eq_zero_of_left hz _)
  have hu : Uniform (fun _ (_ : E) => (1:ℝ)) := by
    refine ⟨fun _ => contDiff_const,fun n => ⟨1,fun _ x => ?_⟩⟩
    cases n with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ n => simp [iteratedFDeriv_succ_const]
  exact BoundedJets.add hu (fixed offset_smooth hc)

#print axioms offset_smooth
#print axioms radius_positive
#print axioms radius_far
#print axioms radius_uniform
end Helmholtz.Instability.P1Flow.Hankel

