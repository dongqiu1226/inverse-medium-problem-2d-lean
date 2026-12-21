import CnStableExit

/-!
Appendix A, equations (bend) and (Kcurve). Length decreases and the lifespan is controlled by a first-derivative neighborhood of the limiting metric. Individual second-derivative bounds enter differentiability identities only.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

variable {m : Fn} {R C D t : ℝ} {P : ℝ → ℝ} {X p : Family} {F V U : ℝ → Plane}

theorem dissipation (a : Motion m R P X p t F V U) (hm : Bounds m C)
    (hc₀ : Coefficient m D)
    {d : ℝ} (hd : 0 < d) (hg : d ≤ ∫ s in (0:ℝ)..P t, ‖F s‖) :
    d^2 ≤ -4*C*P t*deriv P t := by
  have hp := a.loop.period
  have hc : Continuous (fun s ↦ bend m (X t s) (F s)) :=
    (a.loop.cont.norm.pow 2).div
      (continuous_const.mul (hc₀.diff.continuous.comp a.loop.position))
      (fun s ↦ mul_ne_zero (by norm_num) (hm.pos _).ne')
  have hf := a.loop.cont.norm
  have he : (∫ s in (0:ℝ)..P t, ‖F s‖^2) ≤
      ∫ s in (0:ℝ)..P t, 4*C*bend m (X t s) (F s) := by
    refine intervalIntegral.integral_mono_on hp.le ((hf.pow 2).intervalIntegrable _ _)
      ((hc.intervalIntegrable _ _).const_mul _) ?_
    intro s _
    have hq := hm.pos (X t s)
    rw [bend, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hm.upper (X t s)) (sq_nonneg ‖F s‖)]
  rw [intervalIntegral.integral_const_mul] at he
  rw [a.first_variation hc₀]
  have hj := (pow_le_pow_left₀ hd.le hg 2).trans (period_cauchy hf hp)
  linarith [mul_le_mul_of_nonneg_left he hp.le]

theorem uniform_decay {D : ℝ} {m : Plane → ℝ} {R C T d : ℝ}
    {P : ℝ → ℝ} {X p : Family} (hm : Bounds m C)
    (hc₀ : Coefficient m D)
    (hg : Loss m R d) (hd : 0 < d) (hT : 0 ≤ T) (hs : SmoothOn m R T P X p) :
    2*C*(P T)^2 + d^2*T ≤ 2*C*(P 0)^2 := by
  let A := fun t ↦ 2*C*(P t)^2 + d^2*t
  have hA : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul (hs.1.pow 2)).add (continuousOn_const.mul continuousOn_id)
  have ha (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt A (4*C*P t*deriv P t + d^2) t := by
    rw [interior_Icc] at ht
    obtain ⟨F,V,U,h₀⟩ := hs.2 t ht
    convert ((h₀.dpTime.hasDerivAt.pow 2).const_mul (2*C)).add
      ((hasDerivAt_id' t).const_mul (d^2)) using 1 <;> try rfl
    all_goals simp [A] <;> ring
  have hanti : AntitoneOn A (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hA
    · exact fun t ht ↦ (ha t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(ha t ht).deriv]
      rw [interior_Icc] at ht
      obtain ⟨F,V,U,h₀⟩ := hs.2 t ht
      linarith [dissipation h₀ hm hc₀ hd (hg _ _ _ _ h₀.loop)]
  simpa only [A,mul_zero,add_zero] using
    hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

def duration (C R d : ℝ) := 2*C*(π*R)^2/d^2

theorem regular_length {d E : ℝ} {A : Domains} {z : Plane}
    (h : ShrinkingCircle m R A z E P X p) (hm : Bounds m C) (hc : Coefficient m D)
    (hf : flatOutside m R) (hR : 0 < R) (hg : Loss m R d) (hd : 0 < d)
    (ht : t ∈ Ioo 0 E) : t ≤ duration C R d ∧ 0 < P t ∧ P t ≤ π*R := by
  have hC := hm.cp
  have hi : SmoothOn m R t P X p := by
    refine ⟨h.length.mono ?_,?_⟩
    · exact fun s hs ↦ ⟨hs.1,hs.2.trans_lt ht.2⟩
    exact fun s hs ↦ h.motion s ⟨hs.1,hs.2.trans ht.2⟩
  have he := uniform_decay hm hc hg hd ht.1.le hi
  rw [h.period0,length_initial hc hf hR] at he
  obtain ⟨_,_,_,ha⟩ := h.motion _ ht
  refine ⟨?_,ha.loop.period,?_⟩
  · unfold duration
    rw [le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ 2*C*(P t)^2 by positivity]
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*C)
    linarith [mul_nonneg (sq_nonneg d) ht.1.le]

#print axioms dissipation
#print axioms uniform_decay
#print axioms regular_length

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
