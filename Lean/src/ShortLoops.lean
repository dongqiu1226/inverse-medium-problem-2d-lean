import RobustEscape

/-!
Appendix A and Lemma 2.1. A loop is traversed with unit Hamilton
energy and physical metric speed 2. Its period is half the length.
Forcing is measured in the momentum equation. The lower bound on
the integral of the forcing is independent of the period of a small loop.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

structure Loop (m : Plane → ℝ) (R P : ℝ) (X p F : ℝ → Plane) : Prop where
  period : 0 < P
  closed : X P = X 0
  repeated : Function.Periodic F P
  bounded : ∀ t, ‖X t‖ ≤ R
  shell : ∀ t, ‖p t‖^2 = m (X t)
  dx : ∀ t, HasDerivAt X ((2/m (X t)) • p t) t
  dp : ∀ t, HasDerivAt p (force m (X t) + F t) t
  cont : Continuous F

variable {m : Plane → ℝ} {C R P : ℝ} {X p F : ℝ → Plane}

theorem Loop.position (g : Loop m R P X p F) : Continuous X :=
  continuous_iff_continuousAt.mpr fun t => (g.dx t).continuousAt

theorem Loop.momentum (g : Loop m R P X p F) : Continuous p :=
  continuous_iff_continuousAt.mpr fun t => (g.dp t).continuousAt

theorem Loop.force_continuous (g : Loop m R P X p F) (hm : Coefficient m C) :
    Continuous (fun t => force m (X t)) :=
  (hm.field_cont.comp (g.position.prodMk g.momentum)).snd

theorem force_bound (hm : Coefficient m C) (x : Plane) : ‖force m x‖ ≤ C^2 := by
  have hf := force_inner m x (force m x)
  rw [real_inner_self_eq_norm_sq] at hf
  have he := (fderiv ℝ m x).le_opNorm (force m x)
  rw [Real.norm_eq_abs] at he
  have hv := (le_abs_self _).trans
    (he.trans (mul_le_mul_of_nonneg_right (hm.grad x) (norm_nonneg _)))
  have hp := hm.pos x
  have hc := hm.cp
  have hl : ‖force m x‖^2 ≤ C*(C*‖force m x‖) := by
    rw [hf]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hm.inv x) (by positivity))
  rcases (norm_nonneg (force m x)).eq_or_lt with h | h
  · rw [← h]
    exact sq_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith only [hl]) h

theorem momentum_bounds (hm : Coefficient m C) (g : Loop m R P X p F) (t : ℝ) :
    1/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C+1 := by
  have hc := hm.cp
  have h₁ := hm.one
  have hp := hm.pos (X t)
  have he := (div_le_iff₀ hp).mp (hm.inv (X t))
  have hs : 1/C ≤ ‖p t‖^2 := by
    rw [g.shell, div_le_iff₀ hc, mul_comm]
    exact he
  have h₂ : 1/C ≤ (1:ℝ) := (div_le_iff₀ hc).mpr (by linarith)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (show (1/C)^2 ≤ 1/C by nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/C)]).trans hs
  · have hu := (g.shell t).le.trans (hm.upper _)
    nlinarith [norm_nonneg (p t)]

theorem Loop.momentum_shift (g : Loop m R P X p F) (hm : Coefficient m C)
    {t : ℝ} (ht : t ∈ Icc 0 P) :
    ‖p t - p 0‖ ≤ C^2*P + ∫ s in (0:ℝ)..P, ‖F s‖ := by
  let q := fun s => force m (X s) + F s
  have hq : Continuous q := (g.force_continuous hm).add g.cont
  have h₁ : (∫ s in (0:ℝ)..t, q s) = p t - p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => g.dp s) (hq.intervalIntegrable _ _)
  rw [← h₁, intervalIntegral.integral_of_le ht.1]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← intervalIntegral.integral_of_le ht.1]
  have hi : IntervalIntegrable (fun s => C^2+‖F s‖) volume 0 t :=
    (continuous_const.add g.cont.norm).intervalIntegrable _ _
  calc
    _ ≤ ∫ s in (0:ℝ)..t, C^2 + ‖F s‖ := by
      refine intervalIntegral.integral_mono_on ht.1 (hq.norm.intervalIntegrable _ _) hi ?_
      intro s _
      exact (norm_add_le _ _).trans (add_le_add (force_bound hm _) le_rfl)
    _ = C^2*t + ∫ s in (0:ℝ)..t, ‖F s‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (g.cont.norm.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (g.cont.norm.intervalIntegrable (0:ℝ) t) (g.cont.norm.intervalIntegrable t P)]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg_of_forall ht.2 (fun _ => norm_nonneg _))

theorem Loop.no_half_space (g : Loop m R P X p F) (hm : Coefficient m C) :
    ∃ t ∈ Icc 0 P, inner ℝ (p 0) (p t) ≤ 0 := by
  by_contra! h
  let v := fun t => inner ℝ (p 0) (X t)
  have hv (t : ℝ) : HasDerivAt v ((2/m (X t)) * inner ℝ (p 0) (p t)) t := by
    have h' := (innerSL ℝ (p 0)).hasFDerivAt.comp_hasDerivAt t (g.dx t)
    rw [map_smul,smul_eq_mul] at h'
    exact h'
  have hs : StrictMonoOn v (Icc 0 P) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (hv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hv t).deriv]
      exact mul_pos (div_pos (by norm_num) (hm.pos _)) (h t (interior_subset ht))
  have he := hs (left_mem_Icc.mpr g.period.le) (right_mem_Icc.mpr g.period.le) g.period
  simp only [v,g.closed,lt_self_iff_false] at he

def shortTime (C : ℝ) := (1/C/2) / C^2

theorem shortTime_pos (hc : 0 < C) : 0 < shortTime C := by
  unfold shortTime
  positivity

/-- C. A periodic position forces the momentum to leave the open
half-space about its initial direction. A uniformly bounded metric
force cannot do this during a sufficiently short period. -/
theorem short_force (hm : Coefficient m C) (g : Loop m R P X p F)
    (hP : P ≤ shortTime C) :
    1/C/2 ≤ ∫ t in (0:ℝ)..P, ‖F t‖ := by
  have hc := hm.cp
  obtain ⟨t,ht,hu⟩ := g.no_half_space hm
  have hp := (momentum_bounds hm g 0).1
  have hv : 0 < ‖p 0‖ := lt_of_lt_of_le (by positivity) hp
  have hd : ‖p 0‖ ≤ ‖p t - p 0‖ := by
    have hi := real_inner_le_norm (p 0) (p 0-p t)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev] at hi
    exact le_of_mul_le_mul_left (by nlinarith only [hi, hu]) hv
  have hs := g.momentum_shift hm ht
  have hb := (le_div_iff₀ (by positivity : 0 < C^2)).mp hP
  linarith

#print axioms Loop.position
#print axioms Loop.momentum
#print axioms Loop.force_continuous
#print axioms force_bound
#print axioms momentum_bounds
#print axioms Loop.momentum_shift
#print axioms Loop.no_half_space
#print axioms shortTime_pos
#print axioms short_force

end Helmholtz.Concentration.Shortening
end
