import CnFlowStability

/-!
Appendix A, lines 2705–2724. The momentum estimate uses only a common first-jet bound. A possibly very large individual Lipschitz constant is used to justify continuity, never inside the estimates.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

variable {m : Fn} {C D R P t : ℝ} {X p F : ℝ → Plane}

theorem momentum_control (hm : Bounds m C) (g : Loop m R P X p F) (t : ℝ) :
    1/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C+1 := by
  have hc := hm.cp
  have h₁ := hm.one
  have hp := hm.pos (X t)
  have he := (div_le_iff₀ hp).mp (hm.inv (X t))
  have hs : 1/C ≤ ‖p t‖^2 := by
    rw [g.shell,div_le_iff₀ hc,mul_comm]
    exact he
  have h₂ : 1/C ≤ (1:ℝ) := (div_le_iff₀ hc).mpr (by linarith)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (show (1/C)^2 ≤ 1/C by nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/C)]).trans hs
  · have hu := (g.shell t).le.trans (hm.upper _)
    nlinarith [norm_nonneg (p t)]

theorem momentum_shift (g : Loop m R P X p F) (hm : Bounds m C)
    (hd : Coefficient m D)
    {t : ℝ} (ht : t ∈ Icc 0 P) :
    ‖p t - p 0‖ ≤ C^2*P + ∫ s in (0:ℝ)..P, ‖F s‖ := by
  let q := fun s ↦ force m (X s) + F s
  have hq : Continuous q := (g.force_continuous hd).add g.cont
  have h₁ : (∫ s in (0:ℝ)..t, q s) = p t - p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ g.dp s) (hq.intervalIntegrable _ _)
  rw [← h₁, intervalIntegral.integral_of_le ht.1]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← intervalIntegral.integral_of_le ht.1]
  have hi : IntervalIntegrable (fun s ↦ C^2+‖F s‖) volume 0 t :=
    (continuous_const.add g.cont.norm).intervalIntegrable _ _
  calc
    _ ≤ ∫ s in (0:ℝ)..t, C^2 + ‖F s‖ := by
      refine intervalIntegral.integral_mono_on ht.1 (hq.norm.intervalIntegrable _ _) hi ?_
      intro s _
      exact (norm_add_le _ _).trans (add_le_add (hm.force_bound _) le_rfl)
    _ = C^2*t + ∫ s in (0:ℝ)..t, ‖F s‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (g.cont.norm.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (g.cont.norm.intervalIntegrable (0:ℝ) t) (g.cont.norm.intervalIntegrable t P)]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg_of_forall ht.2 (fun _ ↦ norm_nonneg _))

theorem positive_period (hm : Bounds m C) (hd : Coefficient m D) (g : Loop m R P X p F)
    (hf : (∫ t in (0:ℝ)..P, ‖F t‖) < 1/C/2) : shortTime C < P := by
  by_contra! hh
  have hc := hm.cp
  obtain ⟨t,ht,hu⟩ := g.no_half_space hd
  have hp := (momentum_control hm g 0).1
  have hv : 0 < ‖p 0‖ := lt_of_lt_of_le (by positivity) hp
  have he : ‖p 0‖ ≤ ‖p t-p 0‖ := by
    have hi := real_inner_le_norm (p 0) (p 0-p t)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_rev] at hi
    exact le_of_mul_le_mul_left (by nlinarith only [hi,hu]) hv
  have hs := momentum_shift g hm hd ht
  have hb := (le_div_iff₀ (by positivity : 0 < C^2)).mp hh
  linarith

theorem negative_integral (g : Loop m R P X p F) (n : ℕ) :
    (∫ s in -((n:ℝ)*P)..0, ‖F s‖) = (n:ℝ) * ∫ s in (0:ℝ)..P, ‖F s‖ := by
  have hp (s : ℝ) : F (s+(n:ℝ)*P) = F s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,g.repeated _,ih]
  rw [← repeat_integral g n]
  simpa only [hp,neg_add_cancel,zero_add] using
    (intervalIntegral.integral_comp_add_right (fun s ↦ ‖F s‖) ((n:ℝ)*P)
      (a := -((n:ℝ)*P)) (b := (0:ℝ)))

theorem primitive_cost (g : Loop m R P X p F) {n : ℕ} (ht : |t| ≤ (n:ℝ)*P) :
    ‖prim F t‖ ≤ (n:ℝ) * ∫ s in (0:ℝ)..P, ‖F s‖ := by
  unfold prim
  rcases le_total 0 t with h|h
  · apply le_trans _ (repeated_cost g ((le_abs_self _).trans ht))
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    exact norm_integral_le_integral_norm _
  · rw [intervalIntegral.integral_symm,norm_neg,← negative_integral g n]
    have he : -((n:ℝ)*P) ≤ t := (abs_le.mp ht).1
    have hi := g.cont.norm.intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ t) (hi t 0)]
    apply le_trans _ (le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall he
      (fun t ↦ norm_nonneg (F t))))
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    exact norm_integral_le_integral_norm _

#print axioms momentum_control
#print axioms momentum_shift
#print axioms positive_period
#print axioms negative_integral
#print axioms primitive_cost

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
