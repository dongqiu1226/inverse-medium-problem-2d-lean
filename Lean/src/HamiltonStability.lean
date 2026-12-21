import HamiltonExistence

/- Perturbation of the physical trajectories in the C¹ topology.
Only an a priori common bound on the C¹,¹ norms occurs in the rate. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m n : Plane → ℝ} {C δ : ℝ}

def C1Close (m n : Plane → ℝ) (δ : ℝ) : Prop :=
  ∀ x : Plane, |m x-n x| ≤ δ ∧ ‖fderiv ℝ m x-fderiv ℝ n x‖ ≤ δ

def loss (C : ℝ) := 1+2*C^2*(C+1)+C+C^3

theorem loss_pos (hp : 0 ≤ C) : 0 < loss C := by unfold loss; positivity

theorem inv_error (hm : Coefficient m C) (hn : Coefficient n C)
    (h : C1Close m n δ) (x : Plane) : |1/m x-1/n x| ≤ C^2*δ :=
  (reciprocal_change (hm.pos x) (hn.pos x) (hm.inv x) (hn.inv x)).trans
    (mul_le_mul_of_nonneg_left (h x).1 (sq_nonneg _))

theorem speed_error (hm : Coefficient m C) (hn : Coefficient n C)
    (hδ : 0 ≤ δ) (h : C1Close m n δ) (x p : Plane) :
    ‖speed m (C+1) x p - speed n (C+1) x p‖ ≤ 2*C^2*(C+1)*δ := by
  have hp := hm.cp
  have he : 2/m x-2/n x = 2*(1/m x-1/n x) := by ring
  rw [speed,speed,← sub_smul,he,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu := mul_le_mul_of_nonneg_left (inv_error hm hn h x)
    (by norm_num : (0:ℝ)≤2)
  exact (mul_le_mul hu (clip_norm (by positivity : 0 < C+1) p)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem force_change (hm : Coefficient m C) (hn : Coefficient n C)
    (hδ : 0 ≤ δ) (h : C1Close m n δ) (x : Plane) :
    ‖force m x-force n x‖ ≤ (C+C^3)*δ := by
  have hp := hm.cp
  have hx := hm.pos x
  have h₀ : |1/m x| ≤ C := by rw [abs_of_pos (by positivity)]; exact hm.inv x
  rw [force,force,riesz_dist]
  apply (scaled_pair _ _ _ _).trans
  exact (add_le_add (mul_le_mul h₀ (h x).2 (norm_nonneg _) hp.le)
    (mul_le_mul (inv_error hm hn h x) (hn.grad x) (norm_nonneg _)
      (by positivity))).trans_eq (by ring)

theorem field_change (hm : Coefficient m C) (hn : Coefficient n C)
    (hδ : 0 ≤ δ) (h : C1Close m n δ) (z : Plane × Plane) :
    ‖field m (C+1) z-field n (C+1) z‖ ≤ loss C * δ := by
  have hp := hm.cp
  rw [Prod.norm_def]
  apply max_le
  · apply (speed_error hm hn hδ h z.1 z.2).trans
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold loss
    linarith [show 0 ≤ C^3 by positivity]
  · apply (force_change hm hn hδ h z.1).trans
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold loss
    linarith [show 0 ≤ C^2*(C+1) by positivity]

theorem hamilton_stability (hm : Coefficient m C) (hn : Coefficient n C)
    (hδ : 0 ≤ δ) (h : C1Close m n δ)
    {X P Y Q : ℝ → Plane} (ha : solves m X P) (hb : solves n Y Q)
    (he : energy m X P 0 = 1) (hk : energy n Y Q 0 = 1) (t : ℝ) :
    ‖(X t,P t)-(Y t,Q t)‖ ≤
      2*(‖(X 0,P 0)-(Y 0,Q 0)‖ + loss C*δ)*Real.exp (rate C*|t|) := by
  have hX := unit_flow_equation hm ha he
  have hY := unit_flow_equation hn hb hk
  have hc : Continuous (fun t => (Y t,Q t)) :=
    continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
  exact Helmholtz.Flow.compare_paths hm.field_cont (hn.field_cont.comp hc) hX hY
    (rate_lower hm.cp.le) (mul_nonneg (loss_pos hm.cp.le).le hδ) hm.field_lip t
    (fun s _ => field_change hm hn hδ h (Y s,Q s))

theorem continuous_initial {X P Y Q : ℝ → Plane} (hm : Coefficient m C)
    (ha : solves m X P) (hb : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1) (t : ℝ) :
    ‖(X t,P t)-(Y t,Q t)‖ ≤
      2*‖(X 0,P 0)-(Y 0,Q 0)‖*Real.exp (rate C*|t|) := by
  have hh : C1Close m m 0 := by intro x; simp
  simpa only [mul_zero,add_zero] using
    hamilton_stability hm hm le_rfl hh ha hb he hk t

#print axioms loss_pos
#print axioms inv_error
#print axioms speed_error
#print axioms force_change
#print axioms field_change
#print axioms hamilton_stability
#print axioms continuous_initial
end Helmholtz.Concentration.Virial
end
