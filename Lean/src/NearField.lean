import UniformEscape

/- C¹ stability with a one-sided Lipschitz estimate. The Lipschitz
constant of the perturbed gradient may be arbitrarily large. It is
used for constructing its flow, not for the comparison constant. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m n : Plane → ℝ} {C D δ : ℝ}

theorem nearby_bounds (hm : Coefficient m C) (hn : Coefficient n D)
    (hd : δ ≤ 1/(2*C)) (h : C1Close m n δ) (x : Plane) :
    1/n x ≤ 2*C ∧ n x ≤ C+1 ∧ |1/m x - 1/n x| ≤ (2*C)^2*δ := by
  have hp := hm.cp
  have hC := hm.one
  obtain ⟨hl,hu⟩ := abs_le.mp (h x).1
  have hm' := (div_le_iff₀ (hm.pos x)).mp (hm.inv x)
  have hδ := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hd
  have h₀ : 1/n x ≤ 2*C := by
    rw [div_le_iff₀ (hn.pos x)]
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have h₁ : δ ≤ 1 := hd.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨h₀,by linarith [hm.upper x],?_⟩
  exact (reciprocal_change (hm.pos x) (hn.pos x)
    ((hm.inv x).trans (by linarith : C ≤ 2*C)) h₀).trans
      (mul_le_mul_of_nonneg_left (h x).1 (sq_nonneg _))

theorem mixed_field (hm : Coefficient m C) (hn : Coefficient n D)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/(2*C)) (h : C1Close m n δ)
    {x p : Plane} (he : ‖p‖^2 = n x) :
    ‖field m (C+1) (x,p) - field n (D+1) (x,p)‖ ≤ loss (2*C) * δ := by
  have hp := hm.cp
  have hp' := hn.cp
  obtain ⟨hi,hv,hu⟩ := nearby_bounds hm hn hd h x
  have hpc : ‖p‖ ≤ C+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have hpd : ‖p‖ ≤ D+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [hn.upper x]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖speed m (C+1) x p-speed n (D+1) x p‖ ≤ _
    have h₂ : |2/m x-2/n x| ≤ 2*((2*C)^2*δ) := by
      rw [show 2/m x-2/n x = 2*(1/m x-1/n x) by ring,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    rw [speed,speed,clip_small (by positivity) hpc,clip_small (by positivity) hpd,
      ← sub_smul,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul h₂ hpc (norm_nonneg _) (by positivity)).trans
    rw [show 2*((2*C)^2*δ)*(C+1) = 2*(2*C)^2*(C+1)*δ by ring]
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold loss
    linarith [show 0 ≤ C^3 by positivity]
  · change ‖force m x-force n x‖ ≤ _
    have hn' := hn.pos x
    have hn₀ : |1/n x| ≤ 2*C := by rwa [abs_of_pos (by positivity)]
    have hch := (h x).2
    rw [norm_sub_rev] at hch
    rw [abs_sub_comm] at hu
    rw [norm_sub_rev,force,force,riesz_dist]
    apply (scaled_pair _ _ _ _).trans
    apply (add_le_add (mul_le_mul hn₀ hch (norm_nonneg _) (by positivity))
      (mul_le_mul hu (hm.grad x) (norm_nonneg _) (by positivity))).trans
    rw [show 2*C*δ+(2*C)^2*δ*C = (2*C+(2*C)^2*C)*δ by ring]
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold loss
    linarith [sq_nonneg C,show 0 ≤ C^3 by positivity]

theorem one_sided_comparison (hm : Coefficient m C) (hn : Coefficient n D)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/(2*C)) (h : C1Close m n δ)
    {X P Y Q : ℝ → Plane} (ha : solves m X P) (hb : solves n Y Q)
    (he : energy m X P 0 = 1) (hk : energy n Y Q 0 = 1) (t : ℝ) :
    ‖(X t,P t)-(Y t,Q t)‖ ≤
      2*(‖(X 0,P 0)-(Y 0,Q 0)‖+loss (2*C)*δ)*Real.exp (rate C*|t|) := by
  have hX := unit_flow_equation hm ha he
  have hY := unit_flow_equation hn hb hk
  have hc : Continuous (fun s => (Y s,Q s)) :=
    continuous_iff_continuousAt.mpr fun s => (hY s).continuousAt
  have hp := hm.cp
  exact Helmholtz.Flow.compare_paths hm.field_cont (hn.field_cont.comp hc)
    hX hY (rate_lower hp.le) (mul_nonneg (loss_pos (by positivity)).le hδ)
    hm.field_lip t (fun s _ => mixed_field hm hn hδ hd h
      (momentum_square hn.diff hn.pos hb hk s))

/-- Correct the initial momentum to the same unit energy level. -/
theorem match_momentum (hm : Coefficient m C) (hn : Coefficient n D)
    (hδ : 0 ≤ δ) (h : C1Close m n δ) {x p : Plane} (he : ‖p‖^2 = n x) :
    ∃ q : Plane, ‖q‖^2 = m x ∧ ‖q-p‖ ≤ C*δ := by
  have hp := hm.cp
  have hpn : 0 < ‖p‖ := by nlinarith [hn.pos x,norm_nonneg p]
  let b := Real.sqrt (m x)
  have hb : 0 < b := Real.sqrt_pos.2 (hm.pos x)
  have hsq : b^2 = m x := Real.sq_sqrt (hm.pos x).le
  have hlow : 1 ≤ C*b := by
    have hmin := (div_le_iff₀ (hm.pos x)).mp (hm.inv x)
    have hprod : 1 ≤ (C*b)^2 := by
      rw [mul_pow,hsq]
      exact hmin.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [hm.one] : C ≤ C^2) (hm.pos x).le)
    nlinarith [mul_pos hp hb]
  have hbound : |b-‖p‖| ≤ C*δ := by
    have hi : |b-‖p‖| *(b+‖p‖) ≤ δ := by
      rw [← abs_of_nonneg (add_nonneg hb.le (norm_nonneg p)),← abs_mul,
        show (b-‖p‖)*(b+‖p‖) = b^2-‖p‖^2 by ring,hsq,he]
      exact (h x).1
    calc
      _ ≤ |b-‖p‖| * (C*(b+‖p‖)) :=
        le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [mul_nonneg hp.le (norm_nonneg p)])
      _ = C*(|b-‖p‖| *(b+‖p‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hp.le
  refine ⟨(b/‖p‖) • p,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hpn.ne']
    exact hsq
  · rw [show (b/‖p‖) • p-p = (b/‖p‖-1) • p by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,show |b/‖p‖-1| *‖p‖ = |(b/‖p‖-1)*‖p‖| by
        rw [abs_mul,abs_of_pos hpn],sub_mul,div_mul_cancel₀ _ hpn.ne',one_mul]
    exact hbound

#print axioms nearby_bounds
#print axioms mixed_field
#print axioms one_sided_comparison
#print axioms match_momentum
end Helmholtz.Concentration.Virial
end
