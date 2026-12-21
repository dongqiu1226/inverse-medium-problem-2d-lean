import HourCutEnergy

noncomputable section
namespace Helmholtz.Simple.Diff
open MeasureTheory Metric Filter Set
open Helmholtz.Nontrapping Helmholtz.Simple.Upper Helmholtz.P1S5Flow
open Helmholtz.Data (Medium energyError uniformError)
open scoped ENNReal
local notation "Pt" => Helmholtz.Data.Plane

theorem positive_signal (a b : Medium) {R : ℝ} (hR : 1 ≤ R) (n j : ℕ) (hj : 0 < j) :
    ∃ u : Signal, ‖u‖ ≤ 2^n * weakCost a b R ∧
      (u : Pt → ℂ) =ᵐ[volume] fun x => average (mediumDifference a b) x R n j := by
  have hr := zero_lt_one.trans_le hR
  induction n generalizing j with
  | zero =>
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj)
    obtain ⟨u,hu,he⟩ := low_signal (by positivity : 0 < R/j) hR (div_le_self hr.le hj') a b
    refine ⟨u,by simpa using hu,?_⟩
    filter_upwards [he] with x hx
    rw [hx,average,integrand_zero _ _ _ hj]
    rfl
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih j hj
    obtain ⟨v,hv,he'⟩ := ih (j+1) (Nat.succ_pos _)
    refine ⟨u-v,?_,?_⟩
    · rw [pow_succ',mul_assoc,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hu hv)
    · filter_upwards [he,he',Lp.coeFn_sub u v] with x hx hy hz
      rw [hz,Pi.sub_apply,hx,hy,avg_succ (difference_integrable a b) x hr]

theorem zero_signal (a b : Medium) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ u : Signal, ‖u‖ ≤ 2^n * weakCost a b R ∧
      (u : Pt → ℂ) =ᵐ[volume] fun x => mediumDifference a b x -
        average (mediumDifference a b) x R n 0 := by
  have hr := zero_lt_one.trans_le hR
  induction n with
  | zero =>
    have hp := weak_nonneg a b
    refine ⟨0,by rw [norm_zero]; unfold weakCost; positivity,?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Pt)] with x hx
    simp only [hx,Pi.zero_apply,average,integrand,step,Nat.cast_zero,zero_smul,zero_add,
      integral_mul_const,kernel_mass,one_mul,sub_self]
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,he'⟩ := positive_signal a b hR n 1 one_pos
    refine ⟨u+v,?_,?_⟩
    · rw [pow_succ',mul_assoc,two_mul]
      exact (norm_add_le _ _).trans (add_le_add hu hv)
    · filter_upwards [he,he',Lp.coeFn_add u v] with x hx hy hz
      rw [hz,Pi.add_apply,hx,hy,avg_succ (difference_integrable a b) x hr]
      simp only [zero_add]
      abel

theorem energy_transfer (a b : Medium) (v : Signal) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ᵐ x ∂(volume : Measure Pt), ‖mediumDifference a b x - v x‖ ≤ A) :
    energyError a b ≤ ‖v‖ + supportCost*A := by
  let S := closedBall (0:Pt) 1
  have hs : MeasurableSet S := measurableSet_closedBall
  have hf : volume S ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hmem := MemLp.indicator hs (Lp.memLp v)
  let w : Signal := hmem.toLp (S.indicator fun x => v x)
  have hw : (w : Pt → ℂ) =ᵐ[volume] S.indicator (fun x => v x) := hmem.coeFn_toLp
  have hv : ‖w‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw] with x hx
    rw [hx]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,norm_zero]
      exact norm_nonneg _
  have h : ‖Nontrapping.contrast a b-w‖ ≤ ‖indicatorConstLp 2 hs hf A‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw,ha,Lp.coeFn_sub (Nontrapping.contrast a b) w,difference_ae a b,
      @indicatorConstLp_coeFn _ _ _ 2 _ _ _ hs hf A] with x hx h₁ h₂ h₃ h₄
    rw [h₂,Pi.sub_apply,← h₃,hx,h₄]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h,indicator_of_mem h,Real.norm_of_nonneg hA]
      exact h₁
    · have h' : 1 ≤ ‖x‖ := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)).le
      simp [indicator_of_notMem h,mediumDifference,a.exterior x h',b.exterior x h']
  have hsize : ‖indicatorConstLp 2 hs hf A‖ ≤ supportCost*A := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.norm_of_nonneg hA]
    unfold supportCost
    rw [add_mul,one_mul,mul_comm _ A]
    exact le_add_of_nonneg_left hA
  have he : energyError a b = ‖Nontrapping.contrast a b‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (contrast_norm a b)
  rw [he,add_comm ‖v‖]
  exact (norm_le_norm_sub_add _ w).trans (add_le_add (h.trans hsize) hv)

theorem low_prior {a b : Medium} {l : ℕ} {β ε R : ℝ}
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε) (hr : 1 ≤ R)
    (ha : a ∈ regular l β ε) (hd : b ∈ regular l β ε) :
    energyError a b ≤ 2^(l+1) * weakCost a b R +
      supportCost * (2*ε * R^(-((l:ℝ)+β)) * cost l) := by
  have hc := cost_nonneg l
  have hp := zero_lt_one.trans_le hr
  obtain ⟨u,hu,hx⟩ := zero_signal a b hr (l+1)
  refine le_trans (energy_transfer a b u (by positivity) ?_) (add_le_add hu le_rfl)
  filter_upwards [hx] with x heq
  rw [heq,sub_sub_cancel]
  exact avg_small hb hv he hp ha hd x

end Helmholtz.Simple.Diff
end
