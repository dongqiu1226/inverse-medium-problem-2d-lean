import WFB1JacobiIVP

/-!
Class C, Lemma 5.2, source/main.tex 1478–1514.
The Volterra equation on a finite optical ray is solvable without any
small-curvature assumption. Ordered time integrations cost 1/n!.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open MeasureTheory Set
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

theorem kern_moment (n : ℕ) (t : I) :
    (∫ s : I, kern t s * (s:ℝ)^n) ≤ (t:ℝ)^(n+1) / (n+1:ℝ) := by
  rw [kern_interval t (fun s ↦ s^n)]
  have h : (∫ s in (0:ℝ)..(t:ℝ), s^n) = (t:ℝ)^(n+1) / (n+1:ℝ) := by
    rw [integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero]
  rw [← h]
  apply intervalIntegral.integral_mono_on t.property.1
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro s hs
  exact mul_le_of_le_one_left (pow_nonneg hs.1 n)
    ((sub_le_self _ hs.1).trans t.property.2)

theorem weighted_step {Y : Path} (K : Path) {n : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hy : ∀ s : I, ‖Y s‖ ≤ C * (s:ℝ)^n) (t : I) :
    ‖weighted K Y t‖ ≤ (‖K‖ * C) * ((t:ℝ)^(n+1) / (n+1:ℝ)) := by
  rw [weighted_apply]
  have hi := kern_integrable t (⟨fun s ↦ (s:ℝ)^n,by fun_prop⟩ : Path)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : (∫ s : I, ‖kern t s * (K s * Y s)‖) ≤
      ∫ s : I, (‖K‖ * C) * (kern t s * (s:ℝ)^n) := by
    apply integral_mono (kern_integrable t (K*Y)).norm (hi.const_mul _)
    intro s
    have he : 0 ≤ kern t s := le_max_right _ _
    change ‖kern t s * (K s * Y s)‖ ≤ (‖K‖ * C) * (kern t s * (s:ℝ)^n)
    rw [norm_mul, Real.norm_eq_abs (kern _ _), abs_of_nonneg he, norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (K.norm_coe_le_norm s) (hy s)
      (norm_nonneg _) (norm_nonneg _)) he).trans_eq (by ring)
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (kern_moment n t) (by positivity))

theorem volterra_power (K Y : Path) (n : ℕ) (t : I) :
    ‖(weighted K ^ n) Y t‖ ≤ (‖K‖^n / n.factorial * ‖Y‖) * (t:ℝ)^n := by
  induction n generalizing t with
  | zero => simpa using Y.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ']
    refine (weighted_step K (by positivity) ih t).trans_eq ?_
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    rw [div_mul_eq_div_div]
    ring

theorem volterra_power_norm (K : Path) (n : ℕ) :
    ‖weighted K^n‖ ≤ ‖K‖^n / n.factorial := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (volterra_power K Y n t).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.property.1 t.property.2))

theorem inverse_series {R : Type} [NormedRing R] [CompleteSpace R] (X : R) (c : ℝ)
    (hp : ∀ n : ℕ, ‖X^n‖ ≤ c^n / n.factorial) :
    IsUnit (1 + X) ∧ ‖Ring.inverse (1 + X)‖ ≤ Real.exp c := by
  have hneg (n : ℕ) : ‖(-X)^n‖ ≤ c^n / n.factorial := by
    rcases Nat.even_or_odd n with hn|hn
    · rw [hn.neg_pow]; exact hp n
    · rw [hn.neg_pow,norm_neg]; exact hp n
  have hs := Real.summable_pow_div_factorial c
  have hn : Summable (fun n : ℕ ↦ ‖(-X)^n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hneg hs
  have h : Summable (fun n : ℕ ↦ (-X)^n) := hn.of_norm
  have hm : (1 + X) * (∑' n : ℕ, (-X)^n) = 1 := by
    simpa only [sub_neg_eq_add] using h.one_sub_mul_tsum_pow
  have hu : IsUnit (1+X) := ⟨⟨1+X,∑' n : ℕ, (-X)^n,
    hm,by simpa only [sub_neg_eq_add] using h.tsum_pow_mul_one_sub⟩,rfl⟩
  refine ⟨hu,?_⟩
  have hi : Ring.inverse (1+X) = ∑' n : ℕ, (-X)^n := by
    calc
      _ = Ring.inverse (1+X) * 1 := (mul_one _).symm
      _ = Ring.inverse (1+X) * ((1+X) * ∑' n : ℕ, (-X)^n) :=
        congrArg (Ring.inverse (1+X) * ·) hm.symm
      _ = _ := Ring.inverse_mul_cancel_left _ _ hu
  rw [hi,Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hneg hs)

theorem system_unit_all (K : Path) : IsUnit (system K) :=
  (inverse_series (weighted K) ‖K‖ (volterra_power_norm K)).1

theorem inverse_bound (K : Path) : ‖Ring.inverse (system K)‖ ≤ Real.exp ‖K‖ :=
  (inverse_series (weighted K) ‖K‖ (volterra_power_norm K)).2

theorem full_solution_bound (K : Path) : ‖solve K‖ ≤ Real.exp ‖K‖ := by
  exact ((Ring.inverse (system K)).le_opNorm clock).trans
    ((mul_le_of_le_one_right (norm_nonneg _) clock_bound).trans (inverse_bound K))

#print axioms kern_moment
#print axioms weighted_step
#print axioms volterra_power
#print axioms volterra_power_norm
#print axioms inverse_series
#print axioms system_unit_all
#print axioms inverse_bound
#print axioms full_solution_bound
end Helmholtz.WFB1.Jacobi
end
