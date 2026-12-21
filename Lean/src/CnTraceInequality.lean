import CnTraceWeight

/-!
Appendix A, lines 2669–2677. Vertical Cauchy inequality on finite intervals, followed by monotone exhaustion. The vertical parameter may be chosen separately at each horizontal coordinate.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {ε : ℝ} {v : ℝ → ℝ}

theorem symmetric_exhaustion (hi : Integrable v) (hn : ∀ x, 0 ≤ v x) :
    Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ), v x) atTop (𝓝 (∫ x, v x)) := by
  let S : ℕ → Set ℝ := fun n => Ioc (-(n:ℝ)) (n:ℝ)
  let g : ℕ → ℝ → ℝ := fun n => (S n).indicator v
  have hg (n : ℕ) : Integrable (g n) := hi.indicator measurableSet_Ioc
  have hm : ∀ᵐ t : ℝ, Monotone (fun n => g n t) := by
    filter_upwards with t
    intro n m hnm
    change g n t ≤ g m t
    by_cases h : t ∈ S n
    · have h' : t ∈ S m :=
        ⟨lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hnm)) h.1,
          h.2.trans (by exact_mod_cast hnm)⟩
      simp only [g,indicator_of_mem h,indicator_of_mem h',le_rfl]
    · rw [show g n t = 0 from indicator_of_notMem h v]
      by_cases h' : t ∈ S m
      · rw [show g m t = v t from indicator_of_mem h' v]
        exact hn t
      · rw [show g m t = 0 from indicator_of_notMem h' v]
  have ht : ∀ᵐ t : ℝ, Tendsto (fun n => g n t) atTop (𝓝 (v t)) := by
    filter_upwards with t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |t|)] with n he
    have hs : t ∈ S n :=
      ⟨by linarith [neg_le_abs t],(le_abs_self t).trans he.le⟩
    exact (indicator_of_mem hs v).symm
  apply (integral_tendsto_of_tendsto_of_monotone hg hi hm ht).congr'
  filter_upwards with n
  have hle : -(n:ℝ) ≤ n := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  rw [intervalIntegral.integral_of_le hle]
  exact integral_indicator measurableSet_Ioc

theorem weighted_finite (hε : 0 < ε) (he : ε ≤ 1/2)
    (hc : Continuous v) (t A : ℝ) (hA : 0 ≤ A) :
    (2*t)*(∫ x in -A..A, v x) ≤
      (∫ x in -A..A, weight ε x*(v x)^2) + t^2*(4*(-Real.log ε)) := by
  have hw : Continuous (fun x => weight ε x*(v x)^2) := by unfold weight; fun_prop
  have hp := price_cont hε
  have h₁ := hw.intervalIntegrable (μ := volume) (-A) A
  have h₂ := (hp.intervalIntegrable (μ := volume) (-A) A).const_mul (t^2)
  have h₃ := (hc.intervalIntegrable (μ := volume) (-A) A).const_mul (2*t)
  have hi := intervalIntegral.integral_mono_on (show -A ≤ A by linarith)
    h₃ (h₁.add h₂) (fun x _ => price_square hε x t (v x))
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (price_upper hε he hA)
    (sq_nonneg t)))

theorem weighted_linear (hε : 0 < ε) (he : ε ≤ 1/2)
    (hc : Continuous v) (hi : Integrable v) (hn : ∀ x, 0 ≤ v x)
    (hw : Integrable (fun x => weight ε x*(v x)^2)) (t : ℝ) :
    (2*t)*(∫ x, v x) ≤
      (∫ x, weight ε x*(v x)^2) + t^2*(4*(-Real.log ε)) := by
  have h₁ := (symmetric_exhaustion hi hn).const_mul (2*t)
  have h₂ := (symmetric_exhaustion hw (fun x => mul_nonneg (weight_pos hε x).le
    (sq_nonneg _))).add_const (t^2*(4*(-Real.log ε)))
  exact le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall (fun n => weighted_finite hε he hc _ (n:ℝ) (by positivity)))

theorem vertical_cauchy (hε : 0 < ε) (he : ε ≤ 1/2)
    (hc : Continuous v) (hi : Integrable v) (hn : ∀ x, 0 ≤ v x)
    (hw : Integrable (fun x => weight ε x*(v x)^2)) :
    (∫ x, v x)^2 ≤ (4*(-Real.log ε))*(∫ x, weight ε x*(v x)^2) := by
  have hp : 0 < 4*(-Real.log ε) := by
    have hl := Real.log_neg hε (by linarith : ε < 1)
    exact mul_pos (by norm_num) (neg_pos.mpr hl)
  have h := weighted_linear hε he hc hi hn hw ((∫ x, v x)/(4*(-Real.log ε)))
  let a := ∫ x, v x
  let b := ∫ x, weight ε x*(v x)^2
  let D := 4*(-Real.log ε)
  have hd : 0 < D := hp
  change 2*(a/D)*a ≤ b + (a/D)^2*D at h
  change a^2 ≤ D*b
  have h₁ := mul_le_mul_of_nonneg_left h hd.le
  field_simp at h₁
  nlinarith only [h₁]

#print axioms symmetric_exhaustion
#print axioms weighted_finite
#print axioms weighted_linear
#print axioms vertical_cauchy

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
