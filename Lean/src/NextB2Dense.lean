import NextB2Negative

/-! Density for the duality argument. Only real physical contrasts
are admitted. Truncation is in the spatial variable and its cost is
controlled by Plancherel without conditions at the unit circle. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel (freq_norm real_energy real_int)
open MeasureTheory Filter Set Metric
open scoped Topology
set_option maxHeartbeats 1600000

theorem half_le (v : Contrast) : ‖half v‖ ≤ ‖v‖ := by
  rw [← freq_norm v]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [half_ae v] with ξ hx
  rw [hx,divide,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (weight_one _)))

theorem half_cont : Continuous (fun v : Contrast => half v) := by
  suffices h : LipschitzWith 1 (fun v : Contrast => half v) from h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro v w
  rw [dist_eq_norm,dist_eq_norm,← P1S5Symbol.half_sub]
  simpa using half_le (v-w)

def crop (v : Contrast) (n : ℕ) : Contrast :=
  ((Lp.memLp v).indicator (show MeasurableSet (ball (0:Plane) (n:ℝ)) from measurableSet_ball)).toLp _

theorem crop_ae (v : Contrast) (n : ℕ) :
    ⇑(crop v n) =ᵐ[volume] (ball (0:Plane) (n:ℝ)).indicator (⇑v) :=
  ((Lp.memLp v).indicator measurableSet_ball).coeFn_toLp

theorem crop_int (v : Contrast) (n : ℕ) : Integrable (⇑(crop v n)) volume := by
  have h : P1S5Gain.Inside n (crop v n) := by
    filter_upwards [crop_ae v n] with x hx
    intro hn
    rw [hx,indicator_of_notMem (by simpa [mem_ball] using hn)]
  exact h.integrable

theorem crop_limit (v : Contrast) : Tendsto (crop v) atTop (𝓝 v) := by
  let F := fun n x => ((crop v n-v) x)^2
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    ((Lp.stronglyMeasurable _).measurable.pow_const 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ (v x)^2 := by
    filter_upwards [crop_ae v n,Lp.coeFn_sub (crop v n) v] with x hx he
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _),he,Pi.sub_apply,hx]
    by_cases h : x ∈ ball (0:Plane) (n:ℝ)
    · rw [indicator_of_mem h,sub_self,zero_pow (by decide)];exact sq_nonneg _
    rw [indicator_of_notMem h,zero_sub,neg_sq]
  have ht : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ)) _
      hm (real_int v) hb
    simp only [integral_zero] at h
    apply h
    filter_upwards [ae_all_iff.mpr (crop_ae v),
      ae_all_iff.mpr (fun n => Lp.coeFn_sub (crop v n) v)] with x hx he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
    unfold F
    rw [he,Pi.sub_apply,hx,indicator_of_mem (mem_ball_zero_iff.mpr hn),sub_self,
      zero_pow (by decide)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := ht.sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr ?_
  intro n
  rw [dist_eq_norm,← real_energy,Real.sqrt_sq (norm_nonneg _)]

theorem dual_extend {f : Contrast} {A : ℝ}
    (h : ∀ v : Contrast, Integrable (⇑v) volume → |inner ℝ v f| ≤ A*‖half v‖)
    (v : Contrast) : |inner ℝ v f| ≤ A*‖half v‖ := by
  have ht := crop_limit v
  exact le_of_tendsto_of_tendsto'
    ((ht.inner tendsto_const_nhds).abs)
    ((half_cont.continuousAt.tendsto.comp ht).norm.const_mul A)
    (fun n => h _ (crop_int _ n))

end Helmholtz.Simple.Upper.HalfOrder
end
