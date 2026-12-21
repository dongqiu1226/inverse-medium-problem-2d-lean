import Helmholtz.P1S5Fourth

/-!
Class C, Lemma 5.5, source/main.tex 1659–1663.
Uniform multiplier bound on the actual family of media. The common
prior only controls n itself, not an extension or its Fourier transform.
-/
noncomputable section
namespace Helmholtz.P1S5Symbol
open Helmholtz.Data MeasureTheory FourierTransform Real Filter Metric Set
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
set_option maxHeartbeats 1200000

theorem half_sub (v w : Contrast) : half (v-w) = half v - half w := by
  have he : realLift (v-w) = realLift v - realLift w :=
    map_sub (Complex.ofRealCLM.compLpL 2 volume) v w
  have hf : freq (v-w) = freq v - freq w := by
    change 𝓕 (realLift (v-w)) = 𝓕 (realLift v) - 𝓕 (realLift w)
    rw [he]
    exact map_sub (Lp.fourierTransformₗᵢ Plane ℂ) _ _
  apply Lp.ext
  filter_upwards [half_ae (v-w),half_ae v,half_ae w,Lp.coeFn_sub (half v) (half w),
    Lp.coeFn_sub (freq v) (freq w)] with x h h₁ h₂ h₃ h₄
  simp only [h,h₃,Pi.sub_apply,h₁,h₂,divide,hf,h₄,smul_sub]

theorem half_recover {v w : Contrast} {n : Medium} (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x)
    {D : ℝ} (hD : 0 ≤ D) (ha : Symbol (symbol n) D) :
    negativeHalf v ≤ (cost D+1) * negativeHalf w := by
  have hws : Supported w := by
    filter_upwards [hv,hw] with x hx hy
    intro h
    rw [hy,hx h,mul_zero]
  have hs : Supported (v-w) := by
    filter_upwards [hv,hws,Lp.coeFn_sub v w] with x hx hy he
    intro h
    change (v-w : Contrast) x = 0
    rw [he,Pi.sub_apply,hx h,hy h,sub_zero]
  have he : ∀ᵐ x ∂(volume : Measure Plane), ((v-w) x : ℂ) = (w x : ℂ) * symbol n x := by
    filter_upwards [hw,Lp.coeFn_sub v w] with x hx he
    have hp := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (n.pos x))).ne'
    have hz : (fourth n x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
    rw [he,Pi.sub_apply,hx]
    change (((v x - (fourth n x)⁻¹ * v x : ℝ) : ℂ)) =
      (((fourth n x)⁻¹ * v x : ℝ) : ℂ) * ((fourth n x : ℂ) - 1)
    push_cast
    field_simp
    <;> ring
  have hp := half_product hs hws hD ha he
  rw [← half_norm,half_sub,← half_norm] at hp
  rw [← half_norm,← half_norm]
  exact (norm_le_norm_sub_add (half v) (half w)).trans (by linarith only [hp])

theorem uniform_multiplier {c R B : ℝ} (hc : 0 < c) (hr : c < R) (hB : 1 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, Regular c R B n → ∀ v w : Contrast, Supported v →
      (∀ᵐ x ∂(volume : Measure Plane), w x =
        (√(√(n.n x)))⁻¹ * v x) → negativeHalf v ≤ L * negativeHalf w := by
  obtain ⟨D,hD,h⟩ := uniform_symbol hc hr hB
  exact ⟨cost D+1,add_pos (cost_pos hD) one_pos,
    fun n hn _ _ hv hw => half_recover hv hw hD (h n hn)⟩

theorem weight_exists (n : Medium) (v : Contrast) (hv : Supported v) :
    ∃ w : Contrast, (∀ᵐ x ∂(volume : Measure Plane), w x =
        (√(√(n.n x)))⁻¹ * v x) ∧ Supported w ∧ Integrable (riesz w) volume := by
  let omegaWeight := fun x => (fourth n x)⁻¹
  have hc : Continuous omegaWeight := n.cont.sqrt.sqrt.inv₀
    (fun x => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (n.pos x))).ne')
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn hc.continuousOn
  have hm : MemLp (fun x => omegaWeight x * v x) 2 volume := by
    refine ((Lp.memLp v).const_mul (B:ℝ)).of_le
      (hc.aestronglyMeasurable.mul (Lp.stronglyMeasurable v).aestronglyMeasurable) ?_
    filter_upwards [hv] with x hx
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB x (by simpa [mem_closedBall] using h.le)).trans
        (le_abs_self _)) (norm_nonneg _)
    simp [hx h]
  have hs : Supported (hm.toLp _) := by
    filter_upwards [hv,hm.coeFn_toLp] with x hx he
    intro h
    rw [he,hx h,mul_zero]
  exact ⟨hm.toLp _,hm.coeFn_toLp,hs,supported_riesz_integrable hs⟩

#print axioms half_sub
#print axioms half_recover
#print axioms uniform_multiplier
#print axioms weight_exists
end Helmholtz.P1S5Symbol
end
