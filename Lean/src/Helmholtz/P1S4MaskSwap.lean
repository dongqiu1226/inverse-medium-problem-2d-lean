import Helmholtz.P1S4MaskMass

/-! Lemma 4.7, C. Exchange the raw Fourier integral of the
pseudodifferential cutoff with its output mask. Compact momentum
support and Plancherel suffice for the L² input. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R h : ℝ}

theorem output_swap (hb : Budget (lift b) A R) (hh : 0 < h)
    (β : 𝓢(Plane,ℂ)) (f : State) (x : Plane) :
    Integrable (fun ξ => output (mask β h) (carrier b h ξ) x * (𝓕 f : State) ξ) ∧
      output (mask β h) (series (lift b) h f) x =
        ∫ ξ, output (mask β h) (carrier b h ξ) x * (𝓕 f : State) ξ := by
  let K := row (mask β h) x
  let g := (𝓕 f : State)
  let S := closedBall (0:Plane) (R/h)
  let W := fun y ξ => K y * (carrier b h ξ y * g ξ)
  have hi : IntegrableOn (fun ξ => ‖g ξ‖) S :=
    ((Lp.memLp g).norm.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall _ _)
  have hG := ((integrable_indicator_iff measurableSet_closedBall).mpr hi).const_mul A
  have hK : Integrable K := (row_mass hh β x).1
  have hW : Integrable (Function.uncurry W) ((volume : Measure Plane).prod volume) := by
    refine (hK.norm.mul_prod hG).mono' ?_ ?_
    · exact hK.aestronglyMeasurable.comp_fst.mul
        ((P1S4Embed.smooth_value hb.smooth h).continuous.aestronglyMeasurable.mul
          (Lp.memLp g).aestronglyMeasurable.comp_snd)
    filter_upwards with ⟨y,ξ⟩
    change ‖K y * (P1S4Rows.value (lift b) h y ξ * g ξ)‖ ≤
      ‖K y‖ * (A * S.indicator (fun z => ‖g z‖) ξ)
    by_cases hξ : ξ ∈ S
    · rw [indicator_of_mem hξ,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hb.bound h y ξ) (norm_nonneg _)) (norm_nonneg _)
    rw [hb.vanish hh y ξ hξ,zero_mul,mul_zero,norm_zero,indicator_of_notMem hξ,
      mul_zero,mul_zero]
  have he (ξ : Plane) : (∫ y, W y ξ) = output (mask β h) (carrier b h ξ) x * g ξ := by
    simp only [W,K,output,← mul_assoc,integral_mul_const]
  unfold g at he
  constructor
  · simp_rw [← he]
    exact hW.integral_prod_right
  simp_rw [← he]
  rw [← integral_integral_swap hW]
  simp only [W,K,output,carrier,integral_const_mul,series,g]

#print axioms output_swap
end Helmholtz.P1S4Actual
end
