import ScSliceIntegration

/-!
Paper Lemma 4.8, lines 1244–1245. The time-integrated
annular error in actual L² operator norm. Misses and
retained boxes may be chosen separately at each time.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {W V : Kernel} {S : Set Plane} {a : ℝ → ℝ}
variable {h T A D C : ℝ} {P T₁ : Op}

theorem supported_output {f : Signal} (hs : IsCompact S) (ha : 0 ≤ A)
    (hb : ∀ᵐ x : Plane, ‖f x‖ ≤ A ∧ (x ∉ S → f x = 0)) :
    ‖f‖ ≤ Real.sqrt (area S)*A := by
  classical
  have hi : Integrable (S.indicator (fun _ ↦ A^2)) :=
    (integrable_indicator_iff hs.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hs)
  apply le_of_sq_le_sq _ (by positivity)
  rw [signal_energy,mul_pow,Real.sq_sqrt (show 0 ≤ area S from ENNReal.toReal_nonneg)]
  refine (integral_mono_ae (Lp.memLp f).norm.integrable_sq hi ?_).trans_eq ?_
  · filter_upwards [hb] with x hx
    by_cases he : x ∈ S
    · rw [indicator_of_mem he]
      exact pow_le_pow_left₀ (norm_nonneg _) hx.1 2
    rw [hx.2 he,indicator_of_notMem he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [integral_indicator hs.measurableSet,setIntegral_const,smul_eq_mul]
  rfl

def timeFactor (S : Set Plane) (T D : ℝ) :=
  Real.sqrt (area S)*sliceMass T*D/(2*Real.pi)

theorem annular_time_error
    (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (ha : Continuous a) (hw : joint W) (hv : joint V)
    (hs : IsCompact S) (hS : ∀ t, supportedPair S (W t))
    (hd : ∀ t ∈ Icc (-T) T, |a t| ≤ D)
    (ht : kernelAction T₁ (piece h T a W V))
    (hb : ∀ x : Plane, ∀ t ∈ Icc (-T) T, a t ≠ 0 →
      ∀ f : Signal, ‖sliceAction W V x (f - P f) t‖ ≤ A*‖f‖) :
    ‖T₁ - T₁.comp P‖ ≤ timeFactor S T D*h*A := by
  have hm : 0 ≤ sliceMass T := ENNReal.toReal_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold timeFactor; positivity)
  intro f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,← map_sub]
  have hn : 0 ≤ sliceMass T * (h/(2*Real.pi)*D*(A*‖f‖)) := by positivity
  refine (supported_output hs hn ?_).trans_eq (by unfold timeFactor; ring)
  filter_upwards [ht (f-P f)] with x hx
  rw [hx.2]
  refine ⟨slice_norm hh hD ha hw hv hs hS hd x (f-P f) (by positivity)
    (fun t ht' hn' ↦ hb x t ht' hn' f),?_⟩
  intro hxs
  simp [fun y ↦ piece_support h T a V hS x y (Or.inl hxs)]

theorem missed_leak {u v : Plane → ℂ} (hu : rowSize u A) (hv : rowCap v C)
    (ha : 0 ≤ A) (hn : ‖P‖ ≤ 1) (f : Signal) :
    ‖∫ y : Plane, u y*v y*(f-P f : Signal) y‖ ≤ 2*(A*C)*‖f‖ := by
  have hc := (norm_nonneg _).trans (hv.2 0)
  refine (piece_row hu ha hv (f-P f)).2.trans ?_
  have he := complement_norm (P := fun _ ↦ P) (h := 1) hn f
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg ha hc)).trans_eq ?_
  ring

#print axioms supported_output
#print axioms annular_time_error
#print axioms missed_leak

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
