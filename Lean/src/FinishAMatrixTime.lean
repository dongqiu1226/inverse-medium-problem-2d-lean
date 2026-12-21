import HourSharedClock

/-! §4.3. Work on the entire signal space before selecting symbols.
In the time integral the input and output are arbitrary signals,
not quantized phase cells. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter
open scoped Real Topology ContDiff ComplexConjugate InnerProduct
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Resolvent (resolves resolvent)
set_option maxHeartbeats 1600000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {h T : ℝ} {Q : Op} {U : ℝ → Op} {m : ℝ → Plane → ℝ}

def twoSignals (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h : ℝ) (f g : Signal) : Kernel :=
  fun t _ _ => inner ℂ f (Helmholtz.P1S4Resolvent.operator m χ h t g)

def fullTime (m : ℝ → Plane → ℝ) (χ «ω» : ℝ → ℝ) (h E : ℝ) (f g : Signal) :=
  timeKernel h «ω» (twoSignals m χ h f g) E 0 0

theorem reverse_signals (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h t : ℝ) (f g : Signal) :
    conj (twoSignals m χ h g f (-t) 0 0) = twoSignals m χ h f g t 0 0 := by
  simp only [twoSignals,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,
    P1S4Resolvent.operator,Helmholtz.P1S4Local.wave_adjoint]

theorem reverse_full {«ω» : ℝ → ℝ} (he : ∀ t, «ω» (-t) = «ω» t)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h E : ℝ) (f g : Signal) :
    lowerTime h «ω» (twoSignals m χ h f g) E 0 0 =
      conj (upperTime h «ω» (twoSignals m χ h g f) E 0 0) := by
  rw [lowerTime,upperTime,map_mul,map_div₀,Complex.conj_I,Complex.conj_ofReal,
    neg_div,← integral_conj]
  congr 1
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn] with t ht
  rcases ht.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show t ∈ Iic (0:ℝ) from h'.le),
      indicator_of_mem (show -t ∈ Ioi (0:ℝ) from neg_pos.mpr h')]
    simp only [timeIntegrand,map_mul,reverse_signals,he,← Complex.exp_conj,Complex.conj_ofReal,
      Complex.conj_I,map_neg,neg_neg,mul_neg,neg_mul,neg_div,Complex.ofReal_neg,neg_mul_neg]
  rw [indicator_of_notMem (show t ∉ Iic (0:ℝ) from not_le.mpr h'),
    indicator_of_notMem (show -t ∉ Ioi (0:ℝ) from not_lt.mpr (neg_nonpos.mpr h'.le))]

theorem full_response (H : Profile χ) (hw : Continuous «ω») (hk : HasCompactSupport «ω»)
    (m : ℝ → Plane → ℝ) (hj : IsSelfAdjoint (P1S4Resolvent.resolvent (m h) h))
    (hh : 0 < h) (E : ℝ) (f g : Signal) :
    fullTime m χ «ω» h E f g =
      ((2*π*h:ℝ):ℂ)⁻¹ * inner ℂ f (response (P1S4Resolvent.resolvent (m h) h) χ «ω» h E g) := by
  let P := ((innerSL ℂ f).comp
    (ContinuousLinearMap.apply ℂ Signal g)).restrictScalars ℝ
  have hi := driven_integrable H hw hk hj hh E
  have he := (P.integral_comp_comm hi).symm
  change inner ℂ f (response (P1S4Resolvent.resolvent (m h) h) χ «ω» h E g) =
    ∫ t, inner ℂ f (driven (P1S4Resolvent.resolvent (m h) h) χ «ω» h E t g) at he
  rw [fullTime,timeKernel,he]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [driven,ContinuousLinearMap.smul_apply,inner_smul_right]
  rfl

theorem whole_matrix (H : Profile χ) (clock : Clock «ω» T) (hh : 0 < h)
    (hj : IsSelfAdjoint (P1S4Resolvent.resolvent (m h) h))
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q)
    (huQ : ∀ t, (U t).comp Q = P1S4Resolvent.operator m χ h t)
    (E : ℝ) (f g : Signal) :
    jumpFactor*bracket (fun v => halfResolvent U h E T «ω» (Q v)) f g =
      fullTime m χ «ω» h E f g := by
  obtain ⟨Λ,hΛ⟩ := H.compact.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs (s : ℝ) (ht : |Λ| < |s|) : χ s = 0 := by
    by_contra hv
    exact not_le.mpr ht ((show |s| ≤ Λ from hΛ _ (subset_tsupport χ hv)).trans (le_abs_self Λ))
  obtain ⟨Z,W,_,hz,_,hy⟩ := spectral_cutoffs onto hp |Λ| (abs_nonneg _)
  have hw := clock.smooth.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  have hmat (f g : Signal) :
      inner ℂ f (halfResolvent U h E T «ω» (Q g)) =
        upperTime h «ω» (twoSignals m χ h f g) E 0 0 := by
    have hi := window_band hQ (fun ξ h => by rw [hs _ h,Complex.ofReal_zero]) g
    refine upper_matrix ?_ (cut_continuous ev hy (abs_nonneg _) hi hw E).1 clock.length clock.stop
    intro t
    rw [twoSignals,← huQ]
    rfl
  have hc : Continuous (P1S4Resolvent.operator m χ h) := time_cont H hh _ hj
  have hi := time_integrable (W:=twoSignals m χ h f g) hw.continuous clock.compact h E 0 0
    (continuous_const.inner (hc.clm_apply continuous_const))
  rw [bracket,hmat,hmat,fullTime,← half_times hh hi,reverse_full clock.even]

#print axioms whole_matrix
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
