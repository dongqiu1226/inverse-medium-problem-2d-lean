import Helmholtz.P1RayWindow
import Helmholtz.RayCompactness

/-!
Class C, Lemma 5.5, source/main.tex 1659–1672. Instantiate CutoffTests
in the original convention and prove the Riesz multiplier is integrable.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Helmholtz.P1RayFourier MeasureTheory FourierTransform
open scoped ComplexConjugate

theorem complex_supported {v : Contrast} (hv : Supported v) :
    InUnit (Complex.ofRealCLM.compLp v) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v, hv] with x he hx
  intro h
  rw [he,hx h,map_zero]

def actualProbe (ξ : Plane) : Probe :=
  (weight ξ)⁻¹ • (((InnerProductSpace.toDual ℂ State) (packet ξ)).restrictScalars ℝ)

theorem probe_continuous : Continuous actualProbe := by
  have hi := weight_continuous.inv₀ (fun ξ => (zero_lt_one.trans_le (weight_one ξ)).ne')
  exact hi.smul ((ContinuousLinearMap.restrictScalarsL ℂ State ℂ ℝ ℝ).continuous.comp
    ((InnerProductSpace.toDual ℂ State).continuous.comp packet_continuous))

theorem probe_pairing (ξ : Plane) (v : Contrast) :
    inner ℂ (packet ξ) (half v) =
      inner ℂ ((𝓕 (window ξ)).toLp 2) (freq v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae ξ,half_ae v,(𝓕 (window ξ)).coeFn_toLp 2] with η hp hv hf
  rw [hp,hv,hf,kernel,divide,window_shift ξ η]
  change inner ℂ (rootWeight η • _) ((rootWeight η)⁻¹ • (freq v) η) = _
  have hn : rootWeight η ≠ 0 := by unfold rootWeight; positivity
  rw [RCLike.inner_apply,RCLike.inner_apply,Complex.real_smul,Complex.real_smul,
    map_mul,Complex.conj_ofReal,Complex.ofReal_inv]
  have hz : (rootWeight η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp

theorem true_cutoff : CutoffTests actualProbe := by
  refine ⟨probe_continuous,?_⟩
  intro v hv
  filter_upwards [down_ae v,window_test (complex_supported hv)] with ξ hd hw
  rw [hd, divide]
  change (weight ξ)⁻¹ • freq v ξ = (weight ξ)⁻¹ • inner ℂ (packet ξ) (half v)
  rw [probe_pairing]
  exact congrArg ((weight ξ)⁻¹ • ·) hw

theorem actual_compact_limits : IsCompact Limits := compact_limits true_cutoff

theorem supported_riesz_integrable {v : Contrast} (hv : Supported v) :
    Integrable (riesz v) volume := by
  let w : State := Complex.ofRealCLM.compLp v
  have hf : AEStronglyMeasurable (riesz v) volume := by
    have hm := (Lp.stronglyMeasurable (freq v)).measurable
    unfold riesz
    exact ((hm.norm.pow_const 2).div continuous_norm.measurable).aestronglyMeasurable
  have hl : LocallyIntegrable (riesz v) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := (∫ x, ‖w x‖)^2) (α := 1)
       (by simp [Plane]) (by simp [Plane]) ?_ hf
    filter_upwards [integral_rep w (unit_integrable (complex_supported hv))] with ξ hξ
    have he : ‖𝓕 (⇑w) ξ‖ ≤ ∫ x, ‖w x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ Plane) (⇑w) ξ
    rw [riesz, Real.norm_of_nonneg (by positivity), div_eq_mul_inv,Real.rpow_neg_one]
    change ‖(𝓕 w : Wave) ξ‖^2 * _ ≤ _
    rw [hξ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity)
  let B := Metric.closedBall (0:Plane) 1
  have ho : IntegrableOn (riesz v) Bᶜ volume := by
    refine (Lp.memLp (freq v)).norm.integrable_sq.integrableOn.mono'
      hf.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    have hn : 1 ≤ ‖ξ‖ := by
      change ξ ∉ B at hξ
      simp [B] at hξ
      exact hξ.le
    rw [riesz,Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) hn
  exact (integrableOn_univ.mp (by
    rw [← Set.union_compl_self B]
    exact (hl.integrableOn_isCompact (isCompact_closedBall _ _)).union ho))

theorem weighted_riesz_integrable {n : Medium} {v w : Contrast}
    (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane),
      w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) :
    Integrable (riesz w) volume := by
  apply supported_riesz_integrable
  filter_upwards [hv,hw] with x hx hy
  intro h
  rw [hy,hx h,mul_zero]

#print axioms weighted_riesz_integrable
#print axioms complex_supported
#print axioms probe_continuous
#print axioms probe_pairing
#print axioms true_cutoff
#print axioms actual_compact_limits
#print axioms supported_riesz_integrable
end Helmholtz.Interfaces.RayCompactness
end
