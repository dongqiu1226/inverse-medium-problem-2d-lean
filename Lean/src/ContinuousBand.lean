import OpticalSingle

/-!
Lemma 5.4. Continuous windows [k₀,k₀+K]. The frequency integral is
taken before the effective phase frequency is selected. The lower
bound holds simultaneously for all 0 < k ≤ K, even when k is not a
sampled frequency. It follows from differences inside the window.
-/
noncomputable section
namespace Helmholtz.Simple.ContinuousBand
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

abbrev endpoints (L : ℝ) := (edgeMeasure L).prod (edgeMeasure L)
abbrev window (k₀ K : ℝ) := (volume : Measure ℝ).restrict (Ioc k₀ (k₀+K))

def spectrum (A B u v : Phase) (z : Pair) (k : ℝ) :=
  intensity (A z.1 z.2) (B z.1 z.2) (u z.1 z.2) (v z.1 z.2) k

def bandMass (k₀ K L : ℝ) (G : Pair → ℝ → ℝ) :=
  ∫ k, (∫ z, G z k ∂endpoints L) ∂window k₀ K

def squareCost (k₀ K L m : ℝ) (G : Pair → ℝ → ℝ) :=
  32 * π^2 * bandMass k₀ K L G / (K*m^2)

theorem phase_clip {K k : ℝ} (hk : 0 < k) (hk' : k ≤ K) (x : ℝ) :
    gap (k*x) ≤ 2 * clipped K x := by
  by_cases h : 1 ≤ K*|x|
  · rw [clipped,min_eq_left h]
    exact (norm_sub_le (PhaseLift.wave (k*x)) 1).trans (by rw [wave_norm,norm_one]; norm_num)
  · rw [clipped,min_eq_right (le_of_not_ge h)]
    refine (PhaseLift.gap_upper _).trans ?_
    rw [abs_mul,abs_of_pos hk]
    have hK := hk.trans_le hk'
    nlinarith [mul_le_mul_of_nonneg_right hk' (abs_nonneg x),abs_nonneg x]

theorem effective_lower {a b u v k K m : ℝ} (hk : 0 < k) (hk' : k ≤ K)
    (hm : 0 < m) (ha : u = v ∨ m ≤ |a|) (k₀ : ℝ) :
    K*m^2 * gap (k*(u-v))^2 ≤ 32 * π^2 *
      (∫ t, intensity a b u v t ∂window k₀ K) := by
  have hK := hk.trans_le hk'
  have h₁ := band_lower (a:ℂ) (b:ℂ) u v k₀ hK
  rw [Complex.norm_real,Real.norm_eq_abs,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hK.le)] at h₁
  let c := clipped K (u-v)
  have h₂ : m * gap (k*(u-v)) ≤ 2 * |a| * c := by
    rcases ha with h|h
    · simp [h, gap, PhaseLift.wave, c, clipped]
    have hc : 0 ≤ c := le_min zero_le_one (by positivity)
    exact (mul_le_mul h (phase_clip hk hk' (u-v)) (gap_nonneg _) (abs_nonneg a)).trans_eq
      (by unfold c; ring)
  have h₃ := pow_le_pow_left₀ (mul_nonneg hm.le (gap_nonneg _)) h₂ 2
  calc
    _ = K * (m * gap (k*(u-v)))^2 := by ring
    _ ≤ K * (2*|a| * c)^2 := mul_le_mul_of_nonneg_left h₃ hK.le
    _ = (4*π^2) * (K * (|a| * (clipped K (u-v) / π))^2) := by
      unfold c
      field_simp [Real.pi_ne_zero]
      <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*π^2)
      unfold window
      linarith only [h]

theorem box_eq {G : Phase} (hc : Joint G) {L : ℝ} (hl : 0 ≤ L) :
    Integrable (Function.uncurry G) (endpoints L) ∧
    (∫ z, G z.1 z.2 ∂endpoints L) = boxMass L G := by
  have hi : Integrable (Function.uncurry G) (endpoints L) := by
    unfold endpoints edgeMeasure
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (show IsCompact (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L) from isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hi,?_⟩
  change (∫ z, Function.uncurry G z ∂(edgeMeasure L).prod (edgeMeasure L)) = boxMass L G
  rw [integral_prod _ hi]
  unfold boxMass
  simp only [edgeMeasure,intervalIntegral.integral_of_le hl]
  <;> rfl

theorem band_estimate {k₀ K L m : ℝ} (hk : 0 < K) (hl : 0 ≤ L) (hm : 0 < m)
    {A B u v : Phase} (hc : Joint (u-v))
    (ha : ∀ᵐ z ∂endpoints L, u z.1 z.2 = v z.1 z.2 ∨ m ≤ |A z.1 z.2|)
    (hi : Integrable (Function.uncurry (spectrum A B u v))
      ((endpoints L).prod (window k₀ K))) :
    ∀ k : ℝ, 0 < k → k ≤ K →
      boxMass L (discrepancy (scaled k (u-v))) ≤ squareCost k₀ K L m (spectrum A B u v) := by
  intro k ht ht'
  have hg : Joint (scaled k (u-v)) := continuous_const.mul hc
  obtain ⟨hF,he⟩ := box_eq (discrepancy_cont hg) hl
  unfold squareCost bandMass
  rw [le_div_iff₀ (by positivity : 0 < K*m^2),mul_comm _ (K*m^2),← he,
    ← integral_integral_swap hi,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hF.const_mul (K*m^2))
    (hi.integral_prod_left.const_mul (32*π^2)) ?_
  filter_upwards [ha] with z hz
  exact effective_lower (a := A z.1 z.2) (b := B z.1 z.2) ht ht' hm hz k₀

#print axioms phase_clip
#print axioms effective_lower
#print axioms box_eq
#print axioms band_estimate
end Helmholtz.Simple.ContinuousBand
end
